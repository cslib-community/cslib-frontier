/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GenericGroup.Basic
public import CslibFrontier.Crypto.Models.GGMOneMore.Core
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomPermutation
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EmbeddingPerm
import CslibFrontier.Probability.PMF.UniformSubset
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Adaptive OMDL oracle definitions, relabeling, and lazy-permutation coupling

This module defines the adaptive One-More Discrete Logarithm (`OMDL`) Generic Group Model oracle
and game (`OmdlQuery`, `OmdlOracleSpec`, `omdlAnswer`, `runOmdlLabeled`, `IsOmdlBounded`,
`ggmOmdlGame`), and establishes the internal relabeling, coin-fixing, and lazy-permutation coupling
used by `CslibFrontier.Crypto.Models.GGMOneMore.OMDL`.

## Main definitions

* `Cslib.Crypto.Models.GGMOneMore.OmdlQuery`, `Cslib.Crypto.Models.GGMOneMore.OmdlOracleSpec`,
  `Cslib.Crypto.Models.GGMOneMore.omdlAnswer`, `Cslib.Crypto.Models.GGMOneMore.runOmdlLabeled`:
  generic-group oracle extended with an adaptive discrete-logarithm helper channel.
* `Cslib.Crypto.Models.GGMOneMore.omdlGroupCost`, `Cslib.Crypto.Models.GGMOneMore.omdlDlogCost`,
  `Cslib.Crypto.Models.GGMOneMore.IsOmdlBounded`: separate query-budget predicates for `.group`
  and `.dlog` channels.
* `Cslib.Crypto.Models.GGMOneMore.ggmOmdlGame`: the adaptive OMDL game in the GGM.
-/

public section

namespace Cslib.Crypto.Models.GGMOneMore

open Cslib Cslib.Crypto Cslib.Crypto.GenericGroup Cslib.Probability OracleComp
open Cslib.Crypto.Models.GGMOneMore.Internal
open scoped BigOperators ENNReal NNReal

/-! ### Adaptive OMDL oracle and game definitions -/

section OmdlGameDef

variable (q : ℕ) (S : Type)

/-- Queries in the adaptive One-More Discrete Logarithm (OMDL) Generic Group Model: standard
generic-group queries (`.group`) plus adaptive discrete-logarithm helper queries (`.dlog`). -/
inductive OmdlQuery where
  /-- Standard generic-group labeling or linear-combination query. -/
  | group (query : GroupQuery q S)
  /-- Adaptive discrete-logarithm helper query returning `beta` for handle `L beta`. -/
  | dlog (ℓ : S)

/-- Reply types of the adaptive OMDL oracle. -/
abbrev OmdlOracleSpec : OracleSpec (OmdlQuery q S)
  | .group query => GroupOracleSpec q S query
  | .dlog _ => Option (ZMod q)

variable {q S}

/-- The adaptive OMDL oracle determined by a labeling `L : ZMod q -> S`. -/
@[expose] noncomputable def omdlAnswer (L : ZMod q → S) :
    (query : OmdlQuery q S) → OmdlOracleSpec q S query
  | .group query => GenericGroup.answer L query
  | .dlog ℓ => Function.partialInv L ℓ

/-- Run a randomized OMDL adversary against `omdlAnswer L`. -/
@[expose] noncomputable def runOmdlLabeled {α : Type} (L : ZMod q → S)
    (prog : ProbOracleComp (OmdlOracleSpec q S) α) : PMF α :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun query => PMF.pure (omdlAnswer L query)) prog

/-- Query cost counting `1` per `.group` query and `0` per `.dlog` query. -/
@[expose] def omdlGroupCost : OmdlQuery q S → ℕ
  | .group _ => 1
  | .dlog _ => 0

/-- Query cost counting `1` per `.dlog` query and `0` per `.group` query. -/
@[expose] def omdlDlogCost : OmdlQuery q S → ℕ
  | .group _ => 0
  | .dlog _ => 1

/-- Separate per-channel query budget: at most `qG` generic-group queries and at most `qD`
adaptive discrete-logarithm helper queries on every execution path. -/
@[expose] def IsOmdlBounded {α : Type} (qG qD : ℕ)
    (prog : ProbOracleComp (OmdlOracleSpec q S) α) : Prop :=
  OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (omdlGroupCost (q := q) (S := S))) prog qG ∧
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (omdlDlogCost (q := q) (S := S))) prog qD

/-- The adaptive One-More Discrete Logarithm (OMDL) game in the Generic Group Model: draws a
uniform injective labeling `L : ZMod q -> S` and `k` uniform exponents `x : Fin k -> ZMod q`, hands
`L 1` and `fun i => L (x i)` to `A` with adaptive `.group` and `.dlog` oracle access, and returns
`true` iff `A` recovers all `k` discrete logarithms `x`. -/
@[expose] noncomputable def ggmOmdlGame [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)] (k : ℕ)
    (A : S → (Fin k → S) → ProbOracleComp (OmdlOracleSpec q S) (Fin k → ZMod q)) : Game := do
  let L ← PMF.uniformOfFintype (ZMod q ↪ S)
  let x ← PMF.uniformOfFintype (Fin k → ZMod q)
  let guess ← runOmdlLabeled L (A (L 1) fun i => L (x i))
  return decide (guess = x)

end OmdlGameDef

/-! ### Internal relabeling, coin-fixing, and symbolic-table coupling -/

namespace Internal

section OmdlReduction

variable {q : ℕ} {S : Type}

/-- Handler translating OMDL queries on `S` to `ZMod q` via an embedding `j : ZMod q -> S`. -/
@[expose] noncomputable def relabelOmdlHandler (j : ZMod q ↪ S) :
    (query : OmdlQuery q S) →
      ProbOracleComp (OmdlOracleSpec q (ZMod q)) (OmdlOracleSpec q S query)
  | .group (.label β) =>
      (fun x : ZMod q => j x) <$>
        ProbOracleComp.query (spec := OmdlOracleSpec q (ZMod q)) (.group (.label β))
  | .group (.op ℓ₁ ℓ₂ κ₁ κ₂) =>
      match Function.partialInv j ℓ₁, Function.partialInv j ℓ₂ with
      | some x₁, some x₂ =>
          (fun r : Option (ZMod q) => r.map j) <$>
            ProbOracleComp.query (spec := OmdlOracleSpec q (ZMod q)) (.group (.op x₁ x₂ κ₁ κ₂))
      | _, _ => pure none
  | .dlog ℓ =>
      match Function.partialInv j ℓ with
      | some x => ProbOracleComp.query (spec := OmdlOracleSpec q (ZMod q)) (.dlog x)
      | none => pure none

/-- Relabel an OMDL adversary from `S` to `ZMod q` through an embedding `j : ZMod q -> S`. -/
@[expose] noncomputable def relabelOmdl {α : Type} (j : ZMod q ↪ S)
    (A : ProbOracleComp (OmdlOracleSpec q S) α) :
    ProbOracleComp (OmdlOracleSpec q (ZMod q)) α :=
  ProbOracleComp.simulate (relabelOmdlHandler j) A

theorem runOmdlLabeled_relabelOmdl {α : Type} (j : ZMod q ↪ S) (σ : Equiv.Perm (ZMod q))
    (A : ProbOracleComp (OmdlOracleSpec q S) α) :
    runOmdlLabeled (σ : ZMod q → ZMod q) (relabelOmdl j A) =
      runOmdlLabeled (fun β => j (σ β)) A := by
  unfold runOmdlLabeled relabelOmdl
  rw [ProbOracleComp.interpret_simulate]
  congr 2
  funext query
  have hσ : ∀ x, Function.partialInv (σ : ZMod q → ZMod q) x = some (σ.symm x) := fun x =>
    (σ.injective.isPartialInv _ _).mpr (by simp)
  cases query with
  | group gq =>
    cases gq with
    | label β => simp [relabelOmdlHandler, omdlAnswer]
    | op ℓ₁ ℓ₂ κ₁ κ₂ =>
      have h₁ := partialInv_comp_perm j σ ℓ₁
      have h₂ := partialInv_comp_perm j σ ℓ₂
      simp only [relabelOmdlHandler, omdlAnswer, answer_op, h₁, h₂]
      cases Function.partialInv j ℓ₁ <;> cases Function.partialInv j ℓ₂ <;>
        simp [answer_op, hσ]
  | dlog ℓ =>
    have h₁ := partialInv_comp_perm j σ ℓ
    simp only [relabelOmdlHandler, omdlAnswer, h₁]
    cases Function.partialInv j ℓ <;> simp [hσ]

private theorem isCostBounded_relabelOmdl_of_cost {α : Type} (j : ZMod q ↪ S)
    {costS : OmdlQuery q S → ℕ} {costZ : OmdlQuery q (ZMod q) → ℕ} {b : ℕ}
    (hlabel : ∀ β, costZ (.group (.label β)) ≤ costS (.group (.label β)))
    (hop : ∀ ℓ₁ ℓ₂ x₁ x₂ κ₁ κ₂,
      costZ (.group (.op x₁ x₂ κ₁ κ₂)) ≤ costS (.group (.op ℓ₁ ℓ₂ κ₁ κ₂)))
    (hdlog : ∀ ℓ x, costZ (.dlog x) ≤ costS (.dlog ℓ))
    {A : ProbOracleComp (OmdlOracleSpec q S) α}
    (hA : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) costS) A b) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) costZ) (relabelOmdl j A) b := by
  refine ProbOracleComp.isCostBounded_simulate (fun query => ?_) hA
  cases query with
  | group gq =>
    cases gq with
    | label β =>
      exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query
          (Sum.inr (OmdlQuery.group (.label β))))).mono (hlabel β)
    | op ℓ₁ ℓ₂ κ₁ κ₂ =>
      dsimp only [relabelOmdlHandler]
      split
      · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (OracleComp.IsCostBounded.query
            (Sum.inr (OmdlQuery.group (.op _ _ κ₁ κ₂))))).mono (hop ℓ₁ ℓ₂ _ _ κ₁ κ₂)
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  | dlog ℓ =>
    dsimp only [relabelOmdlHandler]
    split
    · exact (OracleComp.IsCostBounded.query (Sum.inr (OmdlQuery.dlog _))).mono (hdlog ℓ _)
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)

theorem isOmdlBounded_relabelOmdl {α : Type} (j : ZMod q ↪ S) {qG qD : ℕ}
    {A : ProbOracleComp (OmdlOracleSpec q S) α} (hA : IsOmdlBounded qG qD A) :
    IsOmdlBounded qG qD (relabelOmdl j A) :=
  ⟨isCostBounded_relabelOmdl_of_cost j (fun _ => le_rfl) (fun _ _ _ _ _ _ => le_rfl)
      (fun _ _ => le_rfl) hA.1,
    isCostBounded_relabelOmdl_of_cost j (fun _ => le_rfl) (fun _ _ _ _ _ _ => le_rfl)
      (fun _ _ => le_rfl) hA.2⟩

instance omdlOracleSpecFintype [NeZero q] (query : OmdlQuery q (ZMod q)) :
    Fintype (OmdlOracleSpec q (ZMod q) query) := by
  cases query with
  | group gq =>
    cases gq
    · exact inferInstanceAs (Fintype (ZMod q))
    · exact inferInstanceAs (Fintype (Option (ZMod q)))
  | dlog _ => exact inferInstanceAs (Fintype (Option (ZMod q)))

/-- Deterministic permutation-labeled OMDL game over `ZMod q`. -/
@[expose] noncomputable def detOmdlGame [NeZero q] (k : ℕ)
    (D : ZMod q → (Fin k → ZMod q) → OracleComp (OmdlOracleSpec q (ZMod q)) (Fin k → ZMod q)) :
    Game :=
  (PMF.uniformOfFintype (Equiv.Perm (ZMod q))).bind fun σ =>
    (PMF.uniformOfFintype (Fin k → ZMod q)).bind fun x =>
      (OracleComp.interpret (fun query => PMF.pure (omdlAnswer σ query))
        (D (σ 1) fun i => σ (x i))).bind fun guess => PMF.pure (decide (guess = x))

private theorem runOmdlLabeled_eq_bind_fixCoins [NeZero q] {k : ℕ} {α : Type}
    (B : ZMod q → (Fin k → ZMod q) → ProbOracleComp (OmdlOracleSpec q (ZMod q)) α)
    (σ : Equiv.Perm (ZMod q)) (g : ZMod q) (u : Fin k → ZMod q) :
    runOmdlLabeled (σ : ZMod q → ZMod q) (B g u) =
      (Probability.PMF.pi fun gu : ZMod q × (Fin k → ZMod q) =>
        ProbOracleComp.coinLaw (B gu.1 gu.2)).bind fun Ω =>
          OracleComp.interpret (fun query => PMF.pure (omdlAnswer σ query))
            (ProbOracleComp.fixCoins (B g u) (Ω (g, u))) := by
  rw [runOmdlLabeled, ← ProbOracleComp.bind_interpret_fixCoins (B g u) (omdlAnswer σ),
    ← Probability.PMF.pi_map_eval (fun gu : ZMod q × (Fin k → ZMod q) =>
      ProbOracleComp.coinLaw (B gu.1 gu.2)) (g, u), PMF.bind_map]
  rfl

theorem ggmOmdlGame_eq_bind_detOmdlGame [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (k : ℕ) (A : S → (Fin k → S) → ProbOracleComp (OmdlOracleSpec q S) (Fin k → ZMod q)) :
    ggmOmdlGame k A =
      (PMF.uniformOfFintype (ZMod q ↪ S)).bind fun j =>
        (Probability.PMF.pi fun gu : ZMod q × (Fin k → ZMod q) =>
          ProbOracleComp.coinLaw (relabelOmdl j (A (j gu.1) fun i => j (gu.2 i)))).bind fun Ω =>
            detOmdlGame k fun g u =>
              ProbOracleComp.fixCoins (relabelOmdl j (A (j g) fun i => j (u i))) (Ω (g, u)) := by
  unfold ggmOmdlGame detOmdlGame
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [PMF.uniformOfFintype_embedding_bind_perm_trans]
  refine congrArg (PMF.bind _) (funext fun j => ?_)
  refine (congrArg (PMF.bind _) (funext fun σ => congrArg (PMF.bind _) (funext fun x =>
    congrArg (·.bind fun guess => PMF.pure (decide (guess = x)))
      ((runOmdlLabeled_relabelOmdl j σ _).symm.trans
        (runOmdlLabeled_eq_bind_fixCoins
          (fun g u => relabelOmdl j (A (j g) fun i => j (u i))) σ _ _))))).trans ?_
  simp only [pmf_norm]
  pmf_swap

end OmdlReduction

section OmdlSymbolic

variable {k q : ℕ}

/-- Symbolic OMDL oracle state: handle table and learned linear constraints. -/
structure OmdlSt (k q : ℕ) where
  /-- Association list mapping symbolic affine forms to `ZMod q` handles. -/
  tab : List (AffForm k q × ZMod q)
  /-- List of independent linear constraints `(K, y)` revealed by `.dlog` queries. -/
  cons : List (AffForm k q × ZMod q)

/-- Primitive table queries used in the lazy-permutation OMDL hybrid. -/
inductive OmdlPrim (k q : ℕ) where
  /-- Forward lookup/assignment of a handle for affine form `K`. -/
  | fwd (K : AffForm k q)
  /-- Inverse lookup/assignment of an affine form for handle `ell`. -/
  | inv (ℓ : ZMod q)
  /-- Reveal the scalar evaluation of affine form `K` and record it if independent. -/
  | evalDlog (K : AffForm k q)

/-- Reply types of the primitive OMDL table queries. -/
abbrev OmdlPrimSpec (k q : ℕ) : OracleSpec (OmdlPrim k q)
  | .fwd _ => ZMod q
  | .inv _ => AffForm k q
  | .evalDlog _ => ZMod q

/-- Table-growth cost of a primitive OMDL query (`1` for `.fwd`/`.inv`, `0` for `.evalDlog`). -/
@[expose] def omdlPrimTabCost : OmdlPrim k q → ℕ
  | .fwd _ => 1
  | .inv _ => 1
  | .evalDlog _ => 0

/-- Helper-query cost of a primitive OMDL query (`1` for `.evalDlog`, `0` otherwise). -/
@[expose] def omdlPrimDlogCost : OmdlPrim k q → ℕ
  | .fwd _ => 0
  | .inv _ => 0
  | .evalDlog _ => 1

/-- Evaluate a symbolic OMDL handle table at `x` to obtain a lazy-permutation cache. -/
@[expose] def omdlRep (x : Fin k → ZMod q) (tab : List (AffForm k q × ZMod q)) :
    RandomPermutation.Cache (ZMod q) :=
  tab.map fun e => (affEval x e.1, e.2)

/-- Look up the symbolic affine form associated with handle `ell`. -/
@[expose] def omdlKeyOf (tab : List (AffForm k q × ZMod q)) (ℓ : ZMod q) : Option (AffForm k q) :=
  (tab.map Prod.swap).lookup ℓ

/-- Find a table entry equivalent to affine form `K` modulo constraint list `C`. -/
@[expose] def omdlFindEquiv [NeZero q] (C : List (AffForm k q × ZMod q))
    (tab : List (AffForm k q × ZMod q)) (K : AffForm k q) : Option (AffForm k q × ZMod q) :=
  tab.find? fun e => decide (affEquiv C e.1 K)

/-- Unused `ZMod q` handles not yet present in `tab`. -/
@[expose] def omdlFreshLabels [NeZero q] (tab : List (AffForm k q × ZMod q)) : Finset (ZMod q) :=
  Finset.univ.filter fun ℓ => ℓ ∉ tab.map Prod.snd

/-- Constant scalars `b` whose constant form `(0, b)` is inequivalent modulo `C` to all keys in
`tab`. -/
@[expose] def omdlFreshConsts [NeZero q] (C : List (AffForm k q × ZMod q))
    (tab : List (AffForm k q × ZMod q)) : Finset (ZMod q) :=
  Finset.univ.filter fun b => ∀ e ∈ tab, ¬ affEquiv C e.1 (0, b)

/-- Scalar values in `ZMod q` not yet taken at `x` by any affine form in `tab`. -/
@[expose] def omdlFreshValues [NeZero q] (x : Fin k → ZMod q)
    (tab : List (AffForm k q × ZMod q)) : Finset (ZMod q) :=
  Finset.univ.filter fun y => y ∉ tab.map fun e => affEval x e.1

/-- Invariant of the real OMDL table handler: `omdlRep x st.tab` is a partial bijection and
`x in affSol st.cons`. -/
@[expose] def OmdlRealInv [NeZero q] (x : Fin k → ZMod q) (st : OmdlSt k q) : Prop :=
  RandomPermutation.IsPartialBijection (omdlRep x st.tab) ∧ x ∈ affSol st.cons

private theorem invLookup_omdlRep (x : Fin k → ZMod q) (tab : List (AffForm k q × ZMod q))
    (ℓ : ZMod q) :
    RandomPermutation.invLookup (omdlRep x tab) ℓ = (omdlKeyOf tab ℓ).map (affEval x) := by
  unfold RandomPermutation.invLookup omdlRep omdlKeyOf
  induction tab with
  | nil => rfl
  | cons e tab ih =>
    obtain ⟨K, m⟩ := e
    simp only [List.map_cons, Prod.swap_prod_mk, List.lookup_cons]
    cases ℓ == m <;> simp only [ih, Option.map_some]

private theorem lookup_omdlRep_of_mem {x : Fin k → ZMod q} {tab : List (AffForm k q × ZMod q)}
    (hpb : RandomPermutation.IsPartialBijection (omdlRep x tab)) {K : AffForm k q} {ℓ : ZMod q}
    (hmem : (K, ℓ) ∈ tab) : (omdlRep x tab).lookup (affEval x K) = some ℓ := by
  obtain ⟨π, hπ⟩ := hpb
  have hm : (affEval x K, ℓ) ∈ omdlRep x tab := List.mem_map.mpr ⟨(K, ℓ), hmem, rfl⟩
  cases hlu : (omdlRep x tab).lookup (affEval x K) with
  | none => exact absurd rfl (RandomPermutation.lookup_eq_none_iff.mp hlu _ hm)
  | some m => exact congrArg some ((hπ.apply_of_lookup_eq_some hlu).symm.trans (hπ _ hm))

private theorem omdlFreshValues_subset_freshConsts [NeZero q] {x : Fin k → ZMod q}
    {C : List (AffForm k q × ZMod q)} (hx : x ∈ affSol C) (tab : List (AffForm k q × ZMod q)) :
    omdlFreshValues x tab ⊆ omdlFreshConsts C tab := by
  intro b hb
  simp only [omdlFreshValues, omdlFreshConsts, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_map] at hb ⊢
  intro e he hequiv
  exact hb ⟨e, he, by simpa using hequiv x hx⟩

private theorem unusedRange_omdlRep [NeZero q] (x : Fin k → ZMod q)
    (tab : List (AffForm k q × ZMod q)) :
    RandomPermutation.unusedRange (omdlRep x tab) = omdlFreshLabels tab := by
  ext y
  simp only [RandomPermutation.unusedRange, omdlFreshLabels, Finset.mem_filter, Finset.mem_univ,
    true_and, RandomPermutation.invLookup_eq_none_iff, omdlRep, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, not_exists, not_and]

private theorem unusedDomain_omdlRep [NeZero q] (x : Fin k → ZMod q)
    (tab : List (AffForm k q × ZMod q)) :
    RandomPermutation.unusedDomain (omdlRep x tab) = omdlFreshValues x tab := by
  ext y
  simp only [RandomPermutation.unusedDomain, omdlFreshValues, Finset.mem_filter, Finset.mem_univ,
    true_and, RandomPermutation.lookup_eq_none_iff, omdlRep, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, not_exists, not_and]

/-- One flagged step of the symbolic OMDL table handler. -/
@[expose] noncomputable def omdlSymStep [NeZero q] (x : Fin k → ZMod q) :
    (p : OmdlPrim k q) → OmdlSt k q → PMF (OmdlPrimSpec k q p × (OmdlSt k q × Bool))
  | .fwd K, st =>
    match omdlFindEquiv st.cons st.tab K with
    | some (_, ℓ) => PMF.pure (ℓ, st, false)
    | none => (draw (omdlFreshLabels st.tab)).map fun ℓ =>
        (ℓ, { st with tab := (K, ℓ) :: st.tab }, ((omdlRep x st.tab).lookup (affEval x K)).isSome)
  | .inv ℓ, st =>
    match omdlKeyOf st.tab ℓ with
    | some K => PMF.pure (K, st, false)
    | none => (draw (omdlFreshConsts st.cons st.tab)).map fun b =>
        ((0, b), { st with tab := ((0, b), ℓ) :: st.tab }, decide (b ∉ omdlFreshValues x st.tab))
  | .evalDlog K, st =>
    let cons' := if affIsConst st.cons K then st.cons else (K, affEval x K) :: st.cons
    PMF.pure (affEval x K, { st with cons := cons' }, false)

/-- One flagged step of the real OMDL table handler matching the lazy permutation. -/
@[expose] noncomputable def omdlRealStep [NeZero q] (x : Fin k → ZMod q) :
    (p : OmdlPrim k q) → OmdlSt k q → PMF (OmdlPrimSpec k q p × (OmdlSt k q × Bool))
  | .fwd K, st =>
    match omdlFindEquiv st.cons st.tab K with
    | some (_, ℓ) => PMF.pure (ℓ, st, false)
    | none =>
      match (omdlRep x st.tab).lookup (affEval x K) with
      | some ℓ => PMF.pure (ℓ, st, true)
      | none => (draw (omdlFreshLabels st.tab)).map fun ℓ =>
          (ℓ, { st with tab := (K, ℓ) :: st.tab }, false)
  | .inv ℓ, st =>
    match omdlKeyOf st.tab ℓ with
    | some K => PMF.pure (K, st, false)
    | none => (draw (omdlFreshConsts st.cons st.tab)).bind fun b =>
        if b ∉ omdlFreshValues x st.tab then
          (draw (omdlFreshValues x st.tab)).map fun b' =>
            ((0, b'), { st with tab := ((0, b'), ℓ) :: st.tab }, true)
        else PMF.pure ((0, b), { st with tab := ((0, b), ℓ) :: st.tab }, false)
  | .evalDlog K, st =>
    let cons' := if affIsConst st.cons K then st.cons else (K, affEval x K) :: st.cons
    PMF.pure (affEval x K, { st with cons := cons' }, false)

/-- Unflagged symbolic OMDL table handler. -/
@[expose] noncomputable def omdlSymOracle [NeZero q] (x : Fin k → ZMod q) :
    (p : OmdlPrim k q) → StateT (OmdlSt k q) PMF (OmdlPrimSpec k q p)
  | .fwd K => fun st =>
    match omdlFindEquiv st.cons st.tab K with
    | some (_, ℓ) => PMF.pure (ℓ, st)
    | none => (draw (omdlFreshLabels st.tab)).map fun ℓ => (ℓ, { st with tab := (K, ℓ) :: st.tab })
  | .inv ℓ => fun st =>
    match omdlKeyOf st.tab ℓ with
    | some K => PMF.pure (K, st)
    | none => (draw (omdlFreshConsts st.cons st.tab)).map fun b =>
        ((0, b), { st with tab := ((0, b), ℓ) :: st.tab })
  | .evalDlog K => fun st =>
    let cons' := if affIsConst st.cons K then st.cons else (K, affEval x K) :: st.cons
    PMF.pure (affEval x K, { st with cons := cons' })

private theorem omdlRealStep_fwd_map [NeZero q] {x : Fin k → ZMod q} {st : OmdlSt k q}
    (hinv : OmdlRealInv x st) (K : AffForm k q) :
    (omdlRealStep x (.fwd K) st).map (fun y => (y.1, omdlRep x y.2.1.tab)) =
      RandomPermutation.answer (.forward (affEval x K)) (omdlRep x st.tab) := by
  cases h₁ : omdlFindEquiv st.cons st.tab K with
  | none =>
    cases h₂ : (omdlRep x st.tab).lookup (affEval x K) with
    | none =>
      simp only [omdlRealStep, h₁, h₂, PMF.map_comp,
        RandomPermutation.answer_forward_of_none h₂, unusedRange_omdlRep]
      rfl
    | some ℓ =>
      simp only [omdlRealStep, h₁, h₂, PMF.pure_map, RandomPermutation.answer_forward_of_some h₂]
  | some p =>
    obtain ⟨K', ℓ⟩ := p
    have h₁' : st.tab.find? (fun e => decide (affEquiv st.cons e.1 K)) = some (K', ℓ) := h₁
    have hmem : (K', ℓ) ∈ st.tab := List.mem_of_find?_eq_some h₁'
    have hdec := List.find?_some h₁'
    have heq : affEval x K' = affEval x K := of_decide_eq_true hdec x hinv.2
    have hlu : (omdlRep x st.tab).lookup (affEval x K) = some ℓ :=
      heq ▸ lookup_omdlRep_of_mem hinv.1 hmem
    simp only [omdlRealStep, h₁, PMF.pure_map, RandomPermutation.answer_forward_of_some hlu]

private theorem omdlRealStep_inv_map [NeZero q] {x : Fin k → ZMod q} {st : OmdlSt k q}
    (hinv : OmdlRealInv x st) (ℓ : ZMod q) :
    (omdlRealStep x (.inv ℓ) st).map (fun y => (affEval x y.1, omdlRep x y.2.1.tab)) =
      RandomPermutation.answer (.inverse ℓ) (omdlRep x st.tab) := by
  cases h : omdlKeyOf st.tab ℓ with
  | none =>
    have hinv_lu : RandomPermutation.invLookup (omdlRep x st.tab) ℓ = none := by
      simp [invLookup_omdlRep, h]
    have hv : (omdlFreshValues x st.tab).Nonempty :=
      unusedDomain_omdlRep x st.tab ▸ hinv.1.unusedDomain_nonempty hinv_lu
    have hsub := omdlFreshValues_subset_freshConsts hinv.2 st.tab
    have hc : (omdlFreshConsts st.cons st.tab).Nonempty := hv.mono hsub
    rw [RandomPermutation.answer_inverse_of_none hinv_lu, unusedDomain_omdlRep, dite_eq_left hv,
      ← PMF.unifOn_rehash_eq hsub hc hv, PMF.map_bind]
    simp only [omdlRealStep, h, draw, hc, ↓reduceDIte, PMF.map_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ => by
      by_cases hbv : b ∈ omdlFreshValues x st.tab <;>
        simp [hbv, hv, pmf_norm, omdlRep]
  | some K =>
    simp only [omdlRealStep, h, PMF.pure_map,
      RandomPermutation.answer_inverse_of_some (by rw [invLookup_omdlRep x st.tab ℓ, h]; rfl)]

private theorem omdlRealInv_of_mem_support_realStep [NeZero q] {x : Fin k → ZMod q}
    {st : OmdlSt k q} (hinv : OmdlRealInv x st) (p : OmdlPrim k q)
    {y : OmdlPrimSpec k q p × (OmdlSt k q × Bool)} (hy : y ∈ (omdlRealStep x p st).support) :
    OmdlRealInv x y.2.1 := by
  cases p with
  | fwd K =>
    have hpb := RandomPermutation.answer_preserve_isPartialBijection
      (.forward (affEval x K)) _ hinv.1 y.1 _
      (omdlRealStep_fwd_map hinv K ▸ (PMF.support_map _ _).symm ▸ Set.mem_image_of_mem _ hy)
    refine ⟨hpb, ?_⟩
    cases h₁ : omdlFindEquiv st.cons st.tab K with
    | some p => supp_cases hy [omdlRealStep, h₁]; exact hinv.2
    | none =>
      cases h₂ : (omdlRep x st.tab).lookup (affEval x K) with
      | some ℓ => supp_cases hy [omdlRealStep, h₁, h₂]; exact hinv.2
      | none => supp_cases hy [omdlRealStep, h₁, h₂] with ⟨ℓ, -, rfl⟩; exact hinv.2
  | inv ℓ =>
    have hpb := RandomPermutation.answer_preserve_isPartialBijection
      (.inverse ℓ) _ hinv.1 (affEval x y.1) _
      (omdlRealStep_inv_map hinv ℓ ▸ (PMF.support_map _ _).symm ▸ Set.mem_image_of_mem _ hy)
    refine ⟨hpb, ?_⟩
    cases h : omdlKeyOf st.tab ℓ with
    | some K => supp_cases hy [omdlRealStep, h]; exact hinv.2
    | none =>
      supp_cases hy [omdlRealStep, h] with ⟨b, -, hb⟩
      rcases hb with ⟨-, b', -, rfl⟩ | ⟨-, rfl⟩ <;> exact hinv.2
  | evalDlog K =>
    supp_cases hy [omdlRealStep]
    refine ⟨hinv.1, ?_⟩
    split_ifs
    · exact hinv.2
    · rw [affSol_cons, Finset.mem_filter]; exact ⟨hinv.2, rfl⟩

theorem omdlRealStep_agree [NeZero q] (x : Fin k → ZMod q) (p : OmdlPrim k q)
    (st : OmdlSt k q) (a : OmdlPrimSpec k q p) (st' : OmdlSt k q) :
    omdlRealStep x p st (a, (st', false)) = omdlSymStep x p st (a, (st', false)) := by
  cases p with
  | fwd K =>
    cases h₁ : omdlFindEquiv st.cons st.tab K with
    | some p => simp only [omdlRealStep, omdlSymStep, h₁]
    | none =>
      cases h₂ : (omdlRep x st.tab).lookup (affEval x K) <;>
        simp [omdlRealStep, omdlSymStep, h₁, h₂]
  | inv ℓ =>
    cases h : omdlKeyOf st.tab ℓ with
    | some K => simp only [omdlRealStep, omdlSymStep, h]
    | none =>
      simp only [omdlRealStep, omdlSymStep, h]
      rw [PMF.bind_apply, ← PMF.bind_pure_comp _ (draw (omdlFreshConsts st.cons st.tab)),
        PMF.bind_apply]
      exact tsum_congr fun b => congrArg _ (by
        by_cases hbv : b ∈ omdlFreshValues x st.tab <;> simp [hbv])
  | evalDlog K => rfl

theorem omdlSymStep_map_fst [NeZero q] (x : Fin k → ZMod q) (p : OmdlPrim k q)
    (st : OmdlSt k q) :
    (omdlSymStep x p st).map (Prod.map id Prod.fst) = omdlSymOracle x p st := by
  cases p with
  | fwd K =>
    cases h : omdlFindEquiv st.cons st.tab K <;> simp [omdlSymStep, omdlSymOracle, h, pmf_norm]
  | inv ℓ =>
    cases h : omdlKeyOf st.tab ℓ <;> simp [omdlSymStep, omdlSymOracle, h, pmf_norm]
  | evalDlog K => simp [omdlSymStep, omdlSymOracle, pmf_norm]

/-- Initial affine form for generator (`none`) and challenges (`some i`). -/
@[expose] def omdlStartKey : Option (Fin k) → AffForm k q
  | none => (0, 1)
  | some i => (Pi.single i 1, 0)

/-- Initial scalar value for generator (`none`) and challenges (`some i`) at `x`. -/
@[expose] def omdlStartVal (x : Fin k → ZMod q) : Option (Fin k) → ZMod q
  | none => 1
  | some i => x i

private theorem affEval_omdlStartKey (x : Fin k → ZMod q) (o : Option (Fin k)) :
    affEval x (omdlStartKey o) = omdlStartVal x o := by
  cases o <;> simp [affEval, omdlStartKey, omdlStartVal, Pi.single_apply]

/-- Compile one `OmdlQuery` into primitive `OmdlPrim` queries. -/
@[expose] def omdlToPrim : (query : OmdlQuery q (ZMod q)) →
    OracleComp (OmdlPrimSpec k q) (OmdlOracleSpec q (ZMod q) query)
  | .group (.label β) => OracleComp.query (spec := OmdlPrimSpec k q) (.fwd (0, β))
  | .group (.op ℓ₁ ℓ₂ c₁ c₂) => do
    let K₁ ← OracleComp.query (spec := OmdlPrimSpec k q) (.inv ℓ₁)
    let K₂ ← OracleComp.query (spec := OmdlPrimSpec k q) (.inv ℓ₂)
    let ℓ ← OracleComp.query (spec := OmdlPrimSpec k q) (.fwd (affComb c₁ K₁ c₂ K₂))
    return some ℓ
  | .dlog ℓ => do
    let K ← OracleComp.query (spec := OmdlPrimSpec k q) (.inv ℓ)
    let y ← OracleComp.query (spec := OmdlPrimSpec k q) (.evalDlog K)
    return some y

/-- Compile one `OmdlQuery` into bidirectional permutation oracle queries. -/
@[expose] def omdlToPerm : (query : OmdlQuery q (ZMod q)) →
    OracleComp (RandomPermutation.PermOracleSpec (ZMod q)) (OmdlOracleSpec q (ZMod q) query)
  | .group (.label β) =>
      OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q)) (.forward β)
  | .group (.op ℓ₁ ℓ₂ c₁ c₂) => do
    let y₁ ← OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q)) (.inverse ℓ₁)
    let y₂ ← OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q)) (.inverse ℓ₂)
    let ℓ ← OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q))
      (.forward (c₁ * y₁ + c₂ * y₂))
    return some ℓ
  | .dlog ℓ => do
    let y ← OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q)) (.inverse ℓ)
    return some y

/-- Primitive-query translation of a deterministic OMDL adversary `D`. -/
@[expose] noncomputable def omdlPrimGame
    (D : ZMod q → (Fin k → ZMod q) → OracleComp (OmdlOracleSpec q (ZMod q)) (Fin k → ZMod q)) :
    OracleComp (OmdlPrimSpec k q) (Fin k → ZMod q) := do
  let u ← tabulateM (R := ZMod q)
    (fun o => OracleComp.query (spec := OmdlPrimSpec k q) (.fwd (omdlStartKey o)))
    (Finset.univ : Finset (Option (Fin k))).toList
  OracleComp.interpret omdlToPrim (D (u none) fun i => u (some i))

/-- Lazy-permutation translation of a deterministic OMDL adversary `D` at `x`. -/
@[expose] noncomputable def omdlPermGame (x : Fin k → ZMod q)
    (D : ZMod q → (Fin k → ZMod q) → OracleComp (OmdlOracleSpec q (ZMod q)) (Fin k → ZMod q)) :
    OracleComp (RandomPermutation.PermOracleSpec (ZMod q)) (Fin k → ZMod q) := do
  let u ← tabulateM (R := ZMod q)
    (fun o => OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q))
      (.forward (omdlStartVal x o)))
    (Finset.univ : Finset (Option (Fin k))).toList
  OracleComp.interpret omdlToPerm (D (u none) fun i => u (some i))

theorem isCostBounded_tab_omdlPrimGame {qG qD : ℕ}
    {D : ZMod q → (Fin k → ZMod q) → OracleComp (OmdlOracleSpec q (ZMod q)) (Fin k → ZMod q)}
    (hG : ∀ g u, OracleComp.IsCostBounded omdlGroupCost (D g u) qG)
    (hD : ∀ g u, OracleComp.IsCostBounded omdlDlogCost (D g u) qD) :
    OracleComp.IsCostBounded omdlPrimTabCost (omdlPrimGame D) (3 * qG + qD + k + 1) := by
  have hq (p : OmdlPrim k q) :
      OracleComp.IsCostBounded omdlPrimTabCost (OracleComp.query (spec := OmdlPrimSpec k q) p)
        (omdlPrimTabCost p) := OracleComp.IsCostBounded.query p
  have htab_init := isCostBounded_tabulateM (cost := omdlPrimTabCost) (c := 1) (R := ZMod q)
    (act := fun o => OracleComp.query (spec := OmdlPrimSpec k q) (.fwd (omdlStartKey o)))
    (fun o => hq (.fwd (omdlStartKey o))) (Finset.univ : Finset (Option (Fin k))).toList
  have hstep : ∀ query : OmdlQuery q (ZMod q),
      OracleComp.IsCostBounded omdlPrimTabCost (omdlToPrim (k := k) query)
        (3 * omdlGroupCost query + omdlDlogCost query) := fun query => by
    cases query with
    | group gq => cases gq with
      | label β =>
        exact (hq (.fwd (0, β))).mono (by simp [omdlPrimTabCost, omdlGroupCost, omdlDlogCost])
      | op ℓ₁ ℓ₂ c₁ c₂ =>
        exact ((hq (.inv ℓ₁)).bind fun K₁ => (hq (.inv ℓ₂)).bind fun K₂ =>
          (hq (.fwd (affComb c₁ K₁ c₂ K₂))).bind_pure).mono
          (by simp [omdlPrimTabCost, omdlGroupCost, omdlDlogCost])
    | dlog ℓ =>
      exact ((hq (.inv ℓ)).bind fun K => (hq (.evalDlog K)).bind_pure).mono
        (by simp [omdlPrimTabCost, omdlGroupCost, omdlDlogCost])
  have hcomb (g : ZMod q) (u : Fin k → ZMod q) :
      OracleComp.IsCostBounded (fun query => 3 * omdlGroupCost query + omdlDlogCost query)
        (D g u) (qG * 3 + qD) :=
    ((hG g u).mul_of_le (c := 3) (fun query => by simp [Nat.mul_comm])).add (hD g u)
  refine (htab_init.bind fun u =>
    OracleComp.IsCostBounded.interpret hstep (hcomb (u none) (fun i => u (some i)))).mono ?_
  simp only [Finset.length_toList, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
  omega

theorem isCostBounded_dlog_omdlPrimGame {qD : ℕ}
    {D : ZMod q → (Fin k → ZMod q) → OracleComp (OmdlOracleSpec q (ZMod q)) (Fin k → ZMod q)}
    (hD : ∀ g u, OracleComp.IsCostBounded omdlDlogCost (D g u) qD) :
    OracleComp.IsCostBounded omdlPrimDlogCost (omdlPrimGame D) qD := by
  have hq (p : OmdlPrim k q) :
      OracleComp.IsCostBounded omdlPrimDlogCost (OracleComp.query (spec := OmdlPrimSpec k q) p)
        (omdlPrimDlogCost p) := OracleComp.IsCostBounded.query p
  have htab_init := isCostBounded_tabulateM (cost := omdlPrimDlogCost) (c := 0) (R := ZMod q)
    (act := fun o => OracleComp.query (spec := OmdlPrimSpec k q) (.fwd (omdlStartKey o)))
    (fun o => hq (.fwd (omdlStartKey o))) (Finset.univ : Finset (Option (Fin k))).toList
  have hstep : ∀ query : OmdlQuery q (ZMod q),
      OracleComp.IsCostBounded omdlPrimDlogCost (omdlToPrim (k := k) query)
        (omdlDlogCost query) := fun query => by
    cases query with
    | group gq => cases gq with
      | label β => exact (hq (.fwd (0, β))).mono (by simp [omdlPrimDlogCost, omdlDlogCost])
      | op ℓ₁ ℓ₂ c₁ c₂ =>
        exact ((hq (.inv ℓ₁)).bind fun K₁ => (hq (.inv ℓ₂)).bind fun K₂ =>
          (hq (.fwd (affComb c₁ K₁ c₂ K₂))).bind_pure).mono
          (by simp [omdlPrimDlogCost, omdlDlogCost])
    | dlog ℓ =>
      exact ((hq (.inv ℓ)).bind fun K => (hq (.evalDlog K)).bind_pure).mono
        (by simp [omdlPrimDlogCost, omdlDlogCost])
  refine (htab_init.bind fun u =>
    OracleComp.IsCostBounded.interpret hstep (hD (u none) (fun i => u (some i)))).mono ?_
  simp only [Nat.mul_zero, Nat.zero_add, le_refl]

private theorem interpret_evalPerm_omdlToPerm (σ : Equiv.Perm (ZMod q))
    (query : OmdlQuery q (ZMod q)) :
    OracleComp.interpret (fun p => PMF.pure (RandomPermutation.evalPerm σ p)) (omdlToPerm query) =
      PMF.pure (omdlAnswer σ query) := by
  have hσ : ∀ ℓ, Function.partialInv (σ : ZMod q → ZMod q) ℓ = some (σ.symm ℓ) := fun ℓ =>
    (σ.injective.isPartialInv _ _).mpr (by simp)
  cases query with
  | group gq =>
    cases gq with
    | label β => simp [omdlToPerm, omdlAnswer]
    | op ℓ₁ ℓ₂ c₁ c₂ =>
      obtain ⟨β₁, rfl⟩ := σ.surjective ℓ₁
      obtain ⟨β₂, rfl⟩ := σ.surjective ℓ₂
      simp [omdlToPerm, omdlAnswer, answer_op_label σ.injective, pmf_norm]
  | dlog ℓ =>
    simp [omdlToPerm, omdlAnswer, hσ, pmf_norm]

private theorem interpret_evalPerm_omdlPermGame (σ : Equiv.Perm (ZMod q)) (x : Fin k → ZMod q)
    (D : ZMod q → (Fin k → ZMod q) → OracleComp (OmdlOracleSpec q (ZMod q)) (Fin k → ZMod q)) :
    OracleComp.interpret (fun p => PMF.pure (RandomPermutation.evalPerm σ p)) (omdlPermGame x D) =
      OracleComp.interpret (fun query => PMF.pure (omdlAnswer σ query))
        (D (σ 1) fun i => σ (x i)) := by
  rw [omdlPermGame]
  simp only [interp_norm, pmf_norm, OracleComp.interpret_interpret, interpret_evalPerm_omdlToPerm]
  rw [interpret_tabulateM_pure (spec := RandomPermutation.PermOracleSpec (ZMod q)) (R := ZMod q) _
    (fun o => OracleComp.query (.forward (omdlStartVal x o))) (fun o => σ (omdlStartVal x o))
    (fun _ => by simp)]
  simp [pmf_norm, omdlStartVal]

private theorem omdlRealInv_withBadFlag [NeZero q] (x : Fin k → ZMod q) (p : OmdlPrim k q)
    (s : OmdlSt k q × Bool) (hs : OmdlRealInv x s.1) (a : OmdlPrimSpec k q p)
    (s' : OmdlSt k q × Bool) (h : (a, s') ∈ (withBadFlag (omdlRealStep x) p s).support) :
    OmdlRealInv x s'.1 := by
  supp_cases h [withBadFlag] with ⟨z, hz, heq⟩
  exact (show z.2.1 = s'.1 from congrArg (fun r => r.2.1) heq) ▸
    omdlRealInv_of_mem_support_realStep hs p hz

/-- One-query simulation equivalence between `omdlRealStep x` and `RandomPermutation.answer`. -/
theorem omdlRealStep_query_map [NeZero q] (x : Fin k → ZMod q)
    (query : OmdlQuery q (ZMod q)) (s : OmdlSt k q × Bool) (hs : OmdlRealInv x s.1) :
    ((OracleComp.interpret (withBadFlag (omdlRealStep x)) (omdlToPrim query)).run s).map
        (fun ⟨a, st, _⟩ => (a, omdlRep x st.tab)) =
      (OracleComp.interpret RandomPermutation.answer (omdlToPerm query)).run
        (omdlRep x s.1.tab) := by
  let r (st : OmdlSt k q × Bool) := omdlRep x st.1.tab
  let I (st : OmdlSt k q × Bool) : Prop := OmdlRealInv x st.1
  have hfwd (st : OmdlSt k q × Bool) (hst : I st) (K : AffForm k q) :
      ((withBadFlag (omdlRealStep x) (.fwd K)).run st).map (fun y => (y.1, r y.2)) =
        (RandomPermutation.answer (.forward (affEval x K))).run (r st) := by
    simpa only [StateT.run, withBadFlag, PMF.map_comp, Function.comp_def, Prod.map_fst,
      Prod.map_snd, id_eq, r] using omdlRealStep_fwd_map hst K
  have hinv (st : OmdlSt k q × Bool) (hst : I st) (ℓ : ZMod q) :
      ((withBadFlag (omdlRealStep x) (.inv ℓ)).run st).map (fun y => (affEval x y.1, r y.2)) =
        (RandomPermutation.answer (.inverse ℓ)).run (r st) := by
    simpa only [StateT.run, withBadFlag, PMF.map_comp, Function.comp_def, Prod.map_fst,
      Prod.map_snd, id_eq, r] using omdlRealStep_inv_map hst ℓ
  cases query with
  | group gq =>
    cases gq with
    | label β =>
      simpa only [omdlToPrim, omdlToPerm, OracleComp.interpret_query, affEval_zero_left] using
        hfwd s hs (0, β)
    | op ℓ₁ ℓ₂ c₁ c₂ =>
      simp only [omdlToPrim, omdlToPerm, interp_norm, Probability.PMF.monad_bind_eq_bind,
        Probability.PMF.monad_pure_eq_pure]
      exact map_bind_eq_of_step (affEval x) id r I (hinv s hs ℓ₁)
        (omdlRealInv_withBadFlag x (.inv ℓ₁) s hs) _ _ fun K₁ s₁ hs₁ =>
        map_bind_eq_of_step (affEval x) id r I (hinv s₁ hs₁ ℓ₂)
          (omdlRealInv_withBadFlag x (.inv ℓ₂) s₁ hs₁) _ _ fun K₂ s₂ hs₂ =>
        map_bind_eq_of_step id id r (fun _ => True)
          (affEval_comb x c₁ c₂ K₁ K₂ ▸ hfwd s₂ hs₂ (affComb c₁ K₁ c₂ K₂))
          (fun _ _ _ => trivial) _ _ fun _ _ _ => by simp only [PMF.pure_map, id]
  | dlog ℓ =>
    simp only [omdlToPrim, omdlToPerm, interp_norm, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure]
    exact map_bind_eq_of_step (affEval x) id r I (hinv s hs ℓ)
      (omdlRealInv_withBadFlag x (.inv ℓ) s hs) _ _ fun K s₁ _ => by
        simp [StateT.run, withBadFlag, omdlRealStep, r, pmf_norm]

/-- Full-program simulation equivalence between `omdlRealStep x` and `RandomPermutation.answer`. -/
theorem omdlReal_eq_lazy [NeZero q] (x : Fin k → ZMod q)
    (D : ZMod q → (Fin k → ZMod q) → OracleComp (OmdlOracleSpec q (ZMod q)) (Fin k → ZMod q)) :
    ((OracleComp.interpret (withBadFlag (omdlRealStep x)) (omdlPrimGame D)).run
        (⟨[], []⟩, false)).map (fun ⟨a, st, _⟩ => (a, omdlRep x st.tab)) =
      (OracleComp.interpret RandomPermutation.answer (omdlPermGame x D)).run [] := by
  let r (st : OmdlSt k q × Bool) := omdlRep x st.1.tab
  let I (st : OmdlSt k q × Bool) : Prop := OmdlRealInv x st.1
  have hinv_init : I (⟨[], []⟩, false) :=
    ⟨RandomPermutation.isPartialBijection_nil, by simp [affSol_nil]⟩
  have hinv {α : Type} (p : OracleComp (OmdlPrimSpec k q) α) s (hs : I s) :=
    OracleComp.run_interpret_invariant _ I (omdlRealInv_withBadFlag x) p s hs
  simp only [omdlPrimGame, omdlPermGame, interp_norm, Probability.PMF.monad_bind_eq_bind]
  refine map_bind_eq_of_step (fun (t : Option (Fin k) → ZMod q) o => id (t o)) id r I
    (map_run_tabulateM _ _ _ _ id rfl r I (omdlRealInv_withBadFlag x)
      (fun o s hs => by
        simpa only [OracleComp.interpret_query, StateT.run, withBadFlag, PMF.map_comp,
          Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, affEval_omdlStartKey, r] using
          omdlRealStep_fwd_map hs (omdlStartKey o)) _ (⟨[], []⟩, false) hinv_init)
    (hinv _ _ hinv_init) _ _ fun u s₁ hs₁ => ?_
  rw [OracleComp.interpret_interpret, OracleComp.interpret_interpret]
  exact OracleComp.run_interpret_map_state_of_invariant _ _ r I
    (fun q => hinv (omdlToPrim q)) (omdlRealStep_query_map x) (D (u none) fun i => u (some i))
    s₁ hs₁

theorem detOmdlGame_eq_real [NeZero q]
    (D : ZMod q → (Fin k → ZMod q) → OracleComp (OmdlOracleSpec q (ZMod q)) (Fin k → ZMod q)) :
    detOmdlGame k D =
      (PMF.uniformOfFintype (Fin k → ZMod q)).bind fun x =>
        ((OracleComp.interpret (withBadFlag (omdlRealStep x)) (omdlPrimGame D)).run
          (⟨[], []⟩, false)).bind fun r => PMF.pure (decide (r.1 = x)) := by
  unfold detOmdlGame
  pmf_swap with x
  have hlazy := RandomPermutation.uniform_interpret_eq_lazy (omdlPermGame x D)
  simp_rw [interpret_evalPerm_omdlPermGame] at hlazy
  have hmap := congrArg (PMF.map Prod.fst) (omdlReal_eq_lazy x D)
  simp only [PMF.map_comp, Function.comp_def] at hmap
  have heq : (PMF.uniformOfFintype (Equiv.Perm (ZMod q))).bind (fun σ =>
      OracleComp.interpret (fun query => PMF.pure (omdlAnswer σ query))
        (D (σ 1) fun i => σ (x i))) =
      ((OracleComp.interpret (withBadFlag (omdlRealStep x)) (omdlPrimGame D)).run
        (⟨[], []⟩, false)).map Prod.fst := hlazy.trans hmap.symm
  simpa only [pmf_norm] using congrArg (·.bind fun guess => PMF.pure (decide (guess = x))) heq

end OmdlSymbolic

end Internal

end Cslib.Crypto.Models.GGMOneMore
