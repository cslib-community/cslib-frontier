/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform

/-!
# Shared Ideal Random Oblivious Transfer Correlation

Provides the canonical `k`-parallel 1-out-of-2 random oblivious transfer specification, dealer
distribution, memoryless ideal world, and selected/unselected-pad split equivalence over any finite
alphabet `R`:

* `randomOTSpec k R`: slot `0` (sender) receives `Fin k → Bool → R`, and slot `1` (receiver)
  receives random choice bits and selected entries `(Fin k → Bool) × (Fin k → R)`.
* `randomOTDist k R`: uniform joint `PMF` sampling independent `(r, b)` and answering
  `randomOTAnswer r b`, shared by both the bit-pair dealer `idealROT` (`OT.CorrelatedBound`) and
  the ideal world `randomOTWorld k R` (`MPC.OTPrecomputation`).
* `randomOTSplitEquiv k R` & `randomOTDist_eq_reparam k R`: bijection and exact distribution
  reparameterization splitting `r : Fin k → Bool → R` into receiver-selected pairs `(b, rb)` and
  independent unselected pads `rnot`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.randomOTSpec`,
  `Cslib.Crypto.Protocols.MPC.randomOTAnswer`,
  `Cslib.Crypto.Protocols.MPC.randomOTDist`,
  `Cslib.Crypto.Protocols.MPC.randomOTWorld`,
  `Cslib.Crypto.Protocols.MPC.randomOTSplitEquiv`: ideal `k`-fold Random-OT oracle, joint dealer
  law, memoryless world, and pad-splitting equivalence.

## Main results

* `Cslib.Crypto.Protocols.MPC.eval_randomOTWorld`: evaluation law of `randomOTWorld k R`.
* `Cslib.Crypto.Protocols.MPC.isCostBounded_randomOTWorld_iff`,
  `Cslib.Crypto.Protocols.MPC.isQueryBounded_randomOTWorld_iff`: exact sampling budget of one
  `randomOTWorld k R` activation under any cost function, and its unit-cost form `2 ≤ n`.
* `Cslib.Crypto.Protocols.MPC.randomOTDist_eq_reparam`: reparameterization of `randomOTDist k R`
  into independent `(b, rb)` and unselected pads `rnot`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability Cslib.ProbComp

/-- Specification for `k` parallel 1-out-of-2 random oblivious transfers over `R`: slot `0`
(sender) receives pairs `Fin k → Bool → R`, and slot `1` (receiver) receives random choice bits
and selected values `(Fin k → Bool) × (Fin k → R)`. -/
@[expose, reducible] def randomOTSpec (k : ℕ) (R : Type) : MultiOracleSpec where
  Op := Unit
  arity _ := 2
  Query _ _ := Unit
  Answer _ s := match s with | ⟨0, _⟩ => Fin k → Bool → R | ⟨1, _⟩ => (Fin k → Bool) × (Fin k → R)

/-- Answer tuple for `randomOTSpec k R` from sender pairs `r` and receiver bits `b`. -/
@[expose] def randomOTAnswer {k : ℕ} {R : Type} (r : Fin k → Bool → R) (b : Fin k → Bool) :
    (s : Fin 2) → (randomOTSpec k R).Answer () s
  | ⟨0, _⟩ => r
  | ⟨1, _⟩ => (b, fun j => r j (b j))

/-- Canonical joint Random-OT distribution over `R`: draws independent uniform sender pairs
`r : Fin k → Bool → R` and receiver bits `b : Fin k → Bool` and answers `randomOTAnswer r b`. -/
@[expose] noncomputable def randomOTDist (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    PMF ((i : Fin 2) → (randomOTSpec k R).Answer () i) :=
  (PMF.uniformOfFintype ((Fin k → Bool → R) × (Fin k → Bool))).map
    fun p => randomOTAnswer p.fst p.snd

/-- Memoryless ideal world for `randomOTSpec k R`: draws independent uniform sender pairs
`r : Fin k → Bool → R` and receiver bits `b : Fin k → Bool` and answers `randomOTAnswer r b`. -/
noncomputable def randomOTWorld (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    MultiOracleWorld (randomOTSpec k R) :=
  fun _ _ => do
    let r ← ProbComp.uniform (Fin k → Bool → R)
    let b ← ProbComp.uniform (Fin k → Bool)
    return randomOTAnswer r b

/-- Joint evaluation law for `randomOTWorld k R`: each oracle call samples `randomOTDist k R`. -/
@[simp] theorem eval_randomOTWorld (k : ℕ) (R : Type) [Fintype R] [Nonempty R]
    (op : (randomOTSpec k R).Op)
    (q : (s : Fin ((randomOTSpec k R).arity op)) → (randomOTSpec k R).Query op s) :
    ProbComp.eval (randomOTWorld k R op q) = randomOTDist k R := by
  simp only [randomOTWorld, randomOTDist, pmf_norm, bind_pure_comp, ProbComp.eval_uniform,
    PMF.uniformOfFintype_bind_map]

private theorem isCostBounded_uniform_bind_iff (cost : ℕ → ℕ) (α : Type) [Fintype α] [Nonempty α]
    {β : Type} (cont : α → ProbComp β) (n : ℕ) :
    OracleComp.IsCostBounded cost (ProbComp.uniform α >>= cont) n ↔
      cost (Fintype.card α - 1) ≤ n ∧
        ∀ a : α, OracleComp.IsCostBounded cost (cont a) (n - cost (Fintype.card α - 1)) := by
  let f : Fin (Fintype.card α - 1 + 1) → α := fun i =>
    (Fintype.equivFin α).symm (Fin.cast (Nat.sub_add_cancel Fintype.card_pos) i)
  have hf : Function.Surjective f :=
    (Fintype.equivFin α).symm.surjective.comp
      (Equiv.surjective (finCongr (Nat.sub_add_cancel Fintype.card_pos)))
  have hbind : (ProbComp.uniform α >>= cont) =
      (OracleComp.query (spec := unifSpec) (Fintype.card α - 1) >>= fun i => cont (f i)) := by
    change PFunctor.FreeM.bind
      (PFunctor.FreeM.map f (OracleComp.query (Fintype.card α - 1))) cont = _
    rw [← PFunctor.FreeM.bind_pure_comp, PFunctor.FreeM.bind_eq_bind,
      PFunctor.FreeM.bind_eq_bind, bind_assoc]
    simp only [Function.comp_apply, pure_bind]
  change OracleComp.IsCostBounded cost (ProbComp.uniform α >>= cont) n ↔ _
  rw [hbind]
  change OracleComp.IsCostBounded cost
      (PFunctor.FreeM.liftBind (P := ⟨ℕ, unifSpec⟩) (Fintype.card α - 1) fun i => cont (f i)) n ↔ _
  rw [OracleComp.IsCostBounded.liftBind_iff]
  exact and_congr_right fun _ =>
    (hf.forall (p := fun a =>
      OracleComp.IsCostBounded cost (cont a) (n - cost (Fintype.card α - 1)))).symm

/-- Exact generalized sampling cost of `randomOTWorld k R`: each oracle call draws once from
`Fin k → Bool → R` (parameter `Fintype.card R ^ (2 * k) - 1`) and once from `Fin k → Bool`
(parameter `2 ^ k - 1`), so a budget `n` suffices exactly when it covers both draws. -/
theorem isCostBounded_randomOTWorld_iff (cost : ℕ → ℕ) (k : ℕ) (R : Type)
    [Fintype R] [Nonempty R] (op : (randomOTSpec k R).Op)
    (q : (s : Fin ((randomOTSpec k R).arity op)) → (randomOTSpec k R).Query op s) (n : ℕ) :
    OracleComp.IsCostBounded cost (randomOTWorld k R op q) n ↔
      cost (Fintype.card R ^ (2 * k) - 1) + cost (2 ^ k - 1) ≤ n := by
  have hcard1 : Fintype.card (Fin k → Bool → R) = Fintype.card R ^ (2 * k) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul]
  have hcard2 : Fintype.card (Fin k → Bool) = 2 ^ k := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcont (m : ℕ) : (∀ r : Fin k → Bool → R,
      OracleComp.IsCostBounded cost
        (ProbComp.uniform (Fin k → Bool) >>= fun b => pure (randomOTAnswer r b)) m) ↔
      cost (2 ^ k - 1) ≤ m := by
    simp_rw [isCostBounded_uniform_bind_iff, hcard2]
    exact ⟨fun h => (h (Classical.arbitrary _)).1, fun hle _ => ⟨hle, fun _ => .pure _ _⟩⟩
  dsimp only [randomOTWorld]
  rw [isCostBounded_uniform_bind_iff, hcard1, hcont]
  omega

/-- Exact unit-query threshold for `randomOTWorld k R`: regardless of `k` and `R`, each oracle
activation makes `2` uniform sampling queries (`IsQueryBounded` holds iff `2 ≤ n`). -/
theorem isQueryBounded_randomOTWorld_iff (k : ℕ) (R : Type) [Fintype R] [Nonempty R]
    (op : (randomOTSpec k R).Op)
    (q : (s : Fin ((randomOTSpec k R).arity op)) → (randomOTSpec k R).Query op s) (n : ℕ) :
    (randomOTWorld k R op q).IsQueryBounded n ↔ 2 ≤ n :=
  isCostBounded_randomOTWorld_iff (fun _ => 1) k R op q n

/-- Splitting equivalence between `(r, b) : (Fin k → Bool → R) × (Fin k → Bool)` and
`((b, fun j => r j (b j)), fun j => r j (!(b j)))`. -/
@[expose] def randomOTSplitEquiv (k : ℕ) (R : Type) :
    ((Fin k → Bool → R) × (Fin k → Bool)) ≃
      (((Fin k → Bool) × (Fin k → R)) × (Fin k → R)) where
  toFun p := ((p.snd, fun j => p.fst j (p.snd j)), fun j => p.fst j (!(p.snd j)))
  invFun := fun ((b, rb), rnot) => (fun j bit => if bit = b j then rb j else rnot j, b)
  left_inv p := by
    refine Prod.ext (funext fun j => funext fun bit => ?_) rfl
    by_cases hbit : bit = p.snd j
    · simp [hbit]
    · simp [Bool.eq_not_of_ne hbit]
  right_inv q := by
    refine Prod.ext (Prod.ext rfl (funext fun j => by simp)) (funext fun j => by simp)

/-- Reparameterization of `randomOTDist k R`: first draw the receiver's view `(b, rb)` uniformly,
then draw independent unselected sender pads `rnot`, reconstructing `r`. -/
theorem randomOTDist_eq_reparam (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    randomOTDist k R =
      (PMF.uniformOfFintype ((Fin k → Bool) × (Fin k → R))).bind fun rb =>
        (PMF.uniformOfFintype (Fin k → R)).map fun rnot =>
          randomOTAnswer (fun j bit => if bit = rb.fst j then rb.snd j else rnot j) rb.fst := by
  rw [randomOTDist, ← PMF.uniformOfFintype_map_equiv (randomOTSplitEquiv k R).symm,
    _root_.PMF.map_comp, PMF.uniformOfFintype_bind_map]
  rfl

end Cslib.Crypto.Protocols.MPC
