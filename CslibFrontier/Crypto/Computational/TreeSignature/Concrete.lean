/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.TreeSignature.CoinHybrid
public import CslibFrontier.Crypto.Computational.TreeSignature.Reduction
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale

/-!
# Concrete query accounting for stateless tree signatures

Concrete finite-resource query upper bounds for the planted-node and coin-hybrid reductions of
binary stateless tree signatures `Cslib.Crypto.TreeSignature.scheme` ([BonehShoup2023], Section
14.6.3, Theorem 14.6, binary case `q = 2`, open `#5293`):

* **Planted-node reduction query upper bound (`isQueryBounded_indexedForger`,
  `withinAllQueries_indexedForger`)**: every `Q`-query forger maps under `indexedForger` to a
  forger with `IsQueryBounded` upper bound `Q * ((depth n - 1) + 1)` (`Q * depth n` whenever
  `1 ≤ depth n`), giving the corresponding `Game.WithinAllQueries` upper bound. Note that
  `IsQueryBounded` is an upper bound (`≤`), not exact overhead: `indexedForger` only queries its
  external oracle at the single planted slot `target`, so counting up to `1` query per edge
  signing along each queried path over-approximates its actual external query count.
* **Coin-hybrid simulator query upper bound (`isQueryBounded_simulateTreeGame`)**: every `Q`-query
  forger simulates inside `simulateTreeGame` with at most `1 + Q * (2 * (depth n - 1) + 2)` coin
  requests (`1 + Q * (2 * depth n)` whenever `1 ≤ depth n`). By `treeCoinAdversary_apply`,
  `treeCoinAdversary` at `N n` is `simulateTreeGame`, so this is also its coin-query budget.

## Main results

* `Cslib.Crypto.TreeSignature.isQueryBounded_indexedForger`,
  `Cslib.Crypto.TreeSignature.withinAllQueries_indexedForger`: concrete query upper bounds for
  `indexedForger`.
* `Cslib.Crypto.TreeSignature.isQueryBounded_simulateTreeGame`: concrete coin-oracle query budget
  for `simulateTreeGame`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section
  14.6.3, Theorem 14.6 (p. 600).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

namespace TreeSignature

/-! ### Query accounting for `indexedForger` -/

private theorem isQueryBounded_signEdgeM (S : IndexedSignatureScheme)
    (keys : List (List Bool × List Bool)) (target sigCap : ℕ) (path : List Bool)
    (idx u : ℕ) (msg : List Bool) (edges : EdgeSigCache) :
    (signEdgeM S keys target sigCap path idx u msg edges).IsQueryBounded 1 := by
  unfold signEdgeM signEdgeRaw memoize
  cases edges.lookup (path, u) with
  | none =>
    split_ifs
    · have hq : ProbOracleComp.IsQueryBounded
          (List.take sigCap <$> ProbOracleComp.query
            (spec := fun _ : Unit × List Bool => List Bool)
            ((), encProd encUnary encBits (u, msg))) 1 :=
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
      exact hq.bind (m := 0) fun _ => .pure _ 0
    · have hs : ProbOracleComp.IsQueryBounded
          (List.take sigCap <$> ProbOracleComp.sample
            (spec := fun _ : Unit × List Bool => List Bool)
            (S.sign (keys.getD idx ([], [])).2 u msg)) 0 :=
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.sample _)
      exact (hs.bind (m := 0) fun _ => .pure _ 0).mono (Nat.zero_le 1)
  | some _ => exact OracleComp.IsCostBounded.pure _ 1

private theorem isQueryBounded_visitNodeM (cap : ℕ) (path : List Bool)
    (visited : NodeSlotCache) :
    ProbOracleComp.IsQueryBounded (visitNodeM cap path visited) 0 := by
  unfold visitNodeM memoize
  cases visited.lookup path <;>
    exact OracleComp.IsCostBounded.pure (cost := Sum.elim (fun _ => 0) (fun _ => 1)) _ 0

private theorem isQueryBounded_certifyStepPlanted (S : IndexedSignatureScheme)
    (keys : List (List Bool × List Bool)) (target sigCap : ℕ) (leaf : List Bool)
    (st : PlantedCertState) :
    ProbOracleComp.IsQueryBounded (certifyStepPlanted S keys target sigCap leaf st) 1 := by
  unfold certifyStepPlanted
  exact ((isQueryBounded_visitNodeM keys.length
      (st.chain.node ++ [leaf.getD st.chain.node.length false]) st.caches.visited).bind (m := 1)
    fun r => (isQueryBounded_signEdgeM S keys target sigCap st.chain.node st.chain.slot
      (leaf.getD st.chain.node.length false).toNat
      (keys.getD r.1 ([], [])).1 st.caches.edges).bind (m := 0) fun _ => .pure _ 0).mono (by omega)

private theorem isQueryBounded_plantedTreeHandler (S : IndexedSignatureScheme)
    (depth : ℕ → ℕ) (keys : List (List Bool × List Bool)) (target sigCap n : ℕ)
    (req : Unit × List Bool) (state : PlantedState) :
    ((plantedTreeHandler S depth keys target sigCap n req).run state).IsQueryBounded
      ((depth n - 1) + 1) := by
  dsimp only [StateT.run, plantedTreeHandler]
  split_ifs
  · exact OracleComp.IsCostBounded.pure _ _
  · refine ((ProbOracleComp.IsQueryBounded.sample (BitString.sampleList (depth n))).bind
      (m := (depth n - 1) + 1) fun leaf => ?_).mono (by omega)
    split_ifs
    · exact OracleComp.IsCostBounded.pure _ ((depth n - 1) + 1)
    · have hcert : ProbOracleComp.IsQueryBounded
          (certifyPlanted S depth keys target sigCap n leaf
            ⟨state.inner.visited, state.inner.edges⟩) (depth n - 1) := by
        unfold certifyPlanted
        simpa only [Nat.mul_one] using OracleComp.IsCostBounded.iterate
          (isQueryBounded_certifyStepPlanted S keys target sigCap leaf) (depth n - 1) _
      exact hcert.bind fun c =>
        (isQueryBounded_signEdgeM S keys target sigCap c.chain.node c.chain.slot
          (leaf.getLastD false).toNat req.2 c.caches.edges).bind (m := 0) fun _ => .pure _ 0
  · exact OracleComp.IsCostBounded.pure _ _

/-- Every `Q`-query tree forger satisfies the `IsQueryBounded` upper bound
`Q * ((depth n - 1) + 1)` under `indexedForger` (`Q * depth n` whenever `1 ≤ depth n`). -/
theorem isQueryBounded_indexedForger (S : IndexedSignatureScheme)
    (depth slotBound sigCap : ℕ → ℕ) (adversary : Forger) {n Q : ℕ}
    (hQ : ∀ pk, (adversary n pk).IsQueryBounded Q) (vk : List Bool) :
    (indexedForger S depth slotBound sigCap adversary n vk).IsQueryBounded
      (Q * ((depth n - 1) + 1)) := by
  unfold indexedForger indexedForgerAt
  refine ((ProbOracleComp.IsQueryBounded.sample (ProbComp.sampleDyadicIndex (slotBound n))).bind
    (m := Q * ((depth n - 1) + 1)) fun target =>
      ((ProbOracleComp.IsQueryBounded.sample (plantNodeKeys S slotBound n target vk)).bind
        (m := Q * ((depth n - 1) + 1)) fun keys => ?_).mono (by omega)).mono (by omega)
  have hrun := ProbOracleComp.IsCostBounded.run_interpret
    (cost := fun _ => (depth n - 1) + 1) (cost' := fun _ => 1)
    (isQueryBounded_plantedTreeHandler S depth keys target (sigCap n) n)
    ((hQ (encProd encUnary encBits (n, (keys.getD 0 ([], [])).1))).mul_of_le
      (c := (depth n - 1) + 1) (by rintro (_ | _) <;> simp))
    initPlantedState
  exact hrun.bind (m := 0) fun _ => .pure _ 0

/-- When `1 ≤ depth n`, `indexedForger` lifts `Game.WithinAllQueries n Q` to
`Game.WithinAllQueries n (Q * depth n)`. -/
theorem withinAllQueries_indexedForger (S : IndexedSignatureScheme)
    (depth slotBound sigCap : ℕ → ℕ) (adversary : Forger) {n Q : ℕ}
    (hdepth_pos : 1 ≤ depth n) (hQ : Game.WithinAllQueries n Q adversary) :
    Game.WithinAllQueries n (Q * depth n) (indexedForger S depth slotBound sigCap adversary) := by
  intro vk
  have h := isQueryBounded_indexedForger S depth slotBound sigCap adversary hQ vk
  rwa [Nat.sub_add_cancel hdepth_pos] at h

/-! ### Coin-oracle query accounting for `simulateTreeGame` -/

private theorem isQueryBounded_coinRequest (x : List Bool) (L : ℕ) :
    (coinRequest x L).IsQueryBounded 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)

private theorem isQueryBounded_nodeKeyO (S : IndexedSignatureScheme) (T : S.Seeded) (n : ℕ)
    (path : List Bool) : (nodeKeyO S T n path).IsQueryBounded 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_coinRequest _ _)

private theorem isQueryBounded_signAtO (S : IndexedSignatureScheme) (T : S.Seeded)
    (path sk : List Bool) (u : ℕ) (msg : List Bool) :
    (signAtO S T path sk u msg).IsQueryBounded 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_coinRequest _ _)

private theorem isQueryBounded_certifyStepO (S : IndexedSignatureScheme) (T : S.Seeded)
    (n : ℕ) (leaf : List Bool) (st : CertState) :
    ProbOracleComp.IsQueryBounded (certifyStepO S T n leaf st) 2 := by
  unfold certifyStepO
  exact (isQueryBounded_nodeKeyO S T n (st.node ++ [leaf.getD st.node.length false])).bind
    fun child => (isQueryBounded_signAtO S T st.node st.keyPair.2
      (leaf.getD st.node.length false).toNat child.1).bind (m := 0) fun _ => .pure _ 0

private theorem isQueryBounded_signO (S : IndexedSignatureScheme) (T : S.Seeded)
    (depth : ℕ → ℕ) (n : ℕ) (msg : List Bool) :
    (signO S T depth n msg).IsQueryBounded (2 * (depth n - 1) + 2) := by
  unfold signO
  split_ifs
  · refine ((ProbOracleComp.IsQueryBounded.sample (BitString.sampleList (depth n))).bind
      (m := 2 * (depth n - 1) + 2) fun leaf => ?_).mono (by omega)
    have hcert : ProbOracleComp.IsQueryBounded (certifyO S T depth n leaf)
        (1 + (depth n - 1) * 2) := by
      unfold certifyO
      exact (isQueryBounded_nodeKeyO S T n []).bind fun root =>
        OracleComp.IsCostBounded.iterate (isQueryBounded_certifyStepO S T n leaf) (depth n - 1) _
    exact (hcert.bind fun cert => (isQueryBounded_signAtO S T cert.node cert.keyPair.2
      (leaf.getLastD false).toNat msg).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
  · exact OracleComp.IsCostBounded.pure _ _

/-- Every `Q`-query tree forger makes at most `1 + Q * (2 * (depth n - 1) + 2)` coin-oracle
queries inside `simulateTreeGame` (`1 + Q * (2 * depth n)` when `1 ≤ depth n`). -/
theorem isQueryBounded_simulateTreeGame (S : IndexedSignatureScheme) (T : S.Seeded)
    (depth : ℕ → ℕ) (adversary : Forger) {n Q : ℕ}
    (hQ : ∀ pk, (adversary n pk).IsQueryBounded Q) :
    (simulateTreeGame S T depth adversary n).IsQueryBounded (1 + Q * (2 * (depth n - 1) + 2)) := by
  unfold simulateTreeGame
  refine (isQueryBounded_nodeKeyO S T n []).bind fun root => ?_
  have hhandler : ∀ req (queried : List (List Bool)),
      ((signHandler S T depth n req).run queried).IsQueryBounded (2 * (depth n - 1) + 2) := by
    intro req queried
    dsimp only [signHandler, StateT.run]
    exact (isQueryBounded_signO S T depth n req.2).bind (m := 0) fun _ => .pure _ 0
  have hrun := ProbOracleComp.IsCostBounded.run_interpret
    (cost := fun _ => 2 * (depth n - 1) + 2) (cost' := fun _ => 1)
    hhandler
    ((hQ (encProd encUnary encBits (n, root.1))).mul_of_le (c := 2 * (depth n - 1) + 2)
      (by rintro (_ | _) <;> simp))
    ([] : List (List Bool))
  exact hrun.bind (m := 0) fun _ => .pure _ 0

end TreeSignature

end Cslib.Crypto
