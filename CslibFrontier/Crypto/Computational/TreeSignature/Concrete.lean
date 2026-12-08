/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.TreeSignature.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

/-!
# Concrete query accounting and conditional reduction steps for stateless tree signatures

Concrete finite-resource query accounting and conditional `Game.SuccWithin` reduction steps for
binary stateless tree signatures `Cslib.Crypto.TreeSignature.scheme` ([BonehShoup2023], Section
14.6.3, Theorem 14.6, binary case `q = 2`, open `#5293`):

* **Planted-node reduction query accounting (`isQueryBounded_indexedForger`,
  `withinAllQueries_indexedForger`)**: every `Q`-query forger maps under `indexedForger` to a
  `(Q * ((depth n - 1) + 1))`-query indexed forger (`Q * depth n` whenever `1 ≤ depth n`),
  prescribing exact `Game.WithinAllQueries` overhead.
* **Coin-hybrid simulator query accounting (`isQueryBounded_simulateTreeGame`)**: every `Q`-query
  forger simulates inside `simulateTreeGame` with at most `1 + Q * (2 * (depth n - 1) + 2)` coin
  requests (`1 + Q * (2 * depth n)` whenever `1 ≤ depth n`). (`treeCoinAdversary` in
  `CslibFrontier.Crypto.Computational.TreeSignature.CoinHybrid` is not marked `@[expose]`, so coin
  query accounting is proved directly on `simulateTreeGame` without adding `import all`.)
* **Conditional reduction steps (`succWithin_treeIdealGame_of_reduction_within`,
  `succWithin_eufCmaGame_scheme_of_reduction_within`)**: polymorphic over arbitrary resource
  predicates `{TargetWithin}`, `{PRFWithin}`, `{SigWithin}` with explicit `hwithin` hypotheses.

Note on `#5285`: `succWithin_treeIdealGame_of_reduction_within` and
`succWithin_eufCmaGame_scheme_of_reduction_within` are conditional algebraic reduction steps
lifting `succProbability_treeIdealGame_le` and `succProbability_eufCmaGame_scheme_le` into
`Game.SuccWithin`, with no machine halting-time or finite-control description-size certificate
(`#4088`, `#5285`, `#5293`). They are steps toward Theorem 14.6 in the binary `q = 2` setting
(`prfCoins` over a length-preserving PRF), not the full cited theorem.

## Main results

* `Cslib.Crypto.TreeSignature.isQueryBounded_indexedForger`,
  `Cslib.Crypto.TreeSignature.withinAllQueries_indexedForger`: concrete query preservation for
  `indexedForger`.
* `Cslib.Crypto.TreeSignature.isQueryBounded_simulateTreeGame`: concrete coin-oracle query budget
  for `simulateTreeGame`.
* `Cslib.Crypto.TreeSignature.succWithin_treeIdealGame_of_reduction_within`,
  `Cslib.Crypto.TreeSignature.succWithin_eufCmaGame_scheme_of_reduction_within`: polymorphic
  conditional `Game.SuccWithin` steps for `treeIdealGame` and `TreeSignature.scheme`
  (`#4088`, `#5285`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section
  14.6.3, Theorem 14.6 (p. 600).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

namespace TreeSignature

/-! ### Generic query-cost scaling helpers -/

private theorem isQueryBounded_iterate {Operation State : Type}
    (k : ℕ) (step : State → WordOracleComp Operation State) (cost : ℕ)
    (hstep : ∀ s, ProbOracleComp.IsQueryBounded (step s) cost) (init : State) :
    ProbOracleComp.IsQueryBounded (OracleComp.iterate k step init) (k * cost) := by
  induction k with
  | zero =>
    rw [OracleComp.iterate_zero, Nat.zero_mul]
    exact OracleComp.IsCostBounded.pure (cost := Sum.elim (fun _ => 0) (fun _ => 1)) init 0
  | succ k ih =>
    rw [OracleComp.iterate_succ, Nat.succ_mul]
    exact ih.bind hstep

private theorem probOracleComp_bind_mono {Operation α β : Type}
    {spec : Operation → Type} {prog : ProbOracleComp spec α}
    {next : α → ProbOracleComp spec β} {q₁ q₂ q : ℕ}
    (h₁ : ProbOracleComp.IsQueryBounded prog q₁)
    (h₂ : ∀ a, ProbOracleComp.IsQueryBounded (next a) q₂) (hq : q₁ + q₂ ≤ q) :
    ProbOracleComp.IsQueryBounded (prog >>= next) q :=
  (h₁.bind h₂).mono hq

private theorem probOracleComp_bind_pure {Operation α β : Type}
    {spec : Operation → Type} {prog : ProbOracleComp spec α}
    (f : α → β) {q : ℕ} (h : ProbOracleComp.IsQueryBounded prog q) :
    ProbOracleComp.IsQueryBounded (prog >>= fun a => pure (f a)) q :=
  probOracleComp_bind_mono h (fun a => OracleComp.IsCostBounded.pure (f a) 0) (by omega)

private theorem probOracleComp_isCostBounded_const_mul {Operation α : Type}
    {spec : Operation → Type} {prog : ProbOracleComp spec α} {q c : ℕ}
    (h : prog.IsQueryBounded q) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => c)) prog (q * c) := by
  induction h with
  | pure a n => exact .pure a (n * c)
  | liftBind call cont n _ ih =>
    cases call with
    | inl s =>
      simp only [Sum.elim_inl, Nat.add_zero] at ih ⊢
      exact .liftBind (Sum.inl s) cont (n * c) ih
    | inr ext =>
      simp only [Sum.elim_inr]
      rw [Nat.add_mul, Nat.one_mul]
      exact .liftBind (Sum.inr ext) cont (n * c) ih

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
      exact probOracleComp_bind_pure _ hq
    · have hs : ProbOracleComp.IsQueryBounded
          (List.take sigCap <$> ProbOracleComp.sample
            (spec := fun _ : Unit × List Bool => List Bool)
            (S.sign (keys.getD idx ([], [])).2 u msg)) 0 :=
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.sample _)
      exact (probOracleComp_bind_pure _ hs).mono (Nat.zero_le 1)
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
  exact probOracleComp_bind_mono (q₂ := 1)
    (isQueryBounded_visitNodeM keys.length
      (st.chain.node ++ [leaf.getD st.chain.node.length false]) st.caches.visited)
    (fun r => probOracleComp_bind_pure _
      (isQueryBounded_signEdgeM S keys target sigCap st.chain.node st.chain.slot
        (leaf.getD st.chain.node.length false).toNat
        (keys.getD r.1 ([], [])).1 st.caches.edges))
    (by omega)

private theorem isQueryBounded_plantedTreeHandler (S : IndexedSignatureScheme)
    (depth : ℕ → ℕ) (keys : List (List Bool × List Bool)) (target sigCap n : ℕ)
    (req : Unit × List Bool) (state : PlantedState) :
    ((plantedTreeHandler S depth keys target sigCap n req).run state).IsQueryBounded
      ((depth n - 1) + 1) := by
  dsimp only [StateT.run, plantedTreeHandler]
  split_ifs
  · exact OracleComp.IsCostBounded.pure _ _
  · refine probOracleComp_bind_mono (q₂ := (depth n - 1) + 1)
      (ProbOracleComp.IsQueryBounded.sample (BitString.sampleList (depth n)))
      (fun leaf => ?_) (by omega)
    split_ifs
    · exact OracleComp.IsCostBounded.pure _ ((depth n - 1) + 1)
    · have hcert : ProbOracleComp.IsQueryBounded
          (certifyPlanted S depth keys target sigCap n leaf
            ⟨state.inner.visited, state.inner.edges⟩) (depth n - 1) := by
        unfold certifyPlanted
        simpa only [Nat.mul_one] using isQueryBounded_iterate (depth n - 1)
          (certifyStepPlanted S keys target sigCap leaf) 1
          (isQueryBounded_certifyStepPlanted S keys target sigCap leaf) _
      exact probOracleComp_bind_mono hcert
        (fun c => probOracleComp_bind_pure _
          (isQueryBounded_signEdgeM S keys target sigCap c.chain.node c.chain.slot
            (leaf.getLastD false).toNat req.2 c.caches.edges))
        le_rfl
  · exact OracleComp.IsCostBounded.pure _ _

/-- Every `Q`-query tree forger compiles under `indexedForger` to a
`(Q * ((depth n - 1) + 1))`-query
indexed forger (i.e., `Q * depth n` whenever `1 ≤ depth n`). -/
theorem isQueryBounded_indexedForger (S : IndexedSignatureScheme)
    (depth slotBound sigCap : ℕ → ℕ) (adversary : Forger) {n Q : ℕ}
    (hQ : ∀ pk, (adversary n pk).IsQueryBounded Q) (vk : List Bool) :
    (indexedForger S depth slotBound sigCap adversary n vk).IsQueryBounded
      (Q * ((depth n - 1) + 1)) := by
  unfold indexedForger indexedForgerAt
  refine probOracleComp_bind_mono (q₂ := Q * ((depth n - 1) + 1))
    (ProbOracleComp.IsQueryBounded.sample (ProbComp.sampleDyadicIndex (slotBound n)))
    (fun target => probOracleComp_bind_mono (q₂ := Q * ((depth n - 1) + 1))
      (ProbOracleComp.IsQueryBounded.sample (plantNodeKeys S slotBound n target vk))
      (fun keys => ?_) (by omega))
    (by omega)
  have hrun := ProbOracleComp.IsCostBounded.run_interpret
    (cost := fun _ => (depth n - 1) + 1) (cost' := fun _ => 1)
    (isQueryBounded_plantedTreeHandler S depth keys target (sigCap n) n)
    (probOracleComp_isCostBounded_const_mul (hQ (encProd encUnary encBits
      (n, (keys.getD 0 ([], [])).1))))
    initPlantedState
  exact probOracleComp_bind_pure _ hrun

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
  exact probOracleComp_bind_mono
    (isQueryBounded_nodeKeyO S T n (st.node ++ [leaf.getD st.node.length false]))
    (fun child => probOracleComp_bind_pure _
      (isQueryBounded_signAtO S T st.node st.keyPair.2
        (leaf.getD st.node.length false).toNat child.1))
    le_rfl

private theorem isQueryBounded_signO (S : IndexedSignatureScheme) (T : S.Seeded)
    (depth : ℕ → ℕ) (n : ℕ) (msg : List Bool) :
    (signO S T depth n msg).IsQueryBounded (2 * (depth n - 1) + 2) := by
  unfold signO
  split_ifs
  · refine probOracleComp_bind_mono (q₂ := 2 * (depth n - 1) + 2)
      (ProbOracleComp.IsQueryBounded.sample (BitString.sampleList (depth n)))
      (fun leaf => ?_) (by omega)
    have hcert : ProbOracleComp.IsQueryBounded (certifyO S T depth n leaf)
        (1 + (depth n - 1) * 2) := by
      unfold certifyO
      exact probOracleComp_bind_mono (isQueryBounded_nodeKeyO S T n [])
        (fun root => isQueryBounded_iterate (depth n - 1) (certifyStepO S T n leaf) 2
          (isQueryBounded_certifyStepO S T n leaf) _)
        le_rfl
    exact probOracleComp_bind_mono hcert
      (fun cert => probOracleComp_bind_pure _
        (isQueryBounded_signAtO S T cert.node cert.keyPair.2
          (leaf.getLastD false).toNat msg))
      (by omega)
  · exact OracleComp.IsCostBounded.pure _ _

/-- Every `Q`-query tree forger makes at most `1 + Q * (2 * (depth n - 1) + 2)` coin-oracle
queries inside `simulateTreeGame` (`1 + Q * (2 * depth n)` when `1 ≤ depth n`). -/
theorem isQueryBounded_simulateTreeGame (S : IndexedSignatureScheme) (T : S.Seeded)
    (depth : ℕ → ℕ) (adversary : Forger) {n Q : ℕ}
    (hQ : ∀ pk, (adversary n pk).IsQueryBounded Q) :
    (simulateTreeGame S T depth adversary n).IsQueryBounded (1 + Q * (2 * (depth n - 1) + 2)) := by
  unfold simulateTreeGame
  refine probOracleComp_bind_mono (isQueryBounded_nodeKeyO S T n []) (fun root => ?_) le_rfl
  have hhandler : ∀ req (queried : List (List Bool)),
      ((signHandler S T depth n req).run queried).IsQueryBounded (2 * (depth n - 1) + 2) := by
    intro req queried
    dsimp only [signHandler, StateT.run]
    exact probOracleComp_bind_pure _ (isQueryBounded_signO S T depth n req.2)
  have hrun := ProbOracleComp.IsCostBounded.run_interpret
    (cost := fun _ => 2 * (depth n - 1) + 2) (cost' := fun _ => 1)
    hhandler
    (probOracleComp_isCostBounded_const_mul (hQ (encProd encUnary encBits (n, root.1))))
    ([] : List (List Bool))
  exact probOracleComp_bind_pure _ hrun

/-! ### Conditional reduction steps in `Game.SuccWithin` -/

/-- **Conditional concrete reduction step for `treeIdealGame`** ([BonehShoup2023], Section 14.6.3,
Theorem 14.6, binary case `q = 2`) over arbitrary resource predicates `{TargetWithin}` and
`{SigWithin}`: given a target query budget `Q` and `hwithin` lifting target forgers to
`indexedForger` inside `SigWithin`, `treeIdealGame` inherits bound
`dyadicSize (slotBound n) * ε_sig n (mapRes n r) + (Q n r ^ 2 : ℝ≥0) / 2 ^ (depth n + 1)`.

Note on `#5285`: conditional algebraic reduction step with no machine runtime or description-size
certificate. -/
theorem succWithin_treeIdealGame_of_reduction_within
    {TargetResource SigResource : Type*}
    (S : IndexedSignatureScheme) (T : S.Seeded) (depth N slotBound sigCap : ℕ → ℕ)
    (hcap : ∀ n, 2 ≤ S.capacity n) (hdepth_pos : ∀ n, 1 ≤ depth n)
    (hwidth : ∀ n, 2 * depth n + 4 ≤ N n) (hkgBudget : ∀ n, T.keyGenBudget n ≤ N n)
    (hsgBudget : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeMsg S n msg → T.signBudget keys.2 u msg ≤ N n)
    (hsigCap : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeMsg S n msg → ∀ σ ∈ (ProbComp.eval (S.sign keys.2 u msg)).support, σ.length ≤ sigCap n)
    {TargetWithin : ℕ → TargetResource → Forger → Prop}
    {SigWithin : ℕ → SigResource → IndexedForger → Prop}
    {ε_sig : ℕ → SigResource → ℝ≥0}
    (hSig : Game.SuccWithin (fun B n => ProbComp.eval (S.indexedEufCmaGame B n)) SigWithin ε_sig)
    (mapRes : ℕ → TargetResource → SigResource)
    (Q : ℕ → TargetResource → ℕ)
    (hslot : ∀ n r, Q n r * depth n ≤ slotBound n)
    (hq : ∀ n r adversary, TargetWithin n r adversary →
      ∀ root ∈ (ProbComp.eval (S.keyGen n)).support,
        (adversary n (encProd encUnary encBits (n, root.1))).IsQueryBounded (Q n r))
    (hwithin : ∀ n r adversary, TargetWithin n r adversary →
      SigWithin n (mapRes n r) (indexedForger S depth slotBound sigCap adversary)) :
    Game.SuccWithin (fun A n => ProbComp.eval (treeIdealGame S T depth N A n)) TargetWithin
      (fun n r => (dyadicSize (slotBound n) : ℝ≥0) * ε_sig n (mapRes n r) +
        (Q n r ^ 2 : ℝ≥0) / 2 ^ (depth n + 1)) :=
  Game.SuccWithin.of_reduction hSig (indexedForger S depth slotBound sigCap) mapRes
    (fun n _ => (dyadicSize (slotBound n) : ℝ≥0))
    (fun n r => (Q n r ^ 2 : ℝ≥0) / 2 ^ (depth n + 1)) hwithin fun n r adversary hw =>
      succProbability_treeIdealGame_le S T depth N slotBound sigCap (hcap n) (hdepth_pos n)
        (hwidth n) (hkgBudget n) (hsgBudget n) (hslot n r) (hsigCap n) adversary
        (hq n r adversary hw)

/-- **Conditional concrete reduction step for `TreeSignature.scheme`** ([BonehShoup2023], Section
14.6.3, Theorem 14.6, binary case `q = 2`, open `#5293`) over arbitrary resource predicates
`{TargetWithin}`, `{PRFWithin}`, and `{SigWithin}`: combines a concrete PRF indistinguishability
bound `ε_prf` at `N n` (via `coinDistinguisher (treeCoinAdversary …)`) and a concrete indexed
EUF-CMA bound `ε_sig` at `n` (via `indexedForger`).

Note on `#5285`: this helper adds no machine halting-time or finite-control description-size
certificate, assumes length-preserving `prfCoins` (`#5293`), and does not resolve asymptotic
security when instantiated with size-unbounded computational predicates. -/
theorem succWithin_eufCmaGame_scheme_of_reduction_within
    {TargetResource PRFResource SigResource : Type*}
    (S : IndexedSignatureScheme) (T : S.Seeded)
    (family : List Bool → List Bool → List Bool)
    (depth N inv slotBound sigCap : ℕ → ℕ)
    (hcoins : ComputableInPolyTime
      (fun ((k, input, length) : List Bool × List Bool × ℕ) => prfCoins family k input length)
      (encProd encBits (encProd encBits encUnary)) encBits)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcap : ∀ n, 2 ≤ S.capacity n) (hdepth_pos : ∀ n, 1 ≤ depth n) (hinv : ∀ n, inv (N n) = n)
    (hwidth : ∀ n, 2 * depth n + 4 ≤ N n) (hkgBudget : ∀ n, T.keyGenBudget n ≤ N n)
    (hsgBudget : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeMsg S n msg → T.signBudget keys.2 u msg ≤ N n)
    (hsigCap : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeMsg S n msg → ∀ σ ∈ (ProbComp.eval (S.sign keys.2 u msg)).support, σ.length ≤ sigCap n)
    {TargetWithin : ℕ → TargetResource → Forger → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {SigWithin : ℕ → SigResource → IndexedForger → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0} {ε_sig : ℕ → SigResource → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n)) PRFWithin ε_prf)
    (hSig : Game.SuccWithin (fun B n => ProbComp.eval (S.indexedEufCmaGame B n)) SigWithin ε_sig)
    (mapPrfRes : ℕ → TargetResource → PRFResource)
    (mapSigRes : ℕ → TargetResource → SigResource)
    (Q : ℕ → TargetResource → ℕ)
    (hslot : ∀ n r, Q n r * depth n ≤ slotBound n)
    (hq : ∀ n r adversary, TargetWithin n r adversary →
      ∀ root ∈ (ProbComp.eval (S.keyGen n)).support,
        (adversary n (encProd encUnary encBits (n, root.1))).IsQueryBounded (Q n r))
    (hprfWithin : ∀ n r adversary, TargetWithin n r adversary →
      PRFWithin (N n) (mapPrfRes n r)
        (coinDistinguisher (treeCoinAdversary S T depth N inv adversary)))
    (hsigWithin : ∀ n r adversary, TargetWithin n r adversary →
      SigWithin n (mapSigRes n r) (indexedForger S depth slotBound sigCap adversary)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        ((scheme S T (prfCoins family) N depth hcoins hN hdepth hcap hdepth_pos).eufCmaGame A n))
      TargetWithin
      (fun n r => ε_prf (N n) (mapPrfRes n r) +
        (dyadicSize (slotBound n) : ℝ≥0) * ε_sig n (mapSigRes n r) +
        (Q n r ^ 2 : ℝ≥0) / 2 ^ (depth n + 1)) := by
  intro n r adversary hw
  have hle := succProbability_eufCmaGame_scheme_le S T family depth N inv slotBound sigCap
    hcoins hN hdepth hcap hdepth_pos hinv (hwidth n) (hkgBudget n) (hsgBudget n) (hslot n r)
    (hsigCap n) adversary (hq n r adversary hw)
  have hp := hPRF (N n) (mapPrfRes n r)
    (coinDistinguisher (treeCoinAdversary S T depth N inv adversary)) (hprfWithin n r adversary hw)
  have hs := hSig n (mapSigRes n r)
    (indexedForger S depth slotBound sigCap adversary) (hsigWithin n r adversary hw)
  exact hle.trans (add_le_add (add_le_add hp (mul_le_mul_of_nonneg_left hs zero_le)) le_rfl)

end TreeSignature

end Cslib.Crypto
