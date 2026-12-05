/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.Commitment

/-!
# Concrete Lower Bounds & Refutations for Plain-Model UC Bit Commitment

Strengthens `CslibFrontier.Crypto.Protocols.UC.Impossibility.Commitment` to pointwise
query-bounded `Game.IndistinguishableWithin` lower bounds and refutations (`#11047`, `#8377`,
`#6043`, `#4088`), avoiding polynomial schedule packaging in concrete impossibility proofs:

- Given per-query verification budget `pV` and simulator budget `tS` on `C = {1}`, every pair
  of concrete `Game.IndistinguishableWithin` claims at query budgets `pV + 4` (`C = {1}`) and
  `3 * tS + 4` (`C = {0}`) satisfies
  `scheme.acceptProb κ false + scheme.acceptProb κ true ≤ 1 + 2 * ε₁ + 2 * ε₀`.
- Refutes `Game.IndistinguishableWithin` against `OracleComp.IsQueryBounded (Z κ []) q` for any
  plain-model simulator whenever `1 + 2 * ε κ (pV + 4) + 2 * ε κ (3 * tS + 4) < acceptSum`.
- For perfectly complete schemes, refutes `Game.IndistinguishableWithin` whenever
  `ε κ (pV + 4) + ε κ (3 * tS + 4) < 1 / 2` (and refutes any constant `ε < 1 / 4` or `ε = 0`).

## Main results

* `Cslib.Crypto.Protocols.UC.isQueryBounded_corruptReceiverEnv`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_corruptCommitterEnv`: pointwise (non-polynomial)
  query bounds `pV + 4` and `3 * tS + 4` on the Canetti–Fischlin distinguishing environments.
* `Cslib.Crypto.Protocols.UC.acceptProb_add_le_of_indistinguishableWithin`: concrete error
  trade-off from `Game.IndistinguishableWithin` at `C = {1}` and `C = {0}`.
* `Cslib.Crypto.Protocols.UC.not_plainCommitment_indistinguishableWithin`: concrete refutation
  of `Game.IndistinguishableWithin` for any simulator `S` when `1 + 2 * ε₁ + 2 * ε₀ < acceptSum`.
* `Cslib.Crypto.Protocols.UC.not_plainCommitment_perfectlyComplete_indistinguishableWithin`:
  concrete refutation for perfectly complete schemes when
  `ε κ (pV + 4) + ε κ (3 * tS + 4) < 1 / 2`.
* `Cslib.Crypto.Protocols.UC.not_plainCommitment_indistinguishableWithin_const_quarter`:
  refutation of any constant concrete error `< 1 / 4` (including `0`) for perfectly complete
  schemes.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

/-! ### Pointwise query bounds on the Canetti–Fischlin distinguishing environments -/

/-- Pointwise query bound `pV + 4` on `corruptReceiverEnv scheme b κ z` whenever `scheme.verify κ`
makes at most `pV` calls. -/
theorem isQueryBounded_corruptReceiverEnv {CommitMsg OpenMsg : Type}
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg} {κ pV : ℕ}
    (hV : ∀ c o, (scheme.verify κ c o).IsQueryBounded pV) (b : Bool) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptReceiverEnv scheme b κ z) (pV + 4) := by
  let schemeκ : PlainCommitmentScheme CommitMsg OpenMsg := {
    scheme with
    verify := fun _ => scheme.verify κ }
  have hpoly : (corruptReceiverEnv schemeκ b).PolyBounded (Polynomial.C pV + 4) :=
    corruptReceiverEnv_polyBounded (fun _ c o => by
      rw [Polynomial.eval_C]; exact hV c o) b
  have hk := hpoly κ z
  rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_ofNat] at hk
  exact hk

private theorem isQueryBounded_corruptCommitterPrefix {CommitMsg OpenMsg : Type}
    {S₁ : PlainCommitmentSim CommitMsg OpenMsg} {κ tS : ℕ}
    (hS : (S₁ κ {1}).IsBounded tS) :
    OracleComp.IsQueryBounded (corruptCommitterPrefix S₁ κ) (2 * tS + 1) := by
  refine (Machine.isQueryBounded_sample (isQueryBounded_simCommit hS)).bind fun x => ?_
  rcases x with ⟨_ | ⟨(_ | _) | _ | _⟩, _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

private theorem isQueryBounded_corruptCommitterSuffix {CommitMsg OpenMsg : Type}
    {S₁ : PlainCommitmentSim CommitMsg OpenMsg} {κ tS : ℕ}
    (hS : (S₁ κ {1}).IsBounded tS) (b : Bool) (pre : Option ((S₁ κ {1}).State × Bool)) :
    OracleComp.IsQueryBounded (corruptCommitterSuffix S₁ b κ pre) (tS + 3) := by
  rcases pre with _ | ⟨st₁, recDel₁⟩
  · exact OracleComp.IsCostBounded.pure _ _
  · rw [show tS + 3 = 1 + (tS + (1 + 1)) by omega]
    refine (OracleComp.IsCostBounded.query _).bind fun recOut => ?_
    split_ifs <;> try exact OracleComp.IsCostBounded.pure _ _
    refine (Machine.isQueryBounded_sample (isQueryBounded_simOpen hS b st₁ recDel₁)).bind
      fun r₂ => ?_
    rcases r₂ with _ | ⟨_ | (_ | _) | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
    exact (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- Pointwise query bound `3 * tS + 4` on `corruptCommitterEnv S₁ b κ z` whenever `S₁ κ {1}` has
per-activation call budget `tS`. -/
theorem isQueryBounded_corruptCommitterEnv {CommitMsg OpenMsg : Type}
    {S₁ : PlainCommitmentSim CommitMsg OpenMsg} {κ tS : ℕ}
    (hS : (S₁ κ {1}).IsBounded tS) (b : Bool) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptCommitterEnv S₁ b κ z) (3 * tS + 4) := by
  refine ((isQueryBounded_corruptCommitterPrefix hS).bind fun pre =>
    isQueryBounded_corruptCommitterSuffix hS b pre).mono (by omega)

/-! ### Concrete lower bounds and `Game.IndistinguishableWithin` refutations -/

/-- **Concrete Canetti–Fischlin Trade-Off from `Game.IndistinguishableWithin`:** if `scheme` and
simulator `S` satisfy concrete query-bounded `Game.IndistinguishableWithin` at `C = {1}` (with error
`ε₁`) and `C = {0}` (with error `ε₀`), then
`scheme.acceptProb κ false + scheme.acceptProb κ true ≤
  1 + 2 * ε₁ κ (pV + 4) + 2 * ε₀ κ (3 * tS + 4)`. -/
theorem acceptProb_add_le_of_indistinguishableWithin {CommitMsg OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg}
    {S : PlainCommitmentSim CommitMsg OpenMsg} {κ pV tS : ℕ}
    (hV : ∀ c o, (scheme.verify κ c o).IsQueryBounded pV)
    (hS : (S κ {1}).IsBounded tS) {ε₁ ε₀ : ℕ → ℕ → ℝ≥0}
    (h1 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
        (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg))) κ' =>
        (exec scheme.toProtocol (dummyAdversary 2 _ _) {1} Z κ' []).eval)
      (fun Z κ' => (exec fcom.toProtocol S {1} Z κ' []).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' []) q) ε₁)
    (h0 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
        (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg))) κ' =>
        (exec scheme.toProtocol (dummyAdversary 2 _ _) {0} Z κ' []).eval)
      (fun Z κ' => (exec fcom.toProtocol S {0} Z κ' []).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' []) q) ε₀) :
    scheme.acceptProb κ false + scheme.acceptProb κ true ≤
      1 + 2 * ε₁ κ (pV + 4) + 2 * ε₀ κ (3 * tS + 4) := by
  have htr := acceptProb_add_le_one_add_advantage scheme S S κ []
  have hrF : advantage scheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _) S {1}
      (corruptReceiverEnv scheme false) κ [] ≤ ε₁ κ (pV + 4) :=
    h1 κ (pV + 4) _ (isQueryBounded_corruptReceiverEnv hV false [])
  have hrT : advantage scheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _) S {1}
      (corruptReceiverEnv scheme true) κ [] ≤ ε₁ κ (pV + 4) :=
    h1 κ (pV + 4) _ (isQueryBounded_corruptReceiverEnv hV true [])
  have hcF : advantage scheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _) S {0}
      (corruptCommitterEnv S false) κ [] ≤ ε₀ κ (3 * tS + 4) :=
    h0 κ (3 * tS + 4) _ (isQueryBounded_corruptCommitterEnv hS false [])
  have hcT : advantage scheme.toProtocol fcom.toProtocol (dummyAdversary 2 _ _) S {0}
      (corruptCommitterEnv S true) κ [] ≤ ε₀ κ (3 * tS + 4) :=
    h0 κ (3 * tS + 4) _ (isQueryBounded_corruptCommitterEnv hS true [])
  calc
    scheme.acceptProb κ false + scheme.acceptProb κ true ≤
        1 + ε₁ κ (pV + 4) + ε₁ κ (pV + 4) + ε₀ κ (3 * tS + 4) + ε₀ κ (3 * tS + 4) := by
      refine htr.trans ?_
      exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl hrF) hrT) hcF) hcT
    _ = 1 + 2 * ε₁ κ (pV + 4) + 2 * ε₀ κ (3 * tS + 4) := by ring

/-- **Concrete Impossibility against `Game.IndistinguishableWithin`:** no plain-model simulator `S`
with per-activation budget `tS` on `C = {1}` can satisfy query-bounded concrete UC security against
`dummyAdversary` for all corruption sets `C` whenever
`1 + 2 * ε κ (pV + 4) + 2 * ε κ (3 * tS + 4) < acceptSum`. -/
theorem not_plainCommitment_indistinguishableWithin {CommitMsg OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg} {κ pV tS : ℕ}
    (hV : ∀ c o, (scheme.verify κ c o).IsQueryBounded pV)
    (S : PlainCommitmentSim CommitMsg OpenMsg) (hS : (S κ {1}).IsBounded tS)
    {ε : ℕ → ℕ → ℝ≥0}
    (hgap : 1 + 2 * ε κ (pV + 4) + 2 * ε κ (3 * tS + 4) <
      scheme.acceptProb κ false + scheme.acceptProb κ true) :
    ¬ ∀ C : Finset (Fin 2), Game.IndistinguishableWithin
      (fun (Z : Environment 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
        (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg))) κ' =>
        (exec scheme.toProtocol (dummyAdversary 2 _ _) C Z κ' []).eval)
      (fun Z κ' => (exec fcom.toProtocol S C Z κ' []).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' []) q) ε := by
  intro h
  exact not_le_of_gt hgap
    (acceptProb_add_le_of_indistinguishableWithin hV hS (h {1}) (h {0}))

/-- **Concrete Impossibility for Perfectly Complete Plain Commitments:** for perfectly complete
schemes, every simulator `S` with `(S κ {1}).IsBounded tS` fails query-bounded
`Game.IndistinguishableWithin` whenever `ε κ (pV + 4) + ε κ (3 * tS + 4) < 1 / 2`. -/
theorem not_plainCommitment_perfectlyComplete_indistinguishableWithin {CommitMsg OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg} {κ pV tS : ℕ}
    (hcomplete : scheme.PerfectlyComplete)
    (hV : ∀ c o, (scheme.verify κ c o).IsQueryBounded pV)
    (S : PlainCommitmentSim CommitMsg OpenMsg) (hS : (S κ {1}).IsBounded tS)
    {ε : ℕ → ℕ → ℝ≥0} (hgap : ε κ (pV + 4) + ε κ (3 * tS + 4) < 1 / 2) :
    ¬ ∀ C : Finset (Fin 2), Game.IndistinguishableWithin
      (fun (Z : Environment 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
        (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg))) κ' =>
        (exec scheme.toProtocol (dummyAdversary 2 _ _) C Z κ' []).eval)
      (fun Z κ' => (exec fcom.toProtocol S C Z κ' []).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' []) q) ε := by
  refine not_plainCommitment_indistinguishableWithin hV S hS ?_
  rw [hcomplete κ false, hcomplete κ true]
  rw [← NNReal.coe_lt_coe] at hgap ⊢
  push_cast at hgap ⊢
  linarith

/-- **Constant `< 1 / 4` (and `0`-Error) Concrete Impossibility:** no perfectly complete plain-model
commitment scheme can achieve constant concrete UC error `c < 1 / 4` against any bounded
simulator. -/
theorem not_plainCommitment_indistinguishableWithin_const_quarter {CommitMsg OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg} {κ pV tS : ℕ}
    (hcomplete : scheme.PerfectlyComplete)
    (hV : ∀ c o, (scheme.verify κ c o).IsQueryBounded pV)
    (S : PlainCommitmentSim CommitMsg OpenMsg) (hS : (S κ {1}).IsBounded tS)
    {c : ℝ≥0} (hc : c < 1 / 4) :
    ¬ ∀ C : Finset (Fin 2), Game.IndistinguishableWithin
      (fun (Z : Environment 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
        (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg))) κ' =>
        (exec scheme.toProtocol (dummyAdversary 2 _ _) C Z κ' []).eval)
      (fun Z κ' => (exec fcom.toProtocol S C Z κ' []).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' []) q) (fun _ _ => c) := by
  refine not_plainCommitment_perfectlyComplete_indistinguishableWithin hcomplete hV S hS ?_
  rw [← NNReal.coe_lt_coe] at hc ⊢
  push_cast at hc ⊢
  linarith

end Cslib.Crypto.Protocols.UC
