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
# Concrete Lower Bound for Plain-Model UC Bit Commitment

Adapts the quantitative trade-off of `CslibFrontier.Crypto.Protocols.UC.Impossibility.Commitment` at
a single security parameter `κ` with pointwise (non-polynomial) query budgets and
`Game.IndistinguishableWithin` errors (`#11047`, `#8377`, `#4088`):

- Given a per-call verification budget `pV` and a simulator budget `tS` on `C = {1}`, concrete
  `Game.IndistinguishableWithin` claims at `C = {1}` (error `ε₁`, simulator `S₁`) and at `C = {0}`
  (error `ε₀`, any simulator `S₀`) imply that `scheme.acceptProb κ false + scheme.acceptProb κ true`
  is at most `1 + 2 * ε₁ κ (pV + 4) + 2 * ε₀ κ (3 * tS + 4)`.

## Model and scope

This is an adaptation, and special case, of the Canetti–Fischlin impossibility theorem
([CanettiFischlin2001], Theorem 6); it is not the full source theorem. As in
`UC.Impossibility.Commitment`:
- `PlainCommitmentScheme` sends exactly one commitment message and one opening message;
- the model is statistical and call-bounded: `OracleComp.IsQueryBounded` charges `1` for every
  external query and every private random sample, and allows arbitrary pure computation in
  between, so the budgets are call counts, not efficient machine realizations;
- the simulator is fixed before the environment (it receives only the static corruption set), so
  the source's environment-dependent simulators are not covered.
Computational UC commitment and general bilateral protocols remain open here (`#8377`, `#11047`).

## Main results

* `Cslib.Crypto.Protocols.UC.acceptProb_add_le_of_indistinguishableWithin`: concrete error
  trade-off step from `Game.IndistinguishableWithin` at `C = {1}` and `C = {0}`, using the
  pointwise environment budgets `isQueryBounded_corruptReceiverEnv` and
  `isQueryBounded_corruptCommitterEnv` of `UC.Impossibility.Commitment`.

## References

* [R. Canetti and M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001],
  Theorem 6.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

/-! ### Concrete lower bound from `Game.IndistinguishableWithin` -/

/-- **Special case / concrete step toward [CanettiFischlin2001], Theorem 6** (single-commit,
single-open plain model, statistical call-bounded queries + private samples, and static simulator
fixed before the environment; not the full Theorem 6): if `scheme` and the corrupted-receiver
simulator `S₁` (with call budget `tS` at `C = {1}`) satisfy query-bounded
`Game.IndistinguishableWithin` at `C = {1}` with error `ε₁`, and `scheme` and an arbitrary
corrupted-committer simulator `S₀` satisfy it at `C = {0}` with error `ε₀`, both on auxiliary input
`z`, then
`scheme.acceptProb κ false + scheme.acceptProb κ true ≤
  1 + 2 * ε₁ κ (pV + 4) + 2 * ε₀ κ (3 * tS + 4)`. -/
theorem acceptProb_add_le_of_indistinguishableWithin {CommitMsg OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg}
    {S₁ S₀ : PlainCommitmentSim CommitMsg OpenMsg} {κ pV tS : ℕ} (z : List Bool)
    (hV : ∀ c o, (scheme.verify κ c o).IsQueryBounded pV)
    (hS : (S₁ κ {1}).IsBounded tS) {ε₁ ε₀ : ℕ → ℕ → ℝ≥0}
    (h1 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
        (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg))) κ' =>
        (exec scheme.toProtocol (dummyAdversary 2 _ _) {1} Z κ' z).eval)
      (fun Z κ' => (exec fcom.toProtocol S₁ {1} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε₁)
    (h0 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
        (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg))) κ' =>
        (exec scheme.toProtocol (dummyAdversary 2 _ _) {0} Z κ' z).eval)
      (fun Z κ' => (exec fcom.toProtocol S₀ {0} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε₀) :
    scheme.acceptProb κ false + scheme.acceptProb κ true ≤
      1 + 2 * ε₁ κ (pV + 4) + 2 * ε₀ κ (3 * tS + 4) := by
  have htr := acceptProb_add_le_one_add_advantage scheme S₁ S₀ κ z
  have hrF := h1 κ (pV + 4) _ (isQueryBounded_corruptReceiverEnv hV false z)
  have hrT := h1 κ (pV + 4) _ (isQueryBounded_corruptReceiverEnv hV true z)
  have hcF := h0 κ (3 * tS + 4) _ (isQueryBounded_corruptCommitterEnv hS false z)
  have hcT := h0 κ (3 * tS + 4) _ (isQueryBounded_corruptCommitterEnv hS true z)
  calc
    scheme.acceptProb κ false + scheme.acceptProb κ true ≤
        1 + ε₁ κ (pV + 4) + ε₁ κ (pV + 4) + ε₀ κ (3 * tS + 4) + ε₀ κ (3 * tS + 4) :=
      htr.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hrF) hrT) hcF) hcT)
    _ = 1 + 2 * ε₁ κ (pV + 4) + 2 * ε₀ κ (3 * tS + 4) := by ring

end Cslib.Crypto.Protocols.UC
