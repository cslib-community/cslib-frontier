/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ZeroKnowledge.Amplification
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete security and amplification for zero-knowledge proof systems

This module lifts soundness and view-indistinguishability bounds for zero-knowledge proof systems
(`ZKProof`, `OracleComp.replicate` sequential repetition, and the GMW / sequentially amplified GMW
constructions) into `Game.SuccWithin` and `Game.IndistinguishableWithin`:

* **Concrete soundness in `Game.SuccWithin`**:
  `zkAcceptGame` turns a verifier interaction `(P.run (verifier n a) P.init).map Prod.fst` into a
  `Game`. `succWithin_zkAcceptGame` packages any finite soundness bound `soundness n ≠ ⊤` into
  `Game.SuccWithin` against all stateful provers on false instances. `succWithin_replicate_all`
  packages `GMW.acceptProb_replicate_all_le` to give exact exponential amplification `c ^ (k n)`
  under `k n`-fold sequential repetition of any interactive verifier, and
  `succWithin_zkProofOfReduction` / `succWithin_levinZKProof` specialize this to the sequentially
  amplified GMW proof systems at `(1 / 3) ^ (k n)`.
* **Conditional concrete GMW view-advantage helpers**:
  `indistinguishableWithin_gmwView_of_reduction_le` and
  `indistinguishableWithin_gmwSeqView_of_reduction_le` convert an explicit PRG advantage bound
  `ε_prg n r` for `gmwViewReduction` / `gmwSeqViewReduction` into `Game.IndistinguishableWithin`
  between the real interaction view `zkRealView` and the witness-free simulator (`gmwSimulator` /
  `gmwSeqSimulator`) with explicit hybrid error
  `(7 / 8) ^ (n + 1) + dyadicSize (n + 1) * dyadicSize (totalLen (f a)) * ε_prg n r`
  and `(k n) * (7 / 8) ^ (n + 1) + dyadicSize (k n * ((n + 1) * totalLen (f a))) * ε_prg n r`.
  Because they assume a bound on the constructed PRG reduction, they are intermediate
  algebraic helpers rather than standalone security theorems; meaningful computational bounds on
  `ε_prg` require `Within` to charge adversary descriptions or runtime budgets rather than
  transitions alone.
* **Non-vacuity boundary refutation**: `not_succWithin_replicate_zero` shows that at `k n₀ = 0`,
  sequential repetition accepts unconditionally (`succProbability = 1`) even against `Prover.const`,
  refuting `Game.SuccWithin` for every `ε n₀ r₀ < 1`.

## Main definitions

* `Cslib.Crypto.zkAcceptGame`: the `Game` recording whether an interactive `WordOracleComp`
  verifier accepts a `Prover` strategy.

## Main results

* `Cslib.Crypto.succWithin_zkAcceptGame`
* `Cslib.Crypto.succWithin_replicate_all`, `Cslib.Crypto.succWithin_zkProofOfReduction`,
  `Cslib.Crypto.succWithin_levinZKProof`
* `Cslib.Crypto.indistinguishableWithin_gmwView_of_reduction_le`,
  `Cslib.Crypto.indistinguishableWithin_gmwSeqView_of_reduction_le`
* `Cslib.Crypto.not_succWithin_replicate_zero`
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Complexity Logic.PL Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete soundness and sequential amplification in `Game.SuccWithin` -/

section ConcreteSoundness

/-- Acceptance of a `WordOracleComp Operation Bool` verifier against an interactive prover
`P : Prover Operation`, packaged as a `Game`. -/
noncomputable def zkAcceptGame {Operation : Type} (verifier : WordOracleComp Operation Bool)
    (P : Prover Operation) : Game :=
  (P.run verifier P.init).map Prod.fst

private theorem succProbability_zkAcceptGame_eq {Operation : Type}
    (verifier : WordOracleComp Operation Bool) (P : Prover Operation) :
    Game.succProbability (zkAcceptGame verifier P) = (acceptProb verifier P).toNNReal :=
  rfl

/-- Concrete soundness in `Game.SuccWithin` for any `ZKProof enc A soundness` whose soundness
bounds are finite (`∀ n, soundness n ≠ ⊤`), on any false-instance family `∀ n, a n ∉ A` against
arbitrary resource predicate `Within`. -/
theorem succWithin_zkAcceptGame {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {soundness : ℕ → ENNReal} {Resource : Type*}
    (zk : ZKProof enc A soundness) (hfin : ∀ n, soundness n ≠ ⊤)
    {a : ℕ → α} (ha : ∀ n, a n ∉ A)
    {Within : ℕ → Resource → Prover Unit → Prop} :
    Game.SuccWithin (fun P n => zkAcceptGame (zk.verifier n (a n)) P) Within
      (fun n _ => (soundness n).toNNReal) := by
  intro n _ P _
  rw [succProbability_zkAcceptGame_eq]
  exact ENNReal.toNNReal_mono (hfin n) (zk.sound n (a n) (ha n) P)

/-- Concrete sequential soundness amplification in `Game.SuccWithin`: if every stateful prover
makes `verifier n` accept with probability at most `(c n : ℝ≥0)`, then `k n`-fold sequential
repetition accepts with `Game.SuccWithin` probability at most `(c n) ^ (k n)` over arbitrary
`(Resource, Within)`. -/
theorem succWithin_replicate_all {Operation : Type} {Resource : Type*}
    (verifier : ℕ → WordOracleComp Operation Bool) (k : ℕ → ℕ) (c : ℕ → ℝ≥0)
    (hV : ∀ n (P : Prover Operation), acceptProb (verifier n) P ≤ c n)
    {Within : ℕ → Resource → Prover Operation → Prop} :
    Game.SuccWithin
      (fun P n =>
        zkAcceptGame ((fun bs => bs.all id) <$> OracleComp.replicate (k n) (verifier n)) P)
      Within (fun n _ => (c n) ^ (k n)) := by
  intro n _ P _
  have hle := GMW.acceptProb_replicate_all_le (hV n) (k n) P
  have hfin : ((c n : ℝ≥0∞) ^ (k n)) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  rw [succProbability_zkAcceptGame_eq]
  have hmono := ENNReal.toNNReal_mono hfin hle
  simpa only [ENNReal.toNNReal_pow, ENNReal.toNNReal_coe] using hmono

/-- Concrete sequential soundness `(1 / 3) ^ (k n)` in `Game.SuccWithin` for the Karp-reduced
GMW proof system `PseudorandomGenerator.zkProofOfReduction`. -/
theorem succWithin_zkProofOfReduction {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ} {Resource : Type*}
    (hG : PseudorandomGenerator generator length) (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    {f : α → CNF ℕ} (hf : ComputableInPolyTime f enc encCNF)
    (hred : ∀ a, a ∈ A ↔ f a ∈ ThreeSAT) (hk : ComputableInPolyTime k encUnary encUnary)
    {a : ℕ → α} (ha : ∀ n, a n ∉ A)
    {Within : ℕ → Resource → Prover Unit → Prop} :
    Game.SuccWithin
      (fun P n => zkAcceptGame
        ((hG.zkProofOfReduction hstretch hf hred hk).verifier n (a n)) P)
      Within (fun n _ => (1 / 3 : ℝ≥0) ^ (k n)) := by
  refine (succWithin_zkAcceptGame (hG.zkProofOfReduction hstretch hf hred hk)
    (fun n => ENNReal.pow_ne_top (by norm_num)) ha).mono fun n _ => ?_
  rw [ENNReal.toNNReal_pow, ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_ofNat]

/-- Concrete sequential soundness `(1 / 3) ^ (k n)` in `Game.SuccWithin` for the NP-relation
GMW proof system `PseudorandomGenerator.levinZKProof`. -/
theorem succWithin_levinZKProof {α : Type} {enc : α ↪ List Bool} {R : NPRelation enc}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ} {Resource : Type*}
    (hG : PseudorandomGenerator generator length) (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    (r : LevinReduction R ThreeSAT.npRelation) (hk : ComputableInPolyTime k encUnary encUnary)
    {a : ℕ → α} (ha : ∀ n, a n ∉ R.language)
    {Within : ℕ → Resource → Prover Unit → Prop} :
    Game.SuccWithin
      (fun P n => zkAcceptGame ((hG.levinZKProof hstretch r hk).verifier n (a n)) P)
      Within (fun n _ => (1 / 3 : ℝ≥0) ^ (k n)) := by
  refine (succWithin_zkAcceptGame (hG.levinZKProof hstretch r hk)
    (fun n => ENNReal.pow_ne_top (by norm_num)) ha).mono fun n _ => ?_
  rw [ENNReal.toNNReal_pow, ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_ofNat]

end ConcreteSoundness

/-! ### Conditional concrete GMW view-advantage helpers -/

section ConcreteView

/-- Conditional concrete single-session GMW view-advantage helper (not a standalone headline; see
`policy/statements.md`, "Faithful headlines"): if the single-challenge PRG test
`GMW.gmwViewReduction` against every distinguisher satisfying `Within n r` has PRG advantage at
most `ε_prg n r` at seed parameter `n + 7`, then the real interaction view and `GMW.gmwSimulator`
satisfy `Game.IndistinguishableWithin` with error
`(7 / 8) ^ (n + 1) + dyadicSize (n + 1) * dyadicSize (totalLen (f (a n))) * ε_prg n r`.
Meaningful computational bounds require `Within` to charge adversary descriptions or runtime
budgets rather than transitions alone. -/
theorem indistinguishableWithin_gmwView_of_reduction_le
    {α : Type} {Resource : Type*}
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (f : α → CNF ℕ)
    (Vstar : ℕ → α → List Bool → WordOracleComp Unit (List Bool))
    (a : ℕ → α) (w z z' : ℕ → List Bool)
    (hw : ∀ n, ThreeSAT.verifier (f (a n), w n) = true)
    {Within : ℕ → Resource → ZKDistinguisher α → Prop} {ε_prg : ℕ → Resource → ℝ≥0}
    (hprg : ∀ n r (adversary : ZKDistinguisher α), Within n r adversary →
      Game.advantage
        (ProbComp.eval ((generator <$> BitString.sampleList (n + 7)) >>=
          GMW.gmwViewReduction generator length f Vstar
            (fun m x _ view => adversary m x (z' n) view) n (a n) (w n) (z n)))
        (ProbComp.eval (BitString.sampleList (length (n + 7)) >>=
          GMW.gmwViewReduction generator length f Vstar
            (fun m x _ view => adversary m x (z' n) view) n (a n) (w n) (z n))) ≤
        ε_prg n r) :
    Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame
        (zkRealView (GMW.gmwProver generator (n + 7) (length (n + 7)) (f (a n)) (w n))
          (Vstar n (a n) (z n)))
        (adversary n (a n) (z' n)))
      (fun adversary n => distinguishingGame
        (ProbComp.eval (GMW.gmwSimulator generator length f Vstar n (a n) (z n)))
        (adversary n (a n) (z' n)))
      Within
      (fun n r =>
        (7 / 8 : ℝ≥0) ^ (n + 1) +
          (dyadicSize (n + 1) : ℝ≥0) * (dyadicSize (GMW.totalLen (f (a n))) : ℝ≥0) *
            ε_prg n r) := by
  intro n r adversary hwithin
  have hbound := GMW.gmwView_advantage_le generator length f Vstar
    (fun m x _ view => adversary m x (z' n) view) n (a n) (w n) (z n) (hw n)
  exact hbound.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hprg n r adversary hwithin) zero_le))

/-- Conditional concrete sequentially amplified GMW view-advantage helper (not a standalone
headline; see `policy/statements.md`, "Faithful headlines"): if `GMW.gmwSeqViewReduction` against
every distinguisher satisfying `Within n r` has PRG advantage at most `ε_prg n r` at seed parameter
`n + 7`, then the `k n`-session real interaction view and `GMW.gmwSeqSimulator` satisfy
`Game.IndistinguishableWithin` with error
`k n * (7 / 8) ^ (n + 1) + dyadicSize (k n * ((n + 1) * totalLen (f (a n)))) * ε_prg n r`.
Meaningful computational bounds require `Within` to charge adversary descriptions or runtime budgets
rather than transitions alone. -/
theorem indistinguishableWithin_gmwSeqView_of_reduction_le
    {α : Type} {enc : α ↪ List Bool} {Resource : Type*}
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (f : α → CNF ℕ) (k : ℕ → ℕ)
    {Vstar : ℕ → α → List Bool → WordOracleComp Unit (List Bool)}
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, a, z) => Vstar n a z))
    (a : ℕ → α) (w z z' : ℕ → List Bool)
    (hw : ∀ n, ThreeSAT.verifier (f (a n), w n) = true)
    {Within : ℕ → Resource → ZKDistinguisher α → Prop} {ε_prg : ℕ → Resource → ℝ≥0}
    (hprg : ∀ n r (adversary : ZKDistinguisher α), Within n r adversary →
      Game.advantage
        (ProbComp.eval ((generator <$> BitString.sampleList (n + 7)) >>=
          GMW.gmwSeqViewReduction enc generator length f k Vstar
            (fun m x _ view => adversary m x (z' n) view) n (a n) (w n) (z n)))
        (ProbComp.eval (BitString.sampleList (length (n + 7)) >>=
          GMW.gmwSeqViewReduction enc generator length f k Vstar
            (fun m x _ view => adversary m x (z' n) view) n (a n) (w n) (z n))) ≤
        ε_prg n r) :
    Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame
        (zkRealView (GMW.gmwSeqProver generator (n + 7) (length (n + 7)) (f (a n)) (w n) (k n))
          (Vstar n (a n) (z n)))
        (adversary n (a n) (z' n)))
      (fun adversary n => distinguishingGame
        (ProbComp.eval (GMW.gmwSeqSimulator enc generator length f k Vstar n (a n) (z n)))
        (adversary n (a n) (z' n)))
      Within
      (fun n r =>
        (k n : ℝ≥0) * (7 / 8 : ℝ≥0) ^ (n + 1) +
          (dyadicSize (k n * ((n + 1) * GMW.totalLen (f (a n)))) : ℝ≥0) * ε_prg n r) := by
  intro n r adversary hwithin
  have hbound := GMW.gmwSeqView_advantage_le generator length f k hV
    (fun m x _ view => adversary m x (z' n) view) n (a n) (w n) (z n) (hw n)
  exact hbound.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hprg n r adversary hwithin) zero_le))

end ConcreteView

/-! ### Non-vacuity boundary refutation -/

section BoundaryRefutations

/-- Non-vacuity boundary refutation for sequential repetition: at `k n₀ = 0`,
`OracleComp.replicate 0` accepts unconditionally (`succProbability = 1`) even against
`Prover.const []`, refuting `Game.SuccWithin` for every `ε n₀ r₀ < 1`. -/
theorem not_succWithin_replicate_zero {Operation : Type} {Resource : Type*}
    (verifier : ℕ → WordOracleComp Operation Bool) (k : ℕ → ℕ)
    {n₀ : ℕ} {r₀ : Resource}
    {Within : ℕ → Resource → Prover Operation → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hk0 : k n₀ = 0) (hw : Within n₀ r₀ (Prover.const [])) (hlt : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin
      (fun P n =>
        zkAcceptGame ((fun bs => bs.all id) <$> OracleComp.replicate (k n) (verifier n)) P)
      Within ε := by
  intro hsucc
  have h1 := hsucc n₀ r₀ (Prover.const []) hw
  have hprob :
      Game.succProbability
        (zkAcceptGame ((fun bs => bs.all id) <$> OracleComp.replicate (k n₀) (verifier n₀))
          (Prover.const [])) = 1 := by
    simp [zkAcceptGame, hk0, OracleComp.replicate, Game.succProbability]
  rw [hprob] at h1
  exact hlt.not_ge h1

end BoundaryRefutations

end Cslib.Crypto
