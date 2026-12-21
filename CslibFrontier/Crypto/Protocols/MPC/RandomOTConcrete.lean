/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.RandomOT
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete Sampling Budgets, Equivalence, and Unpredictability for Random-OT

This module equips the shared `k`-parallel 1-out-of-2 ideal Random Oblivious Transfer module
(`CslibFrontier/Crypto/Protocols/MPC/RandomOT.lean`) with a client sampling budget, a
reparameterization equivalence (`Game.IndistinguishableWithin` with error `0`), and exact
`Game.SuccWithin` unpredictability bounds:

1. **Client sampling budget:** `isQueryBounded_run_randomOTWorld` composes the exact two-query
   cost of one `randomOTWorld` activation (`isQueryBounded_randomOTWorld_iff`, proved beside the
   world in `MPC.RandomOT`) into the `ProbOracleComp.run` budget `c + 2 * q`.
2. **Distribution equivalence and view independence:**
   `randomOTDist_map_split_eq` identifies the joint law of receiver views and unselected sender pads
   with `PMF.uniformOfFintype`, `randomOTReparam` / `eval_randomOTReparam` packages the
   independent-pad sampler built from `randomOTSplitEquiv`, and
   `randomOTWorld_indistinguishableWithin_reparam` lifts `eval_randomOTWorld` and
   `eval_randomOTReparam` to `0`-error `Game.IndistinguishableWithin`.
3. **Unpredictability (`Game.SuccWithin`):** every guessing game below has an exact success
   probability, so each bound is attained by every predictor:
   - Receiver choice bits against a corrupted sender observing `ans 0`: `(2 ^ k n : ℝ≥0)⁻¹` for the
     full vector (`randomOTChoiceGuess_succWithin`) and `(2 : ℝ≥0)⁻¹` per transfer
     (`randomOTChoiceCoordGuess_succWithin`).
   - Unselected sender pads against a corrupted receiver observing `ans 1`:
     `(Fintype.card (R n) ^ k n : ℝ≥0)⁻¹` for the full vector (`randomOTPadGuess_succWithin`) and
     `(Fintype.card (R n) : ℝ≥0)⁻¹` per transfer (`randomOTPadCoordGuess_succWithin`).

All declarations are original library infrastructure for `MPC.RandomOT` (`#11047`, `#4088`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.randomOTReparam`,
  `Cslib.Crypto.Protocols.MPC.randomOTAnswerGame`: independent-pad sampler and joint Random-OT
  distinguishing game.
* `Cslib.Crypto.Protocols.MPC.randomOTChoiceGuessGame`,
  `Cslib.Crypto.Protocols.MPC.randomOTChoiceCoordGuessGame`,
  `Cslib.Crypto.Protocols.MPC.randomOTPadGuessGame`,
  `Cslib.Crypto.Protocols.MPC.randomOTPadCoordGuessGame`: full-vector and per-transfer
  unpredictability games for receiver choice bits and unselected sender pads.

## Main results

* `Cslib.Crypto.Protocols.MPC.isQueryBounded_run_randomOTWorld`: `c + 2 * q` uniform-sampling
  budget for a client running against `randomOTWorld`.
* `Cslib.Crypto.Protocols.MPC.randomOTDist_map_split_eq`,
  `Cslib.Crypto.Protocols.MPC.eval_randomOTReparam`,
  `Cslib.Crypto.Protocols.MPC.randomOTWorld_indistinguishableWithin_reparam`: exact distribution
  and `0`-error indistinguishability equivalences.
* `Cslib.Crypto.Protocols.MPC.succProbability_randomOTChoiceGuessGame`,
  `Cslib.Crypto.Protocols.MPC.succProbability_randomOTChoiceCoordGuessGame`,
  `Cslib.Crypto.Protocols.MPC.succProbability_randomOTPadGuessGame`,
  `Cslib.Crypto.Protocols.MPC.succProbability_randomOTPadCoordGuessGame`: exact guessing
  probabilities.
* `Cslib.Crypto.Protocols.MPC.randomOTChoiceGuess_succWithin`,
  `Cslib.Crypto.Protocols.MPC.randomOTChoiceCoordGuess_succWithin`,
  `Cslib.Crypto.Protocols.MPC.randomOTPadGuess_succWithin`,
  `Cslib.Crypto.Protocols.MPC.randomOTPadCoordGuess_succWithin`: the resulting `Game.SuccWithin`
  bounds over arbitrary resource classes.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Probability Cslib.ProbComp
open scoped ENNReal NNReal

/-! ### 1. Client sampling budget against `randomOTWorld` -/

/-- Running a `ProbOracleComp (randomOTSpec k R).toOracleSpec` program with at most `c` private
uniform draws and `q` ideal Random-OT queries against `randomOTWorld k R` yields a closed
`ProbComp` making at most `c + 2 * q` uniform sampling queries. -/
theorem isQueryBounded_run_randomOTWorld {k : ℕ} {R α : Type} [Fintype R] [Nonempty R]
    {program : ProbOracleComp (randomOTSpec k R).toOracleSpec α} {c q : ℕ}
    (hcoin : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) program c)
    (hq : program.IsQueryBounded q) :
    (ProbOracleComp.run program fun r => randomOTWorld k R r.1 r.2).IsQueryBounded (c + 2 * q) := by
  have h2q : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 2)) program (2 * q) := by
    rw [Nat.mul_comm]
    refine hq.mul_of_le fun r => ?_
    cases r <;> simp
  have hsum : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 2)) program (c + 2 * q) :=
    (hcoin.add h2q).of_le fun r => by cases r <;> simp
  refine hsum.interpret fun r => ?_
  cases r with
  | inl m => exact ProbComp.isQueryBounded_unifFin m
  | inr req => exact (isQueryBounded_randomOTWorld_iff k R req.1 req.2 2).mpr le_rfl

/-! ### 2. Concrete distribution equivalence and view independence -/

/-- The joint distribution of the receiver's output `ans 1 = (b, rb)` and the sender's unselected
pads `fun j => ans 0 j (!(ans 1).1 j)` under `randomOTDist k R` is the uniform product on
`((Fin k → Bool) × (Fin k → R)) × (Fin k → R)`. -/
theorem randomOTDist_map_split_eq (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    (randomOTDist k R).map (fun ans => (ans 1, fun j => ans 0 j (!(ans 1).1 j))) =
      PMF.uniformOfFintype (((Fin k → Bool) × (Fin k → R)) × (Fin k → R)) := by
  rw [randomOTDist, PMF.map_comp]
  exact Probability.PMF.uniformOfFintype_map_equiv (randomOTSplitEquiv k R)

/-- Reparameterized Random-OT sampler drawing the receiver's view `(b, rb)` uniformly and drawing
the sender's unselected pads `rnot` independently; `(randomOTSplitEquiv k R).symm` reassembles
the sender pairs. -/
@[expose] noncomputable def randomOTReparam (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    ProbComp ((i : Fin 2) → (randomOTSpec k R).Answer () i) := do
  let rb ← ProbComp.uniform ((Fin k → Bool) × (Fin k → R))
  let rnot ← ProbComp.uniform (Fin k → R)
  let p := (randomOTSplitEquiv k R).symm (rb, rnot)
  return randomOTAnswer p.fst p.snd

/-- `randomOTReparam k R` evaluates to `randomOTDist k R`. -/
theorem eval_randomOTReparam (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    ProbComp.eval (randomOTReparam k R) = randomOTDist k R := by
  rw [randomOTDist_eq_reparam]
  simp only [randomOTReparam, pmf_norm, bind_pure_comp, ProbComp.eval_uniform]
  rfl

/-- Distinguishing game feeding an `n`-indexed Random-OT output tuple sampled from `src n` to a
Boolean distinguisher `D n`. -/
@[expose] noncomputable def randomOTAnswerGame (k : ℕ → ℕ) (R : ℕ → Type)
    (src : ∀ n, PMF ((i : Fin 2) → (randomOTSpec (k n) (R n)).Answer () i))
    (D : ∀ n, ((i : Fin 2) → (randomOTSpec (k n) (R n)).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  (src n).bind fun ans => ProbComp.eval (D n ans)

/-- **Concrete `0`-error distribution equivalence (`Game.IndistinguishableWithin`)**: over
arbitrary `{Resource, Within}`, no distinguisher separates `randomOTWorld` from the
independent-pad sampler `randomOTReparam` (or, via `eval_randomOTReparam`, from `randomOTDist`).
-/
theorem randomOTWorld_indistinguishableWithin_reparam {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)]
    (op : ∀ n, (randomOTSpec (k n) (R n)).Op)
    (q : ∀ n, (s : Fin ((randomOTSpec (k n) (R n)).arity (op n))) →
      (randomOTSpec (k n) (R n)).Query (op n) s)
    (Within : ℕ → Resource →
      (∀ n, ((i : Fin 2) → (randomOTSpec (k n) (R n)).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (randomOTAnswerGame k R fun n => ProbComp.eval (randomOTWorld (k n) (R n) (op n) (q n)))
      (randomOTAnswerGame k R fun n => ProbComp.eval (randomOTReparam (k n) (R n)))
      Within (fun _ _ => 0) := by
  intro n _ D _
  dsimp only [randomOTAnswerGame]
  rw [eval_randomOTWorld, eval_randomOTReparam, Game.advantage_self]

/-! ### 3. Unpredictability games and concrete `Game.SuccWithin` bounds -/

/-- Receiver choice-bit vector unpredictability game against a corrupted sender observing `ans 0`:
adversary `A n` tries to guess the full `k n`-bit choice vector `(ans 1).1`. -/
@[expose] noncomputable def randomOTChoiceGuessGame (k : ℕ → ℕ) (R : ℕ → Type)
    (src : ∀ n, PMF ((i : Fin 2) → (randomOTSpec (k n) (R n)).Answer () i))
    (A : ∀ n, (Fin (k n) → Bool → R n) → ProbComp (Fin (k n) → Bool)) (n : ℕ) : Game :=
  (src n).bind fun ans => (ProbComp.eval (A n (ans 0))).map fun b' => decide (b' = (ans 1).1)

/-- Exact choice-bit vector guessing probability `(2 ^ k n : ℝ≥0)⁻¹` whenever `src n` equals
`randomOTDist (k n) (R n)` (including `ProbComp.eval (randomOTWorld (k n) (R n) …)`). -/
theorem succProbability_randomOTChoiceGuessGame {k : ℕ → ℕ} {R : ℕ → Type}
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)]
    {src : ∀ n, PMF ((i : Fin 2) → (randomOTSpec (k n) (R n)).Answer () i)} {n : ℕ}
    (hsrc : src n = randomOTDist (k n) (R n))
    (A : ∀ n, (Fin (k n) → Bool → R n) → ProbComp (Fin (k n) → Bool)) :
    Game.succProbability (randomOTChoiceGuessGame k R src A n) = (2 ^ k n : ℝ≥0)⁻¹ := by
  have heq : randomOTChoiceGuessGame k R src A n =
      (PMF.uniformOfFintype (Fin (k n) → Bool → R n)).bind fun r =>
        (PMF.uniformOfFintype (Fin (k n) → Bool)).bind fun b =>
          (ProbComp.eval (A n r)).map fun b' => decide (b' = b) := by
    rw [randomOTChoiceGuessGame, hsrc, randomOTDist, PMF.bind_map,
      ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp_rw [PMF.bind_map]
    rfl
  rw [heq, Game.succProbability_bind_uniformOfFintype_decide_eq]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

/-- **Concrete choice-bit vector unpredictability (`Game.SuccWithin`)**: whenever `src n` equals
`randomOTDist (k n) (R n)` (e.g. `randomOTDist` or `randomOTWorld`), every corrupted-sender
adversary guesses `(ans 1).1` with probability at most `(2 ^ k n : ℝ≥0)⁻¹` over arbitrary
`{Resource, Within}`. -/
theorem randomOTChoiceGuess_succWithin {Resource : Type*} (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)]
    (src : ∀ n, PMF ((i : Fin 2) → (randomOTSpec (k n) (R n)).Answer () i))
    (hsrc : ∀ n, src n = randomOTDist (k n) (R n))
    (Within : ℕ → Resource →
      (∀ n, (Fin (k n) → Bool → R n) → ProbComp (Fin (k n) → Bool)) → Prop) :
    Game.SuccWithin (randomOTChoiceGuessGame k R src) Within (fun n _ => (2 ^ k n : ℝ≥0)⁻¹) :=
  fun n _ A _ => le_of_eq (succProbability_randomOTChoiceGuessGame (hsrc n) A)

/-- Per-transfer receiver choice-bit unpredictability game at coordinate `j n : Fin (k n)` against
a corrupted sender observing `ans 0`. -/
@[expose] noncomputable def randomOTChoiceCoordGuessGame (k : ℕ → ℕ) (R : ℕ → Type)
    (src : ∀ n, PMF ((i : Fin 2) → (randomOTSpec (k n) (R n)).Answer () i))
    (j : ∀ n, Fin (k n)) (A : ∀ n, (Fin (k n) → Bool → R n) → ProbComp Bool) (n : ℕ) : Game :=
  (src n).bind fun ans => (ProbComp.eval (A n (ans 0))).map fun b' => decide (b' = (ans 1).1 (j n))

/-- Exact per-transfer choice-bit guessing probability `(2 : ℝ≥0)⁻¹` whenever `src n` equals
`randomOTDist (k n) (R n)`. -/
theorem succProbability_randomOTChoiceCoordGuessGame {k : ℕ → ℕ} {R : ℕ → Type}
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)]
    {src : ∀ n, PMF ((i : Fin 2) → (randomOTSpec (k n) (R n)).Answer () i)}
    (j : ∀ n, Fin (k n)) {n : ℕ} (hsrc : src n = randomOTDist (k n) (R n))
    (A : ∀ n, (Fin (k n) → Bool → R n) → ProbComp Bool) :
    Game.succProbability (randomOTChoiceCoordGuessGame k R src j A n) = (2 : ℝ≥0)⁻¹ := by
  have heq : randomOTChoiceCoordGuessGame k R src j A n =
      (PMF.uniformOfFintype (Fin (k n) → Bool → R n)).bind fun r =>
        (PMF.uniformOfFintype Bool).bind fun b =>
          (ProbComp.eval (A n r)).map fun b' => decide (b' = b) := by
    rw [randomOTChoiceCoordGuessGame, hsrc, randomOTDist, PMF.bind_map,
      ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp_rw [PMF.bind_map]
    congr 1 with r : 1
    rw [← Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin (k n) => Bool) (j n),
      PMF.bind_map]
    rfl
  rw [heq, Game.succProbability_bind_uniformOfFintype_decide_eq]
  simp only [Fintype.card_bool, Nat.cast_ofNat]

/-- **Concrete per-transfer choice-bit unpredictability (`Game.SuccWithin`)**: every corrupted
sender guesses any single receiver choice bit `(ans 1).1 (j n)` with probability at most
`(2 : ℝ≥0)⁻¹` over arbitrary `{Resource, Within}`. -/
theorem randomOTChoiceCoordGuess_succWithin {Resource : Type*} (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)]
    (src : ∀ n, PMF ((i : Fin 2) → (randomOTSpec (k n) (R n)).Answer () i))
    (hsrc : ∀ n, src n = randomOTDist (k n) (R n)) (j : ∀ n, Fin (k n))
    (Within : ℕ → Resource → (∀ n, (Fin (k n) → Bool → R n) → ProbComp Bool) → Prop) :
    Game.SuccWithin (randomOTChoiceCoordGuessGame k R src j) Within (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  fun n _ A _ => le_of_eq (succProbability_randomOTChoiceCoordGuessGame j (hsrc n) A)

/-- Sender unselected-pad vector unpredictability game against a corrupted receiver observing
`ans 1`: adversary `A n` tries to guess `fun j => ans 0 j (!(ans 1).1 j)`. -/
@[expose] noncomputable def randomOTPadGuessGame (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, DecidableEq (R n)]
    (src : ∀ n, PMF ((i : Fin 2) → (randomOTSpec (k n) (R n)).Answer () i))
    (A : ∀ n, (Fin (k n) → Bool) × (Fin (k n) → R n) → ProbComp (Fin (k n) → R n))
    (n : ℕ) : Game :=
  (src n).bind fun ans =>
    (ProbComp.eval (A n (ans 1))).map fun r' => decide (r' = fun j => ans 0 j (!(ans 1).1 j))

/-- Exact unselected-pad vector guessing probability `(Fintype.card (R n) ^ k n : ℝ≥0)⁻¹` whenever
`src n` equals `randomOTDist (k n) (R n)`. -/
theorem succProbability_randomOTPadGuessGame {k : ℕ → ℕ} {R : ℕ → Type}
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {src : ∀ n, PMF ((i : Fin 2) → (randomOTSpec (k n) (R n)).Answer () i)} {n : ℕ}
    (hsrc : src n = randomOTDist (k n) (R n))
    (A : ∀ n, (Fin (k n) → Bool) × (Fin (k n) → R n) → ProbComp (Fin (k n) → R n)) :
    Game.succProbability (randomOTPadGuessGame k R src A n) =
      (Fintype.card (R n) ^ k n : ℝ≥0)⁻¹ := by
  have heq : randomOTPadGuessGame k R src A n =
      (PMF.uniformOfFintype ((Fin (k n) → Bool) × (Fin (k n) → R n))).bind fun v =>
        (PMF.uniformOfFintype (Fin (k n) → R n)).bind fun rnot =>
          (ProbComp.eval (A n v)).map fun r' => decide (r' = rnot) := by
    calc randomOTPadGuessGame k R src A n
        = ((randomOTDist (k n) (R n)).map
              fun ans => (ans 1, fun j => ans 0 j (!(ans 1).1 j))).bind
            fun p => (ProbComp.eval (A n p.1)).map fun r' => decide (r' = p.2) := by
          rw [randomOTPadGuessGame, hsrc, PMF.bind_map]
          rfl
      _ = (PMF.uniformOfFintype (((Fin (k n) → Bool) × (Fin (k n) → R n)) ×
              (Fin (k n) → R n))).bind
            fun p => (ProbComp.eval (A n p.1)).map fun r' => decide (r' = p.2) := by
          rw [randomOTDist_map_split_eq]
      _ = _ := by
          rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
          simp_rw [PMF.bind_map]
          rfl
  rw [heq, Game.succProbability_bind_uniformOfFintype_decide_eq]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- **Concrete unselected-pad vector unpredictability (`Game.SuccWithin`)**: whenever `src n` equals
`randomOTDist (k n) (R n)`, every corrupted-receiver adversary guesses the unselected pads with
probability at most `(Fintype.card (R n) ^ k n : ℝ≥0)⁻¹` over arbitrary `{Resource, Within}`. -/
theorem randomOTPadGuess_succWithin {Resource : Type*} (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    (src : ∀ n, PMF ((i : Fin 2) → (randomOTSpec (k n) (R n)).Answer () i))
    (hsrc : ∀ n, src n = randomOTDist (k n) (R n))
    (Within : ℕ → Resource →
      (∀ n, (Fin (k n) → Bool) × (Fin (k n) → R n) → ProbComp (Fin (k n) → R n)) → Prop) :
    Game.SuccWithin (randomOTPadGuessGame k R src) Within
      (fun n _ => (Fintype.card (R n) ^ k n : ℝ≥0)⁻¹) :=
  fun n _ A _ => le_of_eq (succProbability_randomOTPadGuessGame (hsrc n) A)

/-- Per-transfer sender unselected-pad unpredictability game at coordinate `j n : Fin (k n)`
against a corrupted receiver observing `ans 1`. -/
@[expose] noncomputable def randomOTPadCoordGuessGame (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, DecidableEq (R n)]
    (src : ∀ n, PMF ((i : Fin 2) → (randomOTSpec (k n) (R n)).Answer () i))
    (j : ∀ n, Fin (k n))
    (A : ∀ n, (Fin (k n) → Bool) × (Fin (k n) → R n) → ProbComp (R n)) (n : ℕ) : Game :=
  (src n).bind fun ans =>
    (ProbComp.eval (A n (ans 1))).map fun x' => decide (x' = ans 0 (j n) (!(ans 1).1 (j n)))

/-- Exact per-transfer unselected-pad guessing probability `(Fintype.card (R n) : ℝ≥0)⁻¹` whenever
`src n` equals `randomOTDist (k n) (R n)`. -/
theorem succProbability_randomOTPadCoordGuessGame {k : ℕ → ℕ} {R : ℕ → Type}
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {src : ∀ n, PMF ((i : Fin 2) → (randomOTSpec (k n) (R n)).Answer () i)}
    (j : ∀ n, Fin (k n)) {n : ℕ} (hsrc : src n = randomOTDist (k n) (R n))
    (A : ∀ n, (Fin (k n) → Bool) × (Fin (k n) → R n) → ProbComp (R n)) :
    Game.succProbability (randomOTPadCoordGuessGame k R src j A n) =
      (Fintype.card (R n) : ℝ≥0)⁻¹ := by
  have heq : randomOTPadCoordGuessGame k R src j A n =
      (PMF.uniformOfFintype ((Fin (k n) → Bool) × (Fin (k n) → R n))).bind fun v =>
        (PMF.uniformOfFintype (R n)).bind fun x =>
          (ProbComp.eval (A n v)).map fun x' => decide (x' = x) := by
    calc randomOTPadCoordGuessGame k R src j A n
        = ((randomOTDist (k n) (R n)).map
              fun ans => (ans 1, fun i => ans 0 i (!(ans 1).1 i))).bind
            fun p => (ProbComp.eval (A n p.1)).map fun x' => decide (x' = p.2 (j n)) := by
          rw [randomOTPadCoordGuessGame, hsrc, PMF.bind_map]
          rfl
      _ = (PMF.uniformOfFintype ((Fin (k n) → Bool) × (Fin (k n) → R n))).bind fun v =>
            (PMF.uniformOfFintype (Fin (k n) → R n)).bind fun rnot =>
              (ProbComp.eval (A n v)).map fun x' => decide (x' = rnot (j n)) := by
          rw [randomOTDist_map_split_eq, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
          simp_rw [PMF.bind_map]
          rfl
      _ = _ := by
          congr 1 with v : 1
          rw [← Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin (k n) => R n) (j n),
            PMF.bind_map]
          rfl
  rw [heq, Game.succProbability_bind_uniformOfFintype_decide_eq]

/-- **Concrete per-transfer unselected-pad unpredictability (`Game.SuccWithin`)**: every corrupted
receiver guesses any single unselected pad `ans 0 (j n) (!(ans 1).1 (j n))` with probability at most
`(Fintype.card (R n) : ℝ≥0)⁻¹` over arbitrary `{Resource, Within}`. -/
theorem randomOTPadCoordGuess_succWithin {Resource : Type*} (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    (src : ∀ n, PMF ((i : Fin 2) → (randomOTSpec (k n) (R n)).Answer () i))
    (hsrc : ∀ n, src n = randomOTDist (k n) (R n)) (j : ∀ n, Fin (k n))
    (Within : ℕ → Resource →
      (∀ n, (Fin (k n) → Bool) × (Fin (k n) → R n) → ProbComp (R n)) → Prop) :
    Game.SuccWithin (randomOTPadCoordGuessGame k R src j) Within
      (fun n _ => (Fintype.card (R n) : ℝ≥0)⁻¹) :=
  fun n _ A _ => le_of_eq (succProbability_randomOTPadCoordGuessGame j (hsrc n) A)

end Cslib.Crypto.Protocols.MPC
