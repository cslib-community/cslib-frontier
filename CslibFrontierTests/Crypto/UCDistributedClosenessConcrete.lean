/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.DistributedConcrete
public import CslibFrontier.Crypto.Protocols.UC.WordInterfaceConcrete

/-!
# Tests of statistical replacement in machines and distributed protocols

1. **A fresh draw per query** (`closeTo_eval_run_drawEach`). A stateless machine answers every
   query with a fresh draw. Replacing its sampler by an `ε`-close one moves a program with at most
   `N` queries by at most `N * ε`, by `Machine.closeTo_eval_run_of_isQueryBounded`. This is the
   case that the state budget of `UC.MachineCloseness` does not cover: the machine has no state
   that could count the draws. At `2 ^ 20` queries and `ε = 2 ^ (-128)` the bound is
   `2 ^ (-108)`.
2. **A two-party distributed protocol** (`emulatesDummyWithin_holdProto`). Each party draws a
   value at initialization and returns it on input. Replacing the sampler by an `ε κ`-close one
   gives emulation with error `2 * ε κ`, whatever the number of calls, by
   `DistributedProtocol.emulatesDummyWithin_toProtocol`: the two initial draws cost `ε κ` each and
   the activations are identical.
3. **Tightness.** One query to machines that answer `false` and `true` is distinguished with
   advantage `1`, so the bound `N * ε` is attained at `N = 1` and `ε = 1`.
4. **Lowering** preserves the query budget of a single typed query.
5. **Query-only word transfer** between oracles with different state types and starting states.
-/

public section

namespace CslibFrontierTests.Crypto.UCDistributedClosenessConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

/-! ### A fresh draw per query -/

/-- A stateless machine that answers every query with a fresh draw from `p`. -/
def drawEach {X : Type} (p : ProbComp X) : Machine OracleSpec.empty (fun _ : Unit => X) where
  State := Unit
  init := pure ()
  handle _ := fun s => do
    let x ← ProbOracleComp.sample p
    pure (x, s)

/-- Replacing the sampler of `drawEach` by an `ε`-close one moves the run of a program with at
most `N` queries by at most `N * ε`. -/
theorem closeTo_eval_run_drawEach {X α : Type} {p₁ p₂ : ProbComp X} {ε : ℝ≥0∞}
    (hp : CloseTo p₁.eval p₂.eval ε) {prog : ProbOracleComp (fun _ : Unit => X) α} {N : ℕ}
    (hN : prog.IsQueryBounded N) :
    CloseTo ((drawEach p₁).run prog).eval ((drawEach p₂).run prog).eval (N * ε) := by
  have h := Machine.closeTo_eval_run_of_isQueryBounded (drawEach p₁) (drawEach p₂)
    id (δ := 0) (ε := ε) (by simp [drawEach]) (fun q s => ?_) hN
  · simpa only [zero_add] using h
  · simp only [drawEach, StateT.run, Machine.closeEval_bind, Machine.closeEval_sample,
      Machine.closeEval_pure]
    erw [_root_.PMF.map_bind]
    simp only [_root_.PMF.pure_map]
    exact hp.bind_left _

/-- `2 ^ 20` draws from a sampler that is `2 ^ (-128)`-close are `2 ^ (-108)`-close. -/
example : (2 : ℝ≥0) ^ 20 * ((2 : ℝ≥0) ^ 128)⁻¹ = ((2 : ℝ≥0) ^ 108)⁻¹ := by
  rw [show (128 : ℕ) = 20 + 108 from rfl, pow_add, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-! ### Tightness -/

/-- One query to `drawEach (pure false)` and to `drawEach (pure true)` is distinguished with
advantage `1`: the bound `N * ε` of `closeTo_eval_run_drawEach` is attained at `N = 1`, `ε = 1`. -/
example :
    Game.advantage ((drawEach (pure false)).run (ProbOracleComp.query ())).eval
      ((drawEach (pure true)).run (ProbOracleComp.query ())).eval = 1 := by
  have key : ∀ b : Bool,
      ((drawEach (pure b)).run (ProbOracleComp.query ())).eval = _root_.PMF.pure b := fun b => by
    have h : _root_.PMF.map Prod.fst (Machine.closeEval (StateT.run (fun s : Unit =>
        (pure (b, s) : ProbOracleComp OracleSpec.empty (Bool × Unit))) ())) =
        _root_.PMF.pure b := by
      erw [Machine.closeEval_pure, _root_.PMF.pure_map]
    rw [Machine.eval_run_eq_bind_closeEval]
    simpa [drawEach] using h
  rw [key, key]
  simp [Game.advantage, Game.succProbability]

/-! ### A two-party distributed protocol -/

/-- Two parties, each holding a value drawn by `p κ` at initialization; an input to a party
returns its value. The network is trivial. -/
abbrev holdProto {X : Type} (p : ℕ → ProbComp X) : DistributedProtocol 2 Unit X Unit Unit where
  PartyState := X
  NetState := Unit
  initParty κ _ := p κ
  initNet _ := pure ()
  onInput _ _ _ := fun s => pure (some s.1, s)
  onNet _ _ := fun s => pure ((), s)

/-- Replacing the initial sampler of both parties by an `ε κ`-close one gives emulation with
error `2 * ε κ`, independent of the number of calls of the environment. -/
theorem emulatesDummyWithin_holdProto {X : Type} {p₁ p₂ : ℕ → ProbComp X} {ε : ℕ → ℝ≥0}
    (hp : ∀ κ, CloseTo (p₁ κ).eval (p₂ κ).eval (ε κ)) :
    EmulatesDummyWithin (holdProto p₁).toProtocol (holdProto p₂).toProtocol 1
      (fun _ κ => 2 * ε κ) := by
  have h := DistributedProtocol.emulatesDummyWithin_toProtocol (holdProto p₁) (holdProto p₂)
    id id (εP := ε) (εN := 0) (ε := 0)
    (fun κ _ => by rw [_root_.PMF.map_id]; exact hp κ) (fun κ => by simp [holdProto])
    (fun κ i x ps ns => by simp [holdProto, StateT.run])
    (fun κ q ns => by simp [holdProto, StateT.run])
  simpa only [Pi.zero_apply, add_zero, mul_zero, Nat.cast_ofNat] using h

/-! ### Lowering and the query-only word transfer -/

/-- One typed query lowers to a word program with one query. -/
example {ι : Type} {E : ι → Type} (I : WordInterface E) (limit : ℕ) (q : ι) :
    ((ProbOracleComp.query q : ProbOracleComp E (E q)).lowerWith I limit).IsQueryBounded 1 :=
  ProbOracleComp.IsQueryBounded.lowerWith I limit (ProbOracleComp.IsQueryBounded.query q)

/-- The query-only transfer applies to oracles with different state types and starting states,
here `Unit` and `ℕ`. -/
example {ι : Type} {E : ι → Type} (I : WordInterface E) (o₁ : (q : ι) → StateT Unit PMF (E q))
    (o₂ : (q : ι) → StateT ℕ PMF (E q)) {ε : ℕ → ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun (D : ℕ → WordOracleComp I.Channel Bool) κ =>
        (ProbOracleComp.runWith (I.encodeOracle o₁) (D κ) ()).map Prod.fst)
      (fun D κ => (ProbOracleComp.runWith (I.encodeOracle o₂) (D κ) 0).map Prod.fst)
      (fun κ N D => (D κ).IsQueryBounded N) ε) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → ProbOracleComp E Bool) κ =>
        (ProbOracleComp.runWith o₁ (D κ) ()).map Prod.fst)
      (fun D κ => (ProbOracleComp.runWith o₂ (D κ) 0).map Prod.fst)
      (fun κ N D => (D κ).IsQueryBounded N) ε :=
  ProbOracleComp.indistinguishableWithin_of_encodeOracle I (fun _ => o₁) (fun _ => o₂)
    (fun _ => ()) (fun _ => 0) h

end CslibFrontierTests.Crypto.UCDistributedClosenessConcrete
