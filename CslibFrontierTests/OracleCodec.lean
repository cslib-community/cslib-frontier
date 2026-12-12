/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Probabilistic.Oracle.Codec
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.RunLogAgree
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Protocols.Signature.RandomOracle

/-!
# Oracle codec, spec sum, stateful run, and log-agreement tests

Covers `OracleCodec.bitString` malformed-request filtering, reducible transparency of `⊕ₒ`,
`ProbOracleComp.runState`/`runLog`/`runLogWith`, and positive/negative `RunLogAgree` boundaries.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OracleCodec

open Cslib

/-! ### Typed views of function oracles -/

private def wordAdversary :
    ProbOracleComp (fun _ : Unit × List Bool => List Bool) (List Bool × List Bool) := do
  let rejected ← ProbOracleComp.query ((), [true])
  let reply ← ProbOracleComp.query ((), [true, false])
  return (rejected, reply)

private noncomputable def echo (x : BitString 2) : StateT ℕ PMF (BitString 2) := fun calls =>
  PMF.pure (x, calls + 1)

-- The malformed 1-bit request is answered `[]` without invoking `echo`.
example (calls : ℕ) :
    ProbOracleComp.runWith echo ((OracleCodec.bitString 2).adapt wordAdversary) calls =
      PMF.pure (([], [true, false]), calls + 1) := by
  rw [OracleCodec.runWith_adapt]
  simp only [wordAdversary, runWith_norm, pmf_norm]
  simp only [OracleCodec.functionOracle, OracleCodec.bitString]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, OfNat.one_ne_ofNat, ↓reduceIte]
  change (PMF.pure ([], calls)).bind (fun x =>
    (PMF.map (Prod.map List.ofFn id) (echo (BitString.ofList 2 [true, false]) x.2)).bind
      fun x_1 => PMF.pure ((x.1, x_1.1), x_1.2)) = _
  simp [echo, BitString.ofList]

example : (OracleCodec.bitString 2).adapt wordAdversary = (do
    let reply ← ProbOracleComp.query (spec := fun _ : BitString 2 => BitString 2)
      (BitString.ofList 2 [true, false])
    return ([], List.ofFn reply)) := by
  simp [wordAdversary, OracleCodec.functionOracle, OracleCodec.bitString]

example : ((OracleCodec.bitString 2).adapt wordAdversary).IsQueryBounded 2 :=
  (OracleCodec.bitString 2).isQueryBounded_adapt <| by
    simpa [wordAdversary] using (ProbOracleComp.IsQueryBounded.query ((), [true])).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query ((), [true, false])).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0

private def sampledWordAdversary :
    ProbOracleComp (fun _ : Unit × List Bool => List Bool) (List Bool × List Bool) := do
  let _ ← ProbOracleComp.sample (ProbComp.unifFin 1)
  wordAdversary

-- Non-zero private sample costs (`coinCost = 2`) pass through `isCostBounded_adapt`, while the
-- rejected 1-bit query costs `0` in the adapted program (`2 + 0 + 1 = 3`, strictly below `4` and
-- tight against `2`).
example :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 2) (fun _ : BitString 2 => 1))
        ((OracleCodec.bitString 2).adapt sampledWordAdversary) 3 ∧
      ¬ OracleComp.IsCostBounded (Sum.elim (fun _ => 2) (fun _ : BitString 2 => 1))
        ((OracleCodec.bitString 2).adapt sampledWordAdversary) 2 := by
  let wordCost : Unit × List Bool → ℕ := fun p => if p.2.length = 2 then 1 else 0
  have hCoin : OracleComp.IsCostBounded (Sum.elim (fun _ => 2) wordCost) sampledWordAdversary 3 :=
    (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 2) wordCost)
        (Sum.inl 1)).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 2) wordCost)
          (Sum.inr ((), [true]))).bind fun _ =>
        (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 2) wordCost)
            (Sum.inr ((), [true, false]))).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0
  refine ⟨(OracleCodec.bitString 2).isCostBounded_adapt
      (fun q => by simp [wordCost, OracleCodec.bitString]) hCoin, fun h => ?_⟩
  have heq : (OracleCodec.bitString 2).adapt sampledWordAdversary = (do
      let _ ← ProbOracleComp.sample (ProbComp.unifFin 1)
      let r ← ProbOracleComp.query (spec := fun _ : BitString 2 => BitString 2)
        (BitString.ofList 2 [true, false])
      return ([], List.ofFn r)) := by
    simp [sampledWordAdversary, wordAdversary, OracleCodec.functionOracle, OracleCodec.bitString]
  rw [heq] at h
  obtain ⟨_, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
  obtain ⟨hle, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (hcont ⟨0, by decide⟩)
  simp at hle

/-! ### Sums of oracle interfaces -/

example : ((fun _ : Unit => Bool) ⊕ₒ (fun _ : ℕ => ℕ)) (.inl ()) = Bool := by with_reducible rfl
example : ((fun _ : Unit => Bool) ⊕ₒ (fun _ : ℕ => ℕ)) (.inr 3) = ℕ := by with_reducible rfl

example (spec : Bool → Type) : probOracleSpec spec = unifSpec ⊕ₒ spec := rfl
example : Crypto.Protocols.ROMSignature.ForgerSpec Unit Bool ℕ (Fin 2) =
    (fun _ : Unit => ℕ) ⊕ₒ (fun _ : Bool => Fin 2) := rfl

private def leftCalls : OracleComp (fun _ : Unit => Bool) Bool := do
  let a ← OracleComp.query ()
  let b ← OracleComp.query ()
  return a && !b

example :
    OracleComp.interpret
      (OracleComp.sumHandler (spec₁ := fun _ : Unit => Bool) (spec₂ := OracleSpec.empty)
        (fun _ => (some true : Option Bool)) (fun q => q.elim))
      (OracleComp.liftLeft leftCalls) = some false := by
  simp [leftCalls]

/-! ### Stateful and logged runs (`runState`, `runLog`, `runLogWith`, `RunLogAgree`) -/

private def twoQueries : ProbOracleComp (fun _ : ℕ => ℕ) ℕ := do
  let a ← ProbOracleComp.query 0
  let b ← ProbOracleComp.query 1
  return a + b

example :
    (twoQueries.runState fun _ count => pure (count, count + 1)).run 0 = pure (1, 2) ∧
    twoQueries.runLog (fun q => pure (10 * q)) = pure (10, [(0, 0), (1, 10)]) ∧
    twoQueries.runLogWith (fun log q => if log.isEmpty then some (pure (10 * q)) else none) =
      pure (0, [(0, 0)]) :=
  ⟨rfl, rfl, rfl⟩

example (log : List (ℕ × ℕ)) (q : ℕ) :
    (ProbOracleComp.logOracle (fun _ _ => (none : Option (ProbComp ℕ))) q).run log =
      pure (0, log) := by
  simp

example :
    ProbComp.eval
        ((ProbOracleComp.query (spec := fun _ : Bool => Bool) false).runLog fun q => pure q)
        (false, [(false, false)]) =
      ProbComp.eval
        ((ProbOracleComp.query (spec := fun _ : Bool => Bool) false).runLog fun _ => pure false)
        (false, [(false, false)]) :=
  ProbOracleComp.eval_runLog_apply_eq_of_agree
    (bad := fun q : Bool => q = true)
    (fun q hq => by cases q <;> simp_all)
    (ProbOracleComp.query false)
    (by simp)

-- Necessity of the good-log hypothesis: one `bad` query distinguishes two constant oracles.
example :
    ProbComp.eval ((ProbOracleComp.query (spec := fun _ : Unit => Bool) ()).runLog
        fun _ => pure true) (true, [((), true)]) ≠
      ProbComp.eval ((ProbOracleComp.query (spec := fun _ : Unit => Bool) ()).runLog
        fun _ => pure false) (true, [((), true)]) := by
  simp [ProbOracleComp.runLog, StateT.run]

example :
    (ProbComp.eval
        ((ProbOracleComp.query (spec := fun _ : Bool => Bool) false).runLog
          fun q => pure q)).map Prod.fst =
      PMF.pure false := by
  rw [ProbOracleComp.map_fst_eval_runLog]
  simp [ProbOracleComp.run_query]

end CslibFrontierTests.OracleCodec
