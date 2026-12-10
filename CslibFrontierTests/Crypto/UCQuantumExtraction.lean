/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Extraction.Theorem
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ExtractableOracle.Support

/-!
# A read, an extraction and a second read

The client reads the value at address zero, requests extraction for that value, and reads
the same address again. It observes whether the reads agree. The extractor also checks whether
a matching post-extraction read was made at the extracted address. With 17-bit values both
its failure probability and the client's distinguishing advantage have bounds below one.
-/

public section

namespace CslibFrontierTests.Crypto.UCQuantumExtraction

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC.Quantum
  Cslib.Crypto.Protocols.UC.Quantum.Extraction

/-- Decode the single address wire as one of the two table entries. -/
def addr (c : Fin 1 → Bool) : Option (Fin 2) := some (if c 0 then 1 else 0)

/-- Classical read and extraction ports on a 17-bit table. -/
abbrev Ports := BlindPorts (Fin 2) 17 1 Empty

/-- Read an address, extract its value, then check for consistency on a second read. -/
noncomputable def checkRead : ProbOracleComp Ports Bool := do
  let v ← ProbOracleComp.query (spec := Ports) (.inr ⟨.read 0, Function.Embedding.ofIsEmpty⟩)
  let _ ← ProbOracleComp.query (spec := Ports) (.inr ⟨.extract v, Function.Embedding.ofIsEmpty⟩)
  let w ← ProbOracleComp.query (spec := Ports) (.inr ⟨.read 0, Function.Embedding.ofIsEmpty⟩)
  return decide (v = w)

private theorem checkRead_cost (weight : OraclePort (Fin 2) 17 → ℕ)
    (hr : weight (.read 0) = 1) (he : ∀ v, weight (.extract v) = 0) :
    OracleComp.IsCostBounded (portCost weight) checkRead 2 := by
  unfold checkRead
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun v => ?_⟩
  · simp [portCost, hr]
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
  · simp [portCost, hr, he]
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => .pure _ _⟩
  simp [portCost, hr, he]

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

private theorem error₁ : extractErr₁ 17 2 = 1 / 16 := by
  apply NNReal.coe_injective
  rw [coe_extractErr₁, show (2 / 2 ^ 17 : ℝ) = (1 / 256) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

private theorem table_agrees (ρ : DeviceState (Wires.card Empty) Ref Unit) :
    (forget (TableOracle 17 addr)).run checkRead ρ = pure true := by
  rw [QMachine.run_eq_bind]
  have h (s : (TableOracle 17 addr).State) :
      Prod.fst <$> ((forget (TableOracle 17 addr)).host Empty).runFrom checkRead s = pure true := by
    change pure (decide (s.1 0 = s.1 0)) = (pure true : ProbOracleComp (ClosedPorts _) Bool)
    simp
  trans (forget (TableOracle 17 addr)).init.eval.bind (fun _ => PMF.pure true)
  · apply congrArg _
    funext s
    rw [h s]
    simp
  · simp

/-- The read-agreement bit is within advantage 1/16 of always returning true. -/
theorem readAgreement (ρ : DeviceState (Wires.card Empty) Ref Unit) :
    Game.advantage ((forget (ExtractableOracle 17 addr)).run checkRead ρ)
        (pure true) ≤ 1 / 16 := by
  rw [← table_agrees ρ, ← error₁]
  exact advantage_forget_extractable_table_le addr checkRead
    (checkRead_cost _ rfl (fun _ => rfl)) ρ

/-- The probability that the second read matches the target at an address different from the
extracted one is less than 1/8. -/
theorem mismatch (ρ : DeviceState (Wires.card Empty) Ref Unit) :
    Game.succProbability (((forget (ExtractableOracle 17 addr)).runState checkRead ρ).map
      fun x => x.2.bad) < 1 / 8 := by
  refine lt_of_le_of_lt (succProbability_bad_le addr checkRead
    (checkRead_cost _ rfl (fun _ => rfl)) (checkRead_cost _ rfl (fun _ => rfl)) ρ) ?_
  norm_num [extractErr₂, error₁]

/-- The first extraction records its returned address. A second request, even for a different
target, returns `none` and leaves the first target and address intact. -/
theorem firstExtractionFixesTarget (t t' : Fin 17 → Bool) {out : Option (Fin 2) × Book (Fin 2) 17}
    (h : out ∈ OracleComp.support
      (((ExtractableOracle 17 addr).handle (.extract t)).run Book.init)) :
    out.2.cut = some (t, out.1) ∧
      ((ExtractableOracle 17 addr).handle (.extract t')).run out.2 = pure (none, out.2) := by
  have hs := mem_support_extractableOracle_extract addr t Book.init h
  rw [hs]
  exact ⟨rfl, rfl⟩

end CslibFrontierTests.Crypto.UCQuantumExtraction
