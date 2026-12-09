/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OrElse
import CslibFrontier.Computability.Probabilistic.Oracle.Time.Capture
import CslibFrontier.Computability.Probabilistic.Time.Capture
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

set_option linter.privateModule false

/-!
# Regression tests for explicit bounds, `OrElse`, and time-capture rules

Exercises:
- `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds`
  (`computableInPolyTime_exists_timeAndSpace`)
- `CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure` (`mul_pow_le_scale`)
- `CslibFrontier.Computability.Probabilistic.Time.Capture`
- `CslibFrontier.Computability.Probabilistic.Oracle.Time.Capture`
- `CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OrElse` (open oracle)
-/

namespace CslibFrontierTests.Computability.ExplicitBoundsAndCapture

open Cslib Cslib.Probability Turing Turing.MultiTapeTM Turing.MultiTapePTM

/-! ### 1. Explicit bounds (`Bounds`, `PolynomialBound.Closure`) -/

example : ∃ c d : ℕ, ComputableInTimeAndSpace (fun n : ℕ => n + 1) encUnary encUnary
    (fun n => c * ((encUnary n).length + 1) ^ d)
    (fun n => c * ((encUnary n).length + 1) ^ d) :=
  computableInPolyTime_exists_timeAndSpace
    (ComputableInPolyTime.unary_add' (.id' (encIn := encUnary)) (.const 1))

example : 3 * 12 ^ 2 ≤ 3 * 1 ^ 2 * 2 ^ 8 :=
  mul_pow_le_scale (B := 2) (e := 4) (D := 8) (d := 2) (x := 12) (K := 1) (c := 3)
    (by decide) (by decide) (by decide)

/-! ### 2. `Time.Capture` (`bind_with`, `map_with`, `condFalse`) -/

example : ∃ c₀ c d : ℕ,
    let tf : Bool × Bool → ℕ := fun p => c * ((encProd encBool encBool p).length + 1) ^ d
    ComputesInTimeOn encBool encBool
      (fun a => c₀ * ((encBool a).length + 1) + 2 * 1 + (tf (a, false) + tf (a, true)) + 4)
      (fun a => do
        let b ← ProbComp.uniform Bool
        pure (xor a b)) := by
  obtain ⟨c₀, hbind⟩ := ComputesInTimeOn.bind_with (input := encBool)
  obtain ⟨c, d, hxor⟩ := computableInPolyTime_exists_timeAndSpace
    (ComputableInPolyTime.of_finite (fun p : Bool × Bool => xor p.1 p.2)
      (encIn := encProd encBool encBool) (encOut := encBool))
  refine ⟨c₀, c, d, hbind (ComputesInTimeOn.uniform_bool encBool) hxor.computesInTimeOn
    fun a b _ => ?_⟩
  dsimp only
  cases b <;> omega

example : ∃ c₀ c d : ℕ,
    let tf : Bool × Bool → ℕ := fun p => c * ((encProd encBool encBool p).length + 1) ^ d
    ComputesInTimeOn encBool encBool
      (fun a => c₀ * ((encBool a).length + 1) + 2 * 1 + (tf (a, false) + tf (a, true)) + 4)
      (fun a => Bool.and a <$> ProbComp.uniform Bool) := by
  obtain ⟨c₀, hmap⟩ := ComputesInTimeOn.map_with (input := encBool)
  obtain ⟨c, d, hand⟩ := computableInPolyTime_exists_timeAndSpace
    (ComputableInPolyTime.of_finite (fun p : Bool × Bool => Bool.and p.1 p.2)
      (encIn := encProd encBool encBool) (encOut := encBool))
  refine ⟨c₀, c, d, hmap (ComputesInTimeOn.uniform_bool encBool) hand fun a b _ => ?_⟩
  dsimp only
  cases b <;> omega

example : (∃ c d : ℕ, ComputableInTimeAndSpace Bool.not encBool encBool
        (fun a => c * ((encBool a).length + 1) ^ d)
        (fun a => c * ((encBool a).length + 1) ^ d) ∧
      ComputesInTimeOn encBool encBool
        (fun a => 4 * (c * ((encBool a).length + 1) ^ d) + 2 * (encBool a).length + 4 * 1 + 29)
        (fun a => if !a then ProbComp.uniform Bool else pure false)) ∧
    ProbComp.eval (if !false then ProbComp.uniform Bool else pure false : ProbComp Bool) true =
      1 / 2 ∧
    ProbComp.eval (if !true then ProbComp.uniform Bool else pure false : ProbComp Bool) =
      PMF.pure false := by
  obtain ⟨c, d, hnot⟩ := computableInPolyTime_exists_timeAndSpace
    (ComputableInPolyTime.of_finite Bool.not (encIn := encBool) (encOut := encBool))
  have hcf := ComputesInTimeOn.condFalse hnot (ComputesInTimeOn.uniform_bool encBool)
  refine ⟨⟨c, d, hnot, hcf⟩, ?_, ?_⟩
  · rw [show (if (!false) = true then ProbComp.uniform Bool else pure false : ProbComp Bool) =
      ProbComp.uniform Bool from rfl, ProbComp.eval_uniform, PMF.uniformOfFintype_apply]
    simp [one_div]
  · simp

/-! ### 3. `Oracle.Time.Capture.condFalse` -/

private noncomputable def bumpOracle : Unit × List Bool → StateT ℕ PMF (List Bool) :=
  fun _ s => PMF.pure ([true], s + 1)

private noncomputable def queryBoolYes (_ : Bool) : WordOracleComp Unit Bool :=
  (fun w : List Bool => w == [true]) <$>
    (List.take 1 <$> ProbOracleComp.query
      (spec := fun _ : Unit × List Bool => List Bool) ((), [true]))

private theorem queryBoolYes_computesOracleInTimeOn :
    ∃ t : Bool → ℕ, ComputesOracleInTimeOn encBool encBool t queryBoolYes := by
  obtain ⟨c₁, d₁, hprep⟩ := computableInPolyTime_exists_timeAndSpace
    (ComputableInPolyTime.const ([true], 1) :
      ComputableInPolyTime (fun _ : Bool => ([true], 1)) encBool (encProd encBits encUnary))
  obtain ⟨c₂, d₂, hpost⟩ := computableInPolyTime_exists_timeAndSpace
    ((ComputableInPolyTime.id' (encIn := encBits)).beq (.const [true]))
  have hq := ComputesOracleInTimeOn.query_take (Operation := Unit) () hprep
  refine ⟨_, hq.map hpost (tf' := fun _ => c₂ * (1 + 1) ^ d₂) ?_⟩
  intro _ _ _ _ _ w hw
  rw [ProbOracleComp.runWith_map] at hw
  obtain ⟨⟨raw, _⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  have hw_len : w.length ≤ 1 := by
    rcases Prod.mk.inj heq with ⟨rfl, _⟩
    exact (List.length_take_le _ _).trans (le_rfl)
  exact Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (Nat.succ_le_succ hw_len) d₂)

example : (∃ t : Bool → ℕ,
      ComputesOracleInTimeOn encBool encBool t
        (fun a => if !a then queryBoolYes a else pure false)) ∧
    ProbOracleComp.runWith bumpOracle
      (if !true then queryBoolYes true else pure false) 7 = PMF.pure (false, 7) ∧
    ProbOracleComp.runWith bumpOracle
      (if !false then queryBoolYes false else pure false) 7 = PMF.pure (true, 8) := by
  obtain ⟨_, _, hnot⟩ := computableInPolyTime_exists_timeAndSpace
    (ComputableInPolyTime.of_finite Bool.not (encIn := encBool) (encOut := encBool))
  obtain ⟨ty, hyes⟩ := queryBoolYes_computesOracleInTimeOn
  refine ⟨⟨_, ComputesOracleInTimeOn.condFalse hnot hyes⟩, ?_, ?_⟩
  · simp [ProbOracleComp.runWith_pure]
  · simp [queryBoolYes, bumpOracle, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]

/-! ### 4. Open-oracle `MultiTapePTM.orElse` (`orElse_runOracle_halted`, `eval_runOracle_orElse`) -/

private def emitOptTM (o : Option Bool) : MultiTapeTM 0 Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ _ =>
    { inputTape := 0, workTapes := Fin.elim0, output := o, state := none }

private noncomputable def emitOptPTM (o : Option Bool) : MultiTapePTM 0 Bool Unit Unit :=
  ofDeterministic (emitOptTM o)

private theorem emitOptTM_runFrom (o : Option Bool) (input : List Bool) :
    (emitOptTM o).runFrom ((emitOptTM o).initCfg input) 1 =
      { (emitOptTM o).initCfg input with state := none, output := o.toList } := by
  change (emitOptTM o).step ((emitOptTM o).initCfg input) = _
  rw [MultiTapeTM.step_of_state (show ((emitOptTM o).initCfg input).state = some () from rfl)]
  simp only [emitOptTM, MultiTapeTM.tr_ofTr]
  cases o with
  | none =>
      refine Turing.Cfg.ext rfl rfl (funext fun i => i.elim0) (funext fun i => i.elim0)
        (by simp [Turing.Action.apply])
  | some b =>
      cases b <;> refine Turing.Cfg.ext rfl rfl (funext fun i => i.elim0)
        (funext fun i => i.elim0) (by simp [Turing.Action.apply])

private theorem ofDeterministic_runOracle (M : MultiTapeTM 0 Bool Unit)
    (input : List Bool) (t s : ℕ) :
    ProbOracleComp.runWith bumpOracle
      ((ofDeterministic M).runOracleConfigFrom t ((ofDeterministic M).initialConfig input)) s =
    PMF.pure ({ (ofDeterministic M).initialConfig input with
      tapes := M.runFrom (M.initCfg input) t }, s) := by
  rw [ProbOracleComp.runWith_eq_run_interpret]
  exact run_interpret_runConfigFrom_ofDeterministic M _ _ _ (PMF.uniformOfFintype Bool)
    (fun state => by simp only [ProbOracleComp.run_interpret_sample, ProbComp.eval_uniform]) t _ s

private theorem emitOptPTM_support_props (o : Option Bool) (input : List Bool) (s : ℕ)
    {r} (hr : r ∈ (ProbOracleComp.runWith bumpOracle
      ((emitOptPTM o).runOracleConfigFrom 1 ((emitOptPTM o).initialConfig input)) s).support) :
    r.1.tapes.state = none ∧ r.1.tapes.output = o.toList ∧
      ∀ {k₂ : ℕ} {S₂ : Type} (second : MultiTapePTM k₂ Bool S₂ Unit),
        r.1.channels = (second.initialConfig input).channels := by
  rw [emitOptPTM, ofDeterministic_runOracle, PMF.mem_support_pure_iff] at hr
  subst hr
  refine ⟨?_, ?_, fun _ => rfl⟩ <;> rw [emitOptTM_runFrom]

example :
    ∃ (k₂ : ℕ) (S₂ : Type) (_ : Finite S₂) (second : MultiTapePTM k₂ Bool S₂ Unit) (t₂ : ℕ),
      (∀ final ∈ (ProbOracleComp.runWith bumpOracle
          (((emitOptPTM (some true)).orElse second).runOracleConfigFrom
            (1 + ((encBool false).length + 2 + t₂))
            (((emitOptPTM (some true)).orElse second).initialConfig (encBool false))) 7).support,
        final.1.tapes.state = none) ∧
      ProbOracleComp.runWith bumpOracle
        (((emitOptPTM (some true)).orElse second).runOracle
          (1 + ((encBool false).length + 2 + t₂)) (encBool false)) 7 = PMF.pure ([true], 7) ∧
      ProbOracleComp.runWith bumpOracle
        (((emitOptPTM (some false)).orElse second).runOracle
          (1 + ((encBool false).length + 2 + t₂)) (encBool false)) 7 = PMF.pure ([true], 8) ∧
      ProbOracleComp.runWith bumpOracle
        (((emitOptPTM none).orElse second).runOracle
          (1 + ((encBool false).length + 2 + t₂)) (encBool false)) 7 = PMF.pure ([true], 8) := by
  obtain ⟨ty, _, k₂, S₂, hfin₂, second, hm₂⟩ := queryBoolYes_computesOracleInTimeOn
  have h1 (o : Option Bool) : ∀ r ∈ (ProbOracleComp.runWith bumpOracle
      ((emitOptPTM o).runOracleConfigFrom 1 ((emitOptPTM o).initialConfig (encBool false)))
      7).support, r.1.tapes.state = none :=
    fun r hr => (emitOptPTM_support_props o (encBool false) 7 hr).1
  have hch (o : Option Bool) : ∀ r ∈ (ProbOracleComp.runWith bumpOracle
      ((emitOptPTM o).runOracleConfigFrom 1 ((emitOptPTM o).initialConfig (encBool false)))
      7).support, r.1.tapes.output ≠ [true] →
      r.1.channels = (second.initialConfig (encBool false)).channels :=
    fun r hr _ => (emitOptPTM_support_props o (encBool false) 7 hr).2.2 second
  have h2 (o : Option Bool) : ∀ r ∈ (ProbOracleComp.runWith bumpOracle
      ((emitOptPTM o).runOracleConfigFrom 1 ((emitOptPTM o).initialConfig (encBool false)))
      7).support, r.1.tapes.output ≠ [true] → ∀ final ∈ (ProbOracleComp.runWith bumpOracle
        (second.runOracleConfigFrom (ty false) (second.initialConfig (encBool false)))
        r.2).support, final.1.tapes.state = none :=
    fun r _ _ => (hm₂ false ℕ bumpOracle r.2).2
  have hfallback (o : Option Bool) (hne : o.toList ≠ [true]) :
      ProbOracleComp.runWith bumpOracle
        (((emitOptPTM o).orElse second).runOracle
          (1 + ((encBool false).length + 2 + ty false)) (encBool false)) 7 =
        PMF.pure ([true], 8) := by
    rw [eval_runOracle_orElse (emitOptPTM o) second bumpOracle (encBool false) 1 (ty false) 7
      (h1 o) (hch o) (h2 o),
      emitOptPTM, run_interpret_runOracle_ofDeterministic, emitOptTM_runFrom]
    simp only [PMF.pure_bind, hne, ↓reduceIte, ← (hm₂ false ℕ bumpOracle 7).1]
    simp [queryBoolYes, bumpOracle, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      encBool_apply]
  refine ⟨k₂, S₂, hfin₂, second, ty false,
    orElse_runOracle_halted (emitOptPTM (some true)) second bumpOracle (encBool false)
      1 (ty false) 7 (h1 (some true)) (hch (some true)) (h2 (some true)), ?_, ?_, ?_⟩
  · rw [eval_runOracle_orElse (emitOptPTM (some true)) second bumpOracle (encBool false) 1
      (ty false) 7 (h1 (some true)) (hch (some true)) (h2 (some true)),
      emitOptPTM, run_interpret_runOracle_ofDeterministic, emitOptTM_runFrom]
    simp
  · exact hfallback (some false) (by decide)
  · exact hfallback none (by decide)

private def spinTM : MultiTapeTM 0 Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ _ =>
    { inputTape := 0, workTapes := Fin.elim0, output := none, state := some () }

private noncomputable def spinPTM : MultiTapePTM 0 Bool Unit Unit :=
  ofDeterministic spinTM

example :
    (¬ ∀ final ∈ (ProbOracleComp.runWith bumpOracle
        (spinPTM.runOracleConfigFrom 0 (spinPTM.initialConfig (encBool false))) 7).support,
        final.1.tapes.state = none) ∧
      (∀ final ∈ (ProbOracleComp.runWith bumpOracle
          (((emitOptPTM (some true)).orElse spinPTM).runOracleConfigFrom
            (1 + ((encBool false).length + 2 + 0))
            (((emitOptPTM (some true)).orElse spinPTM).initialConfig (encBool false))) 7).support,
        final.1.tapes.state = none) ∧
      ProbOracleComp.runWith bumpOracle
        (((emitOptPTM (some true)).orElse spinPTM).runOracle
          (1 + ((encBool false).length + 2 + 0)) (encBool false)) 7 = PMF.pure ([true], 7) := by
  have h1 : ∀ r ∈ (ProbOracleComp.runWith bumpOracle
      ((emitOptPTM (some true)).runOracleConfigFrom 1
        ((emitOptPTM (some true)).initialConfig (encBool false))) 7).support,
      r.1.tapes.state = none :=
    fun r hr => (emitOptPTM_support_props (some true) (encBool false) 7 hr).1
  have htrue : ∀ r ∈ (ProbOracleComp.runWith bumpOracle
      ((emitOptPTM (some true)).runOracleConfigFrom 1
        ((emitOptPTM (some true)).initialConfig (encBool false))) 7).support,
      r.1.tapes.output = [true] :=
    fun r hr => (emitOptPTM_support_props (some true) (encBool false) 7 hr).2.1
  have hch : ∀ r ∈ (ProbOracleComp.runWith bumpOracle
      ((emitOptPTM (some true)).runOracleConfigFrom 1
        ((emitOptPTM (some true)).initialConfig (encBool false))) 7).support,
      r.1.tapes.output ≠ [true] → r.1.channels = (spinPTM.initialConfig (encBool false)).channels :=
    fun r hr hne => absurd (htrue r hr) hne
  have h2 : ∀ r ∈ (ProbOracleComp.runWith bumpOracle
      ((emitOptPTM (some true)).runOracleConfigFrom 1
        ((emitOptPTM (some true)).initialConfig (encBool false))) 7).support,
      r.1.tapes.output ≠ [true] → ∀ final ∈ (ProbOracleComp.runWith bumpOracle
        (spinPTM.runOracleConfigFrom 0 (spinPTM.initialConfig (encBool false))) r.2).support,
        final.1.tapes.state = none :=
    fun r hr hne => absurd (htrue r hr) hne
  refine ⟨?_,
    orElse_runOracle_halted (emitOptPTM (some true)) spinPTM bumpOracle (encBool false) 1 0 7
      h1 hch h2,
    ?_⟩
  · intro hbad
    have hst : (some () : Option Unit) = none :=
      hbad (spinPTM.initialConfig (encBool false), 7)
        (by rw [spinPTM, ofDeterministic_runOracle, PMF.mem_support_pure_iff]; rfl)
    cases hst
  · rw [eval_runOracle_orElse (emitOptPTM (some true)) spinPTM bumpOracle (encBool false) 1 0 7
      h1 hch h2, emitOptPTM, run_interpret_runOracle_ofDeterministic, emitOptTM_runFrom]
    simp

end CslibFrontierTests.Computability.ExplicitBoundsAndCapture
