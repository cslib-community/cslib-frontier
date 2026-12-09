/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.PP.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Deterministic
import Mathlib.Tactic.Linarith
import CslibFrontier.Probability.PMF.Marginal

/-!
# Deterministic preimages and clock absorption for `PPTIME`

This leaf module proves affine clock absorption (`Cslib.Complexity.PPTIME_mono_of_le_mul_add`) and
closure of `PPTIME` under deterministic `ComputableInO` preimages
(`Cslib.Complexity.preimage_mem_PPTIME`), depending only on `PP.Time` and multi-tape probabilistic
Turing machine composition.

## Main results

* `Cslib.Complexity.PPTIME_mono_of_le_mul_add`: `PPTIME` absorbs constant affine factors in the
  clock bound.
* `Cslib.Complexity.preimage_mem_PPTIME`: deterministic `ComputableInO` preimage of a `PPTIME`
  language.
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM

/-- `PPTIME` absorbs constant affine factors in the clock bound. -/
theorem PPTIME_mono_of_le_mul_add {α : Type*} {enc : α ↪ List Bool}
    {t₁ t₂ : ℕ → ℕ} {C : ℕ} (h : ∀ n, t₁ n ≤ C * t₂ n + C) :
    PPTIME enc t₁ ⊆ PPTIME enc t₂ := by
  rintro A ⟨c₁, c₂, k, State, hfin, machine, hA⟩
  refine ⟨c₁ * C, c₁ * C + c₂, k, State, hfin, machine, hA.mono fun a => ?_⟩
  have := Nat.mul_le_mul_left c₁ (h (enc a).length)
  rw [Nat.mul_add, ← Nat.mul_assoc] at this
  omega

/-- Deterministic preimage of a `PPTIME` language under a `ComputableInO` function. -/
theorem preimage_mem_PPTIME {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {B : Set β} {t' t : ℕ → ℕ} {g : α → β} {T S : α → ℕ} {C : ℕ}
    (hB : B ∈ PPTIME encB t') (hg : ComputableInO g encA encB T S)
    (ht : ∀ a, T a + t' (encB (g a)).length ≤ C * t (encA a).length + C) :
    g ⁻¹' B ∈ PPTIME encA t := by
  obtain ⟨c₁, c₂, k₁, State₁, hfin₁, m₁, hm₁⟩ := hB
  obtain ⟨c₀, ⟨k₀, State₀, hfin₀, m₀, hm₀⟩, -⟩ := hg
  let p₀ := MultiTapePTM.ofDeterministic (Oracle := Empty) m₀
  let compM := m₁.comp p₀ false
  refine PPTIME_mono_of_le_mul_add (C := (2 * c₀ + c₁ + 1) * C + (2 * c₀ + c₁ + c₂ + 5))
    (fun _ => le_rfl) ?_
  refine ⟨1, 0, k₁ + k₀ + 2, _, inferInstance, compM, fun a => ?_⟩
  let t0 := c₀ * (T a + 1)
  let t1 := c₁ * t' (encB (g a)).length + c₂
  have hrun0 := hm₀ a
  have hhalt0 : (m₀.runFrom (m₀.initCfg (encA a)) t0).state = none :=
    hrun0.2.1 (MultiTapeNTM.ComputationPath.ofDeterministic m₀ (encA a) t0) le_rfl
  have hout0 : (m₀.runFrom (m₀.initCfg (encA a)) t0).output = encB (g a) := by
    obtain ⟨u, hu, hout⟩ := hrun0.1
    have heq : m₀.runFrom (m₀.initCfg (encA a)) u = m₀.runFrom (m₀.initCfg (encA a)) t0 := by
      rcases le_total u t0 with hle | hle
      · exact (m₀.runFrom_eq_of_halt _ hle hu).symm
      · exact m₀.runFrom_eq_of_halt _ hle hhalt0
    rw [← heq, hout]
  have hp0_cfg : ProbComp.eval (p₀.runClosedConfigFrom t0 (p₀.initialConfig (encA a))) =
      PMF.pure { p₀.initialConfig (encA a) with
        tapes := m₀.runFrom (m₀.initCfg (encA a)) t0 } := by
    have h := MultiTapePTM.run_interpret_runConfigFrom_ofDeterministic (Oracle := Empty) m₀
      (ProbComp.uniform Bool) Empty.elim
      (fun q (s : Unit) => (fun b => (b, s)) <$> ProbComp.unifOracle q)
      (Cslib.Probability.PMF.uniformOfFintype Bool)
      (fun s => by
        rw [OracleComp.run_interpret_stateless]
        exact congrArg (PMF.map (fun b => (b, s))) (ProbComp.eval_uniform Bool))
      t0 (p₀.initialConfig (encA a)) ()
    rw [OracleComp.run_interpret_stateless] at h
    have hfst := congrArg (PMF.map Prod.fst) h
    rwa [PMF.monad_map_eq_map, Probability.PMF.map_map_eq_self _ fun _ => rfl, PMF.pure_map,
      ← OracleComp.evalWith_eq_interpret] at hfst
  have hp0_out : ProbComp.eval (p₀.runClosed t0 (encA a)) = PMF.pure (encB (g a)) := by
    rw [MultiTapePTM.eval_runClosed_ofDeterministic, hout0]
  have hfirst : ∀ final ∈ (ProbComp.eval
      (p₀.runClosedConfigFrom t0 (p₀.initialConfig (encA a)))).support,
      final.tapes.state = none := by
    intro final hf
    rw [hp0_cfg, PMF.mem_support_pure_iff] at hf
    subst hf
    exact hhalt0
  have hsecond : ∀ word ∈ (ProbComp.eval (p₀.runClosed t0 (encA a))).support,
      ∀ final ∈ (ProbComp.eval (m₁.runClosedConfigFrom t1 (m₁.initialConfig word))).support,
        final.tapes.state = none := by
    intro word hw
    rw [hp0_out, PMF.mem_support_pure_iff] at hw
    subst hw
    exact (hm₁ (g a)).1
  have htot_le : t0 + (t0 + 4 + t1) ≤
      1 * (((2 * c₀ + c₁ + 1) * C + (2 * c₀ + c₁ + c₂ + 5)) * t (encA a).length +
        ((2 * c₀ + c₁ + 1) * C + (2 * c₀ + c₁ + c₂ + 5))) + 0 := by
    have hta := ht a
    dsimp only [t0, t1]
    nlinarith
  have hcomp_halt := MultiTapePTM.comp_halted p₀ m₁ false (encA a) t0 t1 hfirst hsecond
  have hcomp_eval := MultiTapePTM.eval_comp p₀ m₁ false (encA a) t0 t1 hfirst hsecond
  rw [hp0_out, Cslib.Probability.PMF.monad_bind_eq_bind, PMF.pure_bind] at hcomp_eval
  refine ⟨?_, ?_⟩
  · rw [compM.eval_runClosedConfigFrom_eq_of_halted _ htot_le hcomp_halt]
    exact hcomp_halt
  · rw [compM.eval_runClosed_eq_of_halted _ htot_le hcomp_halt, hcomp_eval]
    exact (hm₁ (g a)).2

end Cslib.Complexity
