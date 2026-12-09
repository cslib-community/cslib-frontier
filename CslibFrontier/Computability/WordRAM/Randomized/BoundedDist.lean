/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
public import CslibFrontier.Computability.WordRAM.Resizable.Randomized

/-!
# Frontier-bounded compositional distributional execution (`ExecCodeDistBounded`)

Instantiates `Cslib.WordRAM.ExecCodeDistBy` with `Cslib.WordRAM.Resizable.ExecRandBounded w L`,
requiring every load and store inside its base randomized leaves to address memory strictly below
`L`.
-/

public section

namespace Cslib.WordRAM

open scoped ENNReal

/-- Access-bounded compositional distributional execution requiring all leaf loads and stores to
stay strictly below address `L`. -/
abbrev ExecCodeDistBounded {B : Basis} {r : ℕ} (w L : ℕ) :
    Code B r → Data r → PMF (Data r) → ℝ≥0∞ → Prop :=
  ExecCodeDistBy (Resizable.ExecRandBounded w L)

namespace ExecCodeDistBounded

variable {B : Basis} {r w L : ℕ} {c c₁ c₂ pos neg body : Code B r} {cond : Cond r} {x y : Data r}
  {μ μ₁ μ' : PMF (Data r)} {T T' T₁ T₂ : ℝ≥0∞}

/-- Alias for `ExecCodeDistBy.of_execRand` specialized to `Resizable.ExecRandBounded w L`. -/
theorem of_execRandBounded {m : ProbComp (Data r × ℕ)} (h : Resizable.ExecRandBounded w L c x m) :
    ExecCodeDistBounded w L c x (Prod.fst <$> m).eval (ProbComp.expect m fun z => (z.2 : ℝ≥0∞)) :=
  ExecCodeDistBy.of_execRand h

/-- Alias for `ExecCodeDistBy.mono` specialized to `ExecCodeDistBounded w L`. -/
theorem mono (h : ExecCodeDistBounded w L c x μ T) (hle : T ≤ T') :
    ExecCodeDistBounded w L c x μ T' :=
  ExecCodeDistBy.mono h hle

/-- Alias for `ExecCodeDistBy.seq` specialized to `ExecCodeDistBounded w L`. -/
theorem seq {μ₂ : Data r → PMF (Data r)} {T₂ : Data r → ℝ≥0∞}
    (h₁ : ExecCodeDistBounded w L c₁ x μ₁ T₁)
    (h₂ : ∀ y ∈ μ₁.support, ExecCodeDistBounded w L c₂ y (μ₂ y) (T₂ y)) :
    ExecCodeDistBounded w L (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y) :=
  ExecCodeDistBy.seq h₁ h₂

/-- Alias for `ExecCodeDistBy.branch_pos` specialized to `ExecCodeDistBounded w L`. -/
theorem branch_pos (hc : cond.Holds x) (h : ExecCodeDistBounded w L pos x μ T) :
    ExecCodeDistBounded w L (.branch cond pos neg) x μ (T + 1) :=
  ExecCodeDistBy.branch_pos hc h

/-- Alias for `ExecCodeDistBy.branch_neg` specialized to `ExecCodeDistBounded w L`. -/
theorem branch_neg (hc : ¬cond.Holds x) (h : ExecCodeDistBounded w L neg x μ T) :
    ExecCodeDistBounded w L (.branch cond pos neg) x μ (T + 2) :=
  ExecCodeDistBy.branch_neg hc h

/-- Alias for `ExecCodeDistBy.loop_iter` specialized to `ExecCodeDistBounded w L`. -/
theorem loop_iter {μb : PMF (Data r)} {μl : Data r → PMF (Data r)} {Tb : ℝ≥0∞}
    {Tl : Data r → ℝ≥0∞} (hc : cond.Holds x) (hb : ExecCodeDistBounded w L body x μb Tb)
    (hl : ∀ y ∈ μb.support, ExecCodeDistBounded w L (.loop cond body) y (μl y) (Tl y)) :
    ExecCodeDistBounded w L (.loop cond body) x (μb.bind μl) (Tb + 2 + ∑' y, μb y * Tl y) :=
  ExecCodeDistBy.loop_iter hc hb hl

/-- Alias for `ExecCodeDistBy.loop_geometric` specialized to `ExecCodeDistBounded w L`. -/
theorem loop_geometric (I Q : Data r → Prop) {μ_body : Data r → PMF (Data r)}
    {T_body : Data r → ℝ≥0∞} {B_body p_exit : ℝ≥0∞}
    (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hb : ∀ z, I z → cond.Holds z → ExecCodeDistBounded w L body z (μ_body z) (T_body z))
    (hB : ∀ z, I z → cond.Holds z → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds z → ∀ y ∈ (μ_body z).support, LoopStateInv cond I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y})
    (hx : LoopStateInv cond I Q x) :
    ExecCodeDistBounded w L (.loop cond body) x (loopExitPMF cond μ_body x)
      ((B_body + 2) / p_exit + 2) :=
  ExecCodeDistBy.loop_geometric I Q hp_pos hp_top hb hB hinv hp_exit hx

/-- Rewrite the output distribution and weaken the expected-time bound. -/
theorem congr_dist (h : ExecCodeDistBounded w L c x μ T) (hμ : μ = μ') (hT : T ≤ T') :
    ExecCodeDistBounded w L c x μ' T' :=
  ExecCodeDistBy.congr_dist h hμ hT

/-- Sequencing after a deterministic first stage (`PMF.pure y`). -/
theorem seq_pure (h₁ : ExecCodeDistBounded w L c₁ x (PMF.pure y) T₁)
    (h₂ : ExecCodeDistBounded w L c₂ y μ T₂) :
    ExecCodeDistBounded w L (.seq c₁ c₂) x μ (T₁ + T₂) :=
  ExecCodeDistBy.seq_pure h₁ h₂

/-- Forget the address bound of an `ExecCodeDistBounded` derivation. -/
theorem toExecCodeDist (h : ExecCodeDistBounded w L c x μ T) : ExecCodeDist w c x μ T :=
  h.mono_leaf fun hm => hm.toExecRand

/-- Lift an `ExecBoundedExact` deterministic derivation into `ExecCodeDistBounded`. -/
theorem of_execBoundedExact {n : ℕ} (h : ExecBoundedExact w L c x y n) :
    ExecCodeDistBounded w L c x (PMF.pure y) (n : ℝ≥0∞) := by
  simpa [ProbComp.expect_pure, map_pure, ProbComp.eval_pure] using
    of_execRandBounded (Resizable.ExecRandBounded.of_execBoundedExact h)

end ExecCodeDistBounded

end Cslib.WordRAM
end
