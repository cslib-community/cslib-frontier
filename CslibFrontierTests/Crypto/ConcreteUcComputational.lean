/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.ComputationalConcrete
import Mathlib.Tactic.NormNum

/-!
# Concrete computational UC tests

Standalone `example`-only verification suite covering every public declaration of
`CslibFrontier.Crypto.Protocols.UC.ComputationalConcrete`:

1. `WithinAuxLen`, `WithinSamplerTime`, `withinAuxLen_of_withinSamplerTime`, and
   `withinAuxLen_of_isPPTOn`, together with deterministic `0`-coin and empty-auxiliary collapse
   via `sampled_eq_of_isQueryBounded_zero` and `sampled_eq_eval_empty_of_withinAuxLen_zero`.
2. Quantitative `CloseTo` transfers (`indistinguishableWithin_sampled_of_closeTo`,
   `indistinguishableWithin_sampled_auxLen_of_closeTo`, `closeTo_sampled_of_closeTo`), additive
   game hopping via `Game.IndistinguishableWithin.trans`, and concrete-to-asymptotic collapses
   `Close.of_indistinguishableWithin_auxLen` and `Close.of_indistinguishableWithin_time`.
3. Concrete UC dummy-adversary and single-child endpoint transfers
   (`indistinguishableWithin_sampled_of_dummy`, `indistinguishableWithin_sampled_oneChild`),
   asymptotic lifts `Witness.of_indistinguishableWithin_auxLen` and
   `EmulatesOn.of_indistinguishableWithin_auxLen`, and strict-PPT ideal sampled realization under
   `ExecCap` (`Witness.isPPTOn_ideal_sampled`).
4. Concrete `< 1` sharpness witnesses via `exists_sampled_exec_sharpness` at `1 / 4` (`b = 2,
   num = 1`) and `3 / 8` (`b = 3, num = 3`), separating `WithinAuxLen k 0` from `WithinAuxLen k 1`
   and refuting strictly tighter budgets and asymptotic `Close`.
-/

namespace CslibFrontierTests.Crypto.ConcreteUcComputational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Computational
open scoped ENNReal NNReal

/-! ### Auxiliary-input budgets and zero-coin / empty-word collapse -/

example (x y : Run) (t k : ℕ)
    (ht : WithinSamplerTime k t BitString.sampleList)
    (h0 : (x k []).eval = (y k []).eval) :
    WithinAuxLen k t BitString.sampleList ∧
      (∃ L : ℕ → ℕ, PolynomiallyBounded L ∧ ∀ m, WithinAuxLen m (L m) BitString.sampleList) ∧
      (∃ z : List Bool, sampled x (fun _ => pure []) k = (x k z).eval) ∧
      Game.advantage (sampled x (fun _ => pure []) k) (sampled y (fun _ => pure []) k) = 0 := by
  have hlen : WithinAuxLen k t BitString.sampleList := withinAuxLen_of_withinSamplerTime ht
  have hsched := withinAuxLen_of_isPPTOn isPPTOn_sampleList
  have hq0 : ((fun _ : ℕ => (pure [] : ProbComp (List Bool))) k).IsQueryBounded 0 :=
    OracleComp.IsCostBounded.pure [] 0
  have hdet := sampled_eq_of_isQueryBounded_zero x (fun _ => pure []) k hq0
  have he : WithinAuxLen k 0 (fun _ : ℕ => (pure [] : ProbComp (List Bool))) := fun z hz => by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    simp [hz]
  have hadv0 :
      Game.advantage (sampled x (fun _ => pure []) k) (sampled y (fun _ => pure []) k) = 0 := by
    rw [sampled_eq_eval_empty_of_withinAuxLen_zero x he,
      sampled_eq_eval_empty_of_withinAuxLen_zero y he, h0, Game.advantage_self]
  exact ⟨hlen, hsched, hdet, hadv0⟩

/-! ### Quantitative `CloseTo` transfers, hopping, and collapses to `Close` -/

example (x y : Run) (ε : ℕ → ℝ≥0)
    (h : ∀ k w, CloseTo (x k w).eval (y k w).eval (ε k)) :
    Game.IndistinguishableWithin (sampled x) (sampled y)
        (fun k (_ : Unit) draw => (draw k).IsQueryBounded 0) (fun k _ => ε k) ∧
      (∀ k draw, (draw k).IsQueryBounded 0 →
        ∃ w, Game.advantage (sampled x draw k) (sampled y draw k) ≤ ε k ∧
          sampled x draw k = (x k w).eval) := by
  have hind : Game.IndistinguishableWithin (sampled x) (sampled y)
      (fun k (_ : Unit) draw => (draw k).IsQueryBounded 0) (fun k _ => ε k) :=
    indistinguishableWithin_sampled_of_closeTo fun k _ _ _ w _ => h k w
  refine ⟨hind, fun k draw hq => ?_⟩
  obtain ⟨w, hw⟩ := sampled_eq_of_isQueryBounded_zero x draw k hq
  exact ⟨w, hind k () draw hq, hw⟩

example (x y z : Run) (ε₁ ε₂ : ℕ → ℕ → ℝ≥0)
    (hmono₁ : ∀ k, Monotone (ε₁ k)) (hmono₂ : ∀ k, Monotone (ε₂ k))
    (h₁ : ∀ k w, CloseTo (x k w).eval (y k w).eval (ε₁ k w.length))
    (h₂ : ∀ k w, CloseTo (y k w).eval (z k w).eval (ε₂ k w.length))
    (hneg : ∀ L : ℕ → ℕ, PolynomiallyBounded L →
      Negligible (fun k => ε₁ k (L k) + ε₂ k (L k))) :
    Game.IndistinguishableWithin (sampled x) (sampled z) WithinAuxLen
        (fun k len => ε₁ k len + ε₂ k len) ∧
      Close x z := by
  have hc₁ := indistinguishableWithin_sampled_auxLen_of_closeTo hmono₁ h₁
  have hc₂ := indistinguishableWithin_sampled_auxLen_of_closeTo hmono₂ h₂
  have htrans := hc₁.trans hc₂
  exact ⟨htrans, Close.of_indistinguishableWithin_auxLen htrans hneg⟩

example (x y : Run) (draw₁ draw₂ : Sampler) (δ ε : ℝ≥0) (k : ℕ)
    (hdraw : CloseTo (draw₁ k).eval (draw₂ k).eval δ)
    (hrun : ∀ w ∈ (draw₂ k).eval.support, CloseTo (x k w).eval (y k w).eval ε) :
    Game.advantage (sampled x draw₁ k) (sampled y draw₂ k) ≤ δ + ε := by
  have hclose := closeTo_sampled_of_closeTo hdraw hrun
  rw [← ENNReal.coe_add] at hclose
  exact Game.closeTo_iff_advantage_le.mp hclose

example (x y : Run) (ε : ℕ → ℕ → ℝ≥0)
    (h : Game.IndistinguishableWithin (sampled x) (sampled y) WithinSamplerTime ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun k => ε k (T k))) :
    Close x y :=
  Close.of_indistinguishableWithin_time h hneg

/-! ### Concrete UC dummy/child endpoint transfers, `Witness`/`EmulatesOn` lifts, and `ExecCap` -/

example {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {X₀ : Protocol n I O N₁ R₁}
    (D : ExecAdversary n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁))
    (A : ExecAdversary n I O N₁ R₁ Q R)
    (C : Finset (Fin n)) (Z : Environment n I O Q R)
    {Resource : Type*} {Within : ℕ → Resource → Sampler → Prop} {ε₀ ε₁ : ℕ → Resource → ℝ≥0}
    (hpre : Game.IndistinguishableWithin
      (sampled (exec X₀ A C Z)) (sampled (exec X A C Z)) Within ε₀)
    (hdummy : Game.IndistinguishableWithin
      (sampled (exec X (dummyAdversary n _ _) C (absorbAdversary C A Z)))
      (sampled (exec F D C (absorbAdversary C A Z))) Within ε₁) :
    Game.IndistinguishableWithin
      (sampled (exec X₀ A C Z))
      (sampled (exec F (compSim D A) C Z)) Within (fun k r => ε₀ k r + ε₁ k r) :=
  hpre.trans (indistinguishableWithin_sampled_of_dummy D A C Z hdummy)

example {n : ℕ} {I O N B J K XQ XR FQ FR Q R : Type}
    (P : HybridProtocol n I O N B J K) (X : Protocol n J K XQ XR) (F : Protocol n J K FQ FR)
    (D : ExecAdversary n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR))
    (A : ExecAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R)
    (C : Finset (Fin n)) (Z : Environment n I O Q R)
    {Resource : Type*} {Within : ℕ → Resource → Sampler → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hchild : Game.IndistinguishableWithin
      (sampled (exec X (dummyAdversary n _ _) C (innerTester P C A Z)))
      (sampled (exec F D C (innerTester P C A Z))) Within ε) :
    Game.IndistinguishableWithin
      (sampled (exec (compose P X) A C Z))
      (sampled (exec (compose P F) (compSim (hybridSim D) A) C Z)) Within ε :=
  indistinguishableWithin_sampled_oneChild P X F D A C Z hchild

example {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {net₂ : WordPort N₂ R₂}
    {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {ε : ExecAdversary n I O N₁ R₁ Q R → Finset (Fin n) → Environment n I O Q R →
      ℕ → ℕ → ℝ≥0}
    (h : ∀ A, p.Eligible control A →
      ∃ S, (Profile.execCut party net₂ control F).Eligible control S ∧
        (∀ C Z, p.Tests party control A C Z →
          (Profile.execCut party net₂ control F).Tests party control S C Z) ∧
        ∀ C Z, p.Tests party control A C Z →
          Game.IndistinguishableWithin (sampled (exec X A C Z)) (sampled (exec F S C Z))
            WithinAuxLen (ε A C Z))
    (hneg : ∀ A, p.Eligible control A → ∀ C Z, p.Tests party control A C Z →
      ∀ L : ℕ → ℕ, PolynomiallyBounded L → Negligible (fun k => ε A C Z k (L k)))
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hF : F.IsPPT party net₂)
    (A : ExecAdversary n I O N₁ R₁ Q R) (hA : p.Eligible control A)
    (C : Finset (Fin n)) (Z : Environment n I O Q R) (hZ : p.Tests party control A C Z)
    (draw : Sampler) (hdraw : IsPPTOn encUnary encBits draw) :
    EmulatesOn party control p (Profile.execCut party net₂ control F) X F ∧
      IsPPTOn encUnary encBool (fun k => draw k >>= fun z =>
        exec F (h A hA).choose C Z k z) ∧
      (∀ k, ProbComp.eval (draw k >>= fun z => exec F (h A hA).choose C Z k z) =
        sampled (exec F (h A hA).choose C Z) draw k) := by
  have hem : EmulatesOn party control p (Profile.execCut party net₂ control F) X F :=
    EmulatesOn.of_indistinguishableWithin_auxLen h hneg
  have hS := (h A hA).choose_spec
  have hw : Witness party control p (Profile.execCut party net₂ control F) X F A
      (h A hA).choose :=
    Witness.of_indistinguishableWithin_auxLen hS.1 hS.2.1 hS.2.2 (hneg A hA)
  have hppt := hw.isPPTOn_ideal_sampled rfl (fun hT => hT.2) hparty hF hZ hdraw
  have heval : ∀ k, ProbComp.eval (draw k >>= fun z => exec F (h A hA).choose C Z k z) =
      sampled (exec F (h A hA).choose C Z) draw k := fun k => by
    simp only [sampled, ProbComp.eval_bind]
  exact ⟨hem, hppt, heval⟩

/-! ### Parameterized `< 1` sharpness checks (`1 / 4` and `3 / 8`) -/

example :
    ∃ (X Y : Protocol 1 Bool Bool Unit Unit)
      (A : ExecAdversary 1 Bool Bool Unit Unit (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (C : Finset (Fin 1))
      (Z : Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)),
      Game.IndistinguishableWithin (sampled (exec X A C Z)) (sampled (exec Y A C Z))
        WithinAuxLen (fun _ len => if len = 0 then 0 else (1 : ℝ≥0) / 4) ∧
      (∃ draw : Sampler, IsPPTOn encUnary encBits draw ∧
        (∀ k, Game.advantage (sampled (exec X A C Z) draw k)
          (sampled (exec Y A C Z) draw k) = (1 : ℝ≥0) / 4) ∧
        ¬ Game.IndistinguishableWithin (sampled (exec X A C Z)) (sampled (exec Y A C Z))
          WithinAuxLen (fun _ _ => (1 : ℝ≥0) / 5) ∧
        ¬ Close (exec X A C Z) (exec Y A C Z)) := by
  obtain ⟨X, Y, A, C, Z, -, hbound, draw, hdraw, -, -, hadv, -, hnot, hnotClose⟩ :=
    exists_sampled_exec_sharpness 2 1 (by decide) (by decide)
  have hnorm : ((1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 2 = (1 : ℝ≥0) / 4 := by norm_num
  refine ⟨X, Y, A, C, Z, ?_, draw, hdraw, fun k => (hadv k).trans hnorm, ?_, hnotClose⟩
  · simpa only [hnorm] using hbound
  · exact hnot (fun _ _ => (1 : ℝ≥0) / 5) ⟨0, by rw [hnorm]; norm_num⟩

example :
    ∃ (X Y : Protocol 1 Bool Bool Unit Unit)
      (A : ExecAdversary 1 Bool Bool Unit Unit (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (C : Finset (Fin 1))
      (Z : Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)),
      Game.IndistinguishableWithin (sampled (exec X A C Z)) (sampled (exec Y A C Z))
        WithinAuxLen (fun _ len => if len = 0 then 0 else (3 : ℝ≥0) / 8) ∧
      (∃ draw : Sampler, IsPPTOn encUnary encBits draw ∧
        (∀ k, Game.advantage (sampled (exec X A C Z) draw k)
          (sampled (exec Y A C Z) draw k) = (3 : ℝ≥0) / 8) ∧
        ¬ Game.IndistinguishableWithin (sampled (exec X A C Z)) (sampled (exec Y A C Z))
          WithinAuxLen (fun _ _ => (1 : ℝ≥0) / 3) ∧
        ¬ Close (exec X A C Z) (exec Y A C Z)) := by
  obtain ⟨X, Y, A, C, Z, -, hbound, draw, hdraw, -, -, hadv, -, hnot, hnotClose⟩ :=
    exists_sampled_exec_sharpness 3 3 (by decide) (by decide)
  have hnorm : ((3 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 3 = (3 : ℝ≥0) / 8 := by norm_num
  refine ⟨X, Y, A, C, Z, ?_, draw, hdraw, fun k => (hadv k).trans hnorm, ?_, hnotClose⟩
  · simpa only [hnorm] using hbound
  · exact hnot (fun _ _ => (1 : ℝ≥0) / 3) ⟨0, by rw [hnorm]; norm_num⟩

end CslibFrontierTests.Crypto.ConcreteUcComputational
