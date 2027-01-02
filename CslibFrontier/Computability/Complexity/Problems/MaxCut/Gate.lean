/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Gain

/-!
# Reset and transition of a gate input arm

The two upper arms of Figure 4 in Elsässer and Tscheuschner (arXiv:1004.5329v3,
p. 8) use the same proportions. A weak bias only decides ties in their core gains.
The reset lemma below concerns the input arms, not the lower arm or the entire circuit.
-/

public section

namespace Cslib.Complexity.MaxCut

local instance {p : Bool → Prop} [Decidable (p false)] [Decidable (p true)] :
    Decidable (∀ v, p v) :=
  decidable_of_iff (p false ∧ p true) Bool.forall_bool.symm

/-- Stability against a bias too weak to change a nonzero core gain. -/
abbrev StableWithBias (gain : ℤ) (color preferred : Bool) : Prop :=
  gain < 0 ∨ (gain = 0 ∧ color = preferred)

/-- Nonpositive ordinary gain, followed on a tie by the unit preference
vote, suffices for stability with that preference. -/
theorem stableWithBias_of_nonpos {gain : ℤ} {color pref : Bool} (hg : gain ≤ 0)
    (ht : gain = 0 → vote color (!pref) 1 ≤ 0) :
    StableWithBias gain color pref := by
  rcases lt_or_eq_of_le hg with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    have hv := ht h
    cases color <;> cases pref <;> simp [vote] at hv ⊢

/-- A positive scale changes neither a strict sign nor a bias-resolved tie. -/
theorem StableWithBias.of_scaled {gain scale : ℤ} {color pref : Bool} (hk : 0 < scale)
    (hs : StableWithBias (scale * gain) color pref) : StableWithBias gain color pref := by
  rcases hs with hs | ⟨hs, hc⟩
  · exact Or.inl (lt_of_not_ge fun h => (not_lt_of_ge (mul_nonneg hk.le h)) hs)
  · exact Or.inr ⟨(mul_eq_zero.mp hs).resolve_left (ne_of_gt hk), hc⟩

/-- With an integral core gain, a bias can resolve ties while preserving strict
core preferences, even in the presence of smaller external perturbations. -/
theorem stableWithBias_of_weighted_gain {gain scale bias rest : ℤ}
    {color preferred : Bool} (hb : 0 ≤ bias) (hscale : 2 * bias ≤ scale) (hrest : -bias < rest)
    (hstable : scale * gain + vote color (!preferred) bias + rest ≤ 0) :
    StableWithBias gain color preferred := by
  have hk : 0 ≤ scale := by omega
  have hv : -bias ≤ vote color (!preferred) bias := by
    unfold vote
    split <;> omega
  have hn : gain ≤ 0 := by
    by_contra h
    have h₁ : 1 ≤ gain := by omega
    have hm := mul_le_mul_of_nonneg_left h₁ hk
    simp only [mul_one] at hm
    omega
  rcases lt_or_eq_of_le hn with hlt | heq
  · exact Or.inl hlt
  · right
    refine ⟨heq, ?_⟩
    cases color <;> cases preferred <;> simp_all [vote] <;> omega

private abbrev inputArmStable (active x gate monitor a b c u₁ u₂ u₃ u₄ : Bool) : Prop :=
  StableWithBias (vote a x 8 + vote a true 4 + vote a b 4) a active ∧
  StableWithBias (vote b a 4 + vote b false 4 + vote b u₁ 2 + vote b c 2) b (!active) ∧
  StableWithBias (vote c u₄ 2 + vote c b 2 + vote c false 1 + vote c monitor 1) c active ∧
  StableWithBias (vote u₁ b 2 + vote u₁ u₂ 2) u₁ (active && a) ∧
  StableWithBias (vote u₂ u₁ 2 + vote u₂ gate 2) u₂ (!(active && a)) ∧
  StableWithBias (vote u₃ gate 2 + vote u₃ u₄ 2) u₃ active ∧
  StableWithBias (vote u₄ u₃ 2 + vote u₄ c 2) u₄ (!active)

private theorem pathColors :
    ∀ p start finish u v : Bool, (start ≠ p ∨ finish ≠ !p) →
      StableWithBias (vote u start 2 + vote u v 2) u p →
      StableWithBias (vote v u 2 + vote v finish 2) v (!p) → u = p ∧ v = !p := by
  intro p start finish
  cases p <;> cases start <;> cases finish <;> decide

private theorem pathColor (p start finish u v : Bool) (h : finish ≠ !p)
    (hu : StableWithBias (vote u start 2 + vote u v 2) u p)
    (hv : StableWithBias (vote v u 2 + vote v finish 2) v (!p)) : u = p :=
  (pathColors p start finish u v (Or.inr h) hu hv).1

private theorem inputArm_reset_core :
    ∀ x gate a b c u₁ u₄ : Bool,
      (gate = false → u₁ = false) → (gate = true → u₄ = true) →
      StableWithBias (vote a x 8 + vote a true 4 + vote a b 4) a false →
      StableWithBias (vote b a 4 + vote b false 4 + vote b u₁ 2 + vote b c 2) b true →
      StableWithBias (vote c u₄ 2 + vote c b 2 + vote c false 1 + vote c true 1) c false →
      a = false ∧ b = true ∧ c = false := by
  intro x gate a b
  cases x <;> cases gate <;> cases a <;> cases b <;> decide

private theorem inputArm_reset {x gate a b c u₁ u₂ u₃ u₄ : Bool}
    (h : inputArmStable false x gate true a b c u₁ u₂ u₃ u₄) :
    a = false ∧ b = true ∧ c = false := by
  obtain ⟨ha, hb, hc, h₁, h₂, h₃, h₄⟩ := h
  have hleft (hg : gate = false) : u₁ = false :=
    pathColor false b gate u₁ u₂ (by simp [hg]) h₁ h₂
  have hright (hg : gate = true) : u₄ = true :=
    pathColor true c gate u₄ u₃ (by simp [hg]) (by simpa only [add_comm, Bool.not_false] using h₄)
      (by simpa only [add_comm, Bool.not_true] using h₃)
  exact inputArm_reset_core x gate a b c u₁ u₄ hleft hright ha hb hc

private theorem inputArm_alpha :
    ∀ x a b : Bool, StableWithBias (vote a x 8 + vote a true 4 + vote a b 4) a true →
      a = !x := by decide

private theorem inputArm_transition_core :
    ∀ x gate monitor b c u₁ u₄ : Bool,
      (gate = !x → u₁ = !x) → (gate = false → u₄ = false) →
      StableWithBias (vote b (!x) 4 + vote b false 4 + vote b u₁ 2 + vote b c 2) b false →
      StableWithBias (vote c u₄ 2 + vote c b 2 + vote c false 1 + vote c monitor 1) c true →
      b = x := by
  intro x gate monitor b
  cases x <;> cases gate <;> cases monitor <;> cases b <;> decide

private theorem inputArm_transition {x gate monitor a b c u₁ u₂ u₃ u₄ : Bool}
    (h : inputArmStable true x gate monitor a b c u₁ u₂ u₃ u₄) :
    a = !x ∧ b = x := by
  obtain ⟨ha, hb, hc, h₁, h₂, h₃, h₄⟩ := h
  have halpha := inputArm_alpha x a b ha
  have hleft (hg : gate = !x) : u₁ = !x := by
    have hn : gate ≠ !a := by
      rw [hg, halpha]
      cases x <;> decide
    exact halpha ▸ pathColor a b gate u₁ u₂ hn h₁ h₂
  have hright (hg : gate = false) : u₄ = false :=
    pathColor false c gate u₄ u₃ (by simp [hg]) (by simpa only [add_comm, Bool.not_true] using h₄)
      (by simpa only [add_comm, Bool.not_false] using h₃)
  rw [halpha] at hb
  exact ⟨halpha, inputArm_transition_core x gate monitor b c u₁ u₄ hleft hright hb hc⟩

private theorem inputArm_gamma :
    ∀ b u₄ c monitor : Bool, (b = false ∨ u₄ = false) →
      StableWithBias (vote c u₄ 2 + vote c b 2 + vote c false 1 + vote c monitor 1) c true →
      c = true := by
  intro b
  cases b <;> decide

private theorem inputArm_transition_ports {x gate monitor a b c u₁ u₂ u₃ u₄ : Bool}
    (h : inputArmStable true x gate monitor a b c u₁ u₂ u₃ u₄) :
    ((x = false ∨ gate = false) → c = true) ∧
    ((x = false ∨ gate = true) → 0 ≤ vote gate u₂ 2 + vote gate u₃ 2) := by
  obtain ⟨ha, hb⟩ := inputArm_transition h
  obtain ⟨_, _, hc, h₁, h₂, h₃, h₄⟩ := h
  have hleft : u₂ = x := by
    have hn : b ≠ a := by
      rw [ha, hb]
      cases x <;> decide
    have hu := (pathColors a b gate u₁ u₂ (Or.inl hn) h₁ h₂).2
    simpa only [ha, Bool.not_not] using hu
  have hrev₄ : StableWithBias (vote u₄ c 2 + vote u₄ u₃ 2) u₄ false := by
    simpa only [add_comm, Bool.not_true] using h₄
  have hrev₃ : StableWithBias (vote u₃ u₄ 2 + vote u₃ gate 2) u₃ (!false) := by
    simpa only [add_comm, Bool.not_false] using h₃
  have hgamma (hn : x = false ∨ gate = false) : c = true := by
    apply inputArm_gamma b u₄ c monitor _ hc
    rcases hn with hx | hg
    · exact Or.inl (hb.trans hx)
    · exact Or.inr (pathColor false c gate u₄ u₃ (by simp [hg]) hrev₄ hrev₃)
  refine ⟨hgamma, ?_⟩
  intro hn
  by_cases hsame : gate = x
  · rw [hleft, ← hsame]
    cases gate <;> cases u₃ <;> decide
  have hg : gate = true ∧ x = false := by
    cases gate <;> cases x <;> simp_all
  have hc' := hgamma (Or.inl hg.2)
  have hright : u₃ = true := by
    exact (pathColors false c gate u₄ u₃ (Or.inl (by simp [hc'])) hrev₄ hrev₃).2
  rw [hg.1, hleft, hg.2, hright]
  decide

/-- Vertices of either of the two proportional input arms in Figure 4. -/
inductive InputArmVertex
  | input | gate | monitor | zero | one | alpha | beta | gamma | u1 | u2 | u3 | u4
  deriving DecidableEq

/-- One input arm at the second arm's relative weights. The first arm has the
same edges at 64 times these weights. The bias and monitor edges outside the
arm are supplied separately. -/
@[expose] def inputArmEdges (label : InputArmVertex → ℕ) : List WeightedEdge :=
  let e (u v : InputArmVertex) (w : ℕ) : WeightedEdge := ⟨label u, label v, w⟩
  [e .input .one 8, e .input .alpha 8, e .alpha .one 4, e .alpha .beta 4,
    e .beta .zero 4, e .beta .u1 2, e .u1 .u2 2, e .u2 .gate 2,
    e .gate .u3 2, e .u3 .u4 2, e .u4 .gamma 2, e .gamma .beta 2,
    e .gamma .zero 1, e .gamma .monitor 1]

private theorem inputArmEdgeGains (label : InputArmVertex ↪ ℕ) (side : ℕ → Bool)
    (v : InputArmVertex) :
    vertexGain (inputArmEdges label) side (label v) =
      let c (u : InputArmVertex) := side (label u)
      match v with
      | .input => vote (c v) (c .one) 8 + vote (c v) (c .alpha) 8
      | .alpha => vote (c v) (c .input) 8 + vote (c v) (c .one) 4 + vote (c v) (c .beta) 4
      | .beta => vote (c v) (c .alpha) 4 + vote (c v) (c .zero) 4 +
        vote (c v) (c .u1) 2 + vote (c v) (c .gamma) 2
      | .gamma => vote (c v) (c .u4) 2 + vote (c v) (c .beta) 2 +
        vote (c v) (c .zero) 1 + vote (c v) (c .monitor) 1
      | .u1 => vote (c v) (c .beta) 2 + vote (c v) (c .u2) 2
      | .u2 => vote (c v) (c .u1) 2 + vote (c v) (c .gate) 2
      | .u3 => vote (c v) (c .gate) 2 + vote (c v) (c .u4) 2
      | .u4 => vote (c v) (c .u3) 2 + vote (c v) (c .gamma) 2
      | .gate => vote (c v) (c .u2) 2 + vote (c v) (c .u3) 2
      | .monitor => vote (c v) (c .gamma) 1
      | .zero => vote (c v) (c .beta) 4 + vote (c v) (c .gamma) 1
      | .one => vote (c v) (c .input) 8 + vote (c v) (c .alpha) 4 := by
  unfold vertexGain
  rw [cutWeight_flip_sub_eq_edgeVotes]
  cases v <;> simp [inputArmEdges, edgeVote, label.injective.eq_iff, add_assoc]

/-- In natural mode an upper arm's alpha complements the input. This does
not depend on the path switch or any of the lower-priority auxiliaries. -/
theorem inputArmEdges_alpha_of_natural (label : InputArmVertex ↪ ℕ) (side : ℕ → Bool)
    (hone : side (label .one) = true)
    (ha : StableWithBias (vertexGain (inputArmEdges label) side (label .alpha))
      (side (label .alpha)) true) :
    side (label .alpha) = !(side (label .input)) := by
  rw [inputArmEdgeGains] at ha
  dsimp only at ha
  rw [hone] at ha
  exact (show ∀ a b x : Bool,
      StableWithBias (vote a x 8 + vote a true 4 + vote a b 4) a true →
        a = !x by decide) _ _ _ ha

/-- In reset, the upper arm has zero input gain. In transition it reads the
input and gives the detector color and gate-flip bounds used for gate repair. -/
theorem inputArmEdges_spec (label : InputArmVertex ↪ ℕ) (side : ℕ → Bool) (active : Bool)
    (hzero : side (label .zero) = false) (hone : side (label .one) = true)
    (hstable :
      let c (v : InputArmVertex) := side (label v)
      let ok (v : InputArmVertex) (pref : Bool) :=
        StableWithBias (vertexGain (inputArmEdges label) side (label v)) (c v) pref
      ok .alpha active ∧ ok .beta (!active) ∧ ok .gamma active ∧
      ok .u1 (active && c .alpha) ∧ ok .u2 (!(active && c .alpha)) ∧
      ok .u3 active ∧ ok .u4 (!active)) :
    let c (v : InputArmVertex) := side (label v)
    (active = false → c .monitor = true →
      c .alpha = false ∧ c .beta = true ∧ c .gamma = false ∧
        vertexGain (inputArmEdges label) side (label .input) = 0) ∧
    (active = true → c .alpha = !(c .input) ∧ c .beta = c .input ∧
      ((c .input = false ∨ c .gate = false) → c .gamma = true) ∧
      ((c .input = false ∨ c .gate = true) →
        0 ≤ vertexGain (inputArmEdges label) side (label .gate))) := by
  dsimp only at hstable ⊢
  simp only [inputArmEdgeGains, hzero, hone] at hstable
  constructor
  · intro hm hz
    have hs := hstable
    rw [hm, hz] at hs
    obtain ⟨ha, hb, hc⟩ := inputArm_reset hs
    refine ⟨ha, hb, hc, ?_⟩
    rw [inputArmEdgeGains]
    simp only [ha, hone]
    cases side (label .input) <;> decide
  · intro hm
    rw [hm] at hstable
    obtain ⟨ha, hb⟩ := inputArm_transition hstable
    obtain ⟨hgamma, hgate⟩ := inputArm_transition_ports hstable
    exact ⟨ha, hb, hgamma, by simpa only [inputArmEdgeGains] using hgate⟩

private theorem upper_fault_beta :
    ∀ a b c u : Bool, StableWithBias (vote a true 8 + vote a true 4 + vote a b 4) a true →
      StableWithBias (vote b a 4 + vote b false 4 + vote b u 2 + vote b c 2) b false →
      b = true := by
  intro a
  cases a <;> decide

private theorem upper_fault_gamma :
    ∀ c monitor : Bool,
      StableWithBias (vote c true 2 + vote c true 2 + vote c false 1 + vote c monitor 1)
        c true → c = false := by decide

/-- With two natural boundary monitors, a true input and an erroneous true
gate output make the upper detector match its false reference. Here Type 11
uses the natural bias, but the Type 12 path does not switch. -/
theorem inputArmEdges_detector_fault (label : InputArmVertex ↪ ℕ) (side : ℕ → Bool)
    (hzero : side (label .zero) = false) (hone : side (label .one) = true)
    (hx : side (label .input) = true) (hgate : side (label .gate) = true)
    (hstable :
      let ok (v : InputArmVertex) (pref : Bool) :=
        StableWithBias (vertexGain (inputArmEdges label) side (label v)) (side (label v)) pref
      ok .alpha true ∧ ok .beta false ∧ ok .gamma true ∧ ok .u3 false ∧ ok .u4 true) :
    side (label .gamma) = false := by
  dsimp only at hstable
  simp only [inputArmEdgeGains, hzero, hone, hx, hgate] at hstable
  obtain ⟨ha, hb, hc, h₃, h₄⟩ := hstable
  have hbeta := upper_fault_beta _ _ _ _ ha hb
  have hu := pathColor true (side (label .gamma)) true (side (label .u4)) (side (label .u3))
    (by decide) (by simpa only [add_comm] using h₄)
    (by simpa only [add_comm, Bool.not_true] using h₃)
  rw [hbeta, hu] at hc
  exact upper_fault_gamma _ _ hc

private example : inputArmStable false false true true false true false false true false true :=
  by decide

private example : inputArmStable true false true true true false true true false true false :=
  by decide

private abbrev sigmaStable (active x sigma tau : Bool) : Prop :=
  StableWithBias (vote sigma x 32 + vote sigma false 16 + vote sigma tau 16) sigma (!active)

private abbrev tauStable (active sigma tau delta : Bool) : Prop :=
  StableWithBias (vote tau sigma 16 + vote tau true 8 + vote tau delta 8) tau active

private abbrev deltaStable (active tau delta other beta : Bool) : Prop :=
  StableWithBias (vote delta tau 8 + vote delta false 8 + vote delta other 4 +
    vote delta beta 4) delta (!active)

private theorem delta_reset_some :
    ∀ tau delta other beta : Bool, deltaStable false tau delta other beta →
      (delta || other) = true := by
  intro tau
  cases tau <;> decide

private theorem sigma_reset :
    ∀ x sigma tau delta other : Bool, deltaStable false tau delta other false →
      tauStable false sigma tau delta → sigmaStable false x sigma tau → sigma = true := by
  intro x sigma
  cases x <;> cases sigma <;> decide

private theorem tau_transition :
    ∀ x sigma tau delta : Bool, sigmaStable true x sigma tau → tauStable true sigma tau delta →
      tau = x := by
  intro x
  cases x <;> decide

private theorem delta_transition :
    ∀ x₁ x₂ d₁ d₂ beta : Bool, deltaStable true x₁ d₁ d₂ beta →
      deltaStable true x₂ d₂ d₁ beta → (!(d₁ && d₂)) = (x₁ || x₂) := by
  intro x₁ x₂
  cases x₁ <;> cases x₂ <;> decide

private abbrev lowerBetaStable (active d₁ d₂ beta gamma u₉ : Bool) : Prop :=
  StableWithBias (vote beta d₁ 4 + vote beta d₂ 4 + vote beta u₉ 2 +
    vote beta gamma 2) beta active

private abbrev lowerGammaStable (active monitor beta gamma u₁₂ : Bool) : Prop :=
  StableWithBias (vote gamma u₁₂ 2 + vote gamma beta 2 + vote gamma true 1 +
    vote gamma monitor 1) gamma (!active)

private theorem lowerBridge_reset :
    ∀ gate d₁ d₂ beta gamma u₉ u₁₂ : Bool,
      (d₁ || d₂) = true → (gate = true → u₉ = true) → (gate = false → u₁₂ = false) →
      lowerBetaStable false d₁ d₂ beta gamma u₉ → lowerGammaStable false false beta gamma u₁₂ →
      beta = false ∧ gamma = true := by
  intro gate d₁ d₂ beta
  cases gate <;> cases d₁ <;> cases d₂ <;> cases beta <;> decide

private theorem lowerBridge_transition :
    ∀ expected gate monitor d₁ d₂ beta gamma u₉ u₁₂ : Bool,
      (!(d₁ && d₂)) = expected → (gate = !expected → u₉ = !expected) →
      (gate = true → u₁₂ = true) →
      lowerBetaStable true d₁ d₂ beta gamma u₉ → lowerGammaStable true monitor beta gamma u₁₂ →
      beta = expected := by
  intro expected gate monitor d₁ d₂ beta
  cases expected <;> cases gate <;> cases monitor <;> cases d₁ <;> cases d₂ <;>
    cases beta <;> decide

private theorem lower_gamma_transition :
    ∀ monitor beta gamma u₁₂ : Bool, (beta = true ∨ u₁₂ = true) →
      lowerGammaStable true monitor beta gamma u₁₂ → gamma = false := by
  intro monitor
  cases monitor <;> decide

/-- Vertices of the lower arm in Figure 4, including the two input chains. -/
inductive LowerArmVertex
  | left | right | gate | monitor | zero | one
  | leftSigma | rightSigma | leftTau | rightTau | leftDelta | rightDelta
  | beta | gamma | u9 | u10 | u11 | u12
  deriving DecidableEq

/-- The lower arm of Figure 4 at one quarter of its displayed weights.
The bias edges and the monitor's other edges are supplied separately. -/
@[expose] def lowerArmEdges (label : LowerArmVertex → ℕ) : List WeightedEdge :=
  let e (u v : LowerArmVertex) (w : ℕ) : WeightedEdge := ⟨label u, label v, w⟩
  [e .left .zero 32, e .right .zero 32,
    e .left .leftSigma 32, e .right .rightSigma 32,
    e .leftSigma .zero 16, e .rightSigma .zero 16,
    e .leftSigma .leftTau 16, e .rightSigma .rightTau 16,
    e .leftTau .one 8, e .rightTau .one 8,
    e .leftTau .leftDelta 8, e .rightTau .rightDelta 8,
    e .leftDelta .zero 8, e .rightDelta .zero 8, e .leftDelta .rightDelta 4,
    e .leftDelta .beta 4, e .rightDelta .beta 4,
    e .beta .u9 2, e .u9 .u10 2, e .u10 .gate 2,
    e .gate .u11 2, e .u11 .u12 2, e .u12 .gamma 2,
    e .gamma .beta 2, e .gamma .one 1, e .gamma .monitor 1]

private theorem lowerArmEdgeGains (label : LowerArmVertex ↪ ℕ) (side : ℕ → Bool)
    (v : LowerArmVertex) :
    vertexGain (lowerArmEdges label) side (label v) =
      let c (u : LowerArmVertex) := side (label u)
      let a := c v
      match v with
      | .left => vote a (c .zero) 32 + vote a (c .leftSigma) 32
      | .right => vote a (c .zero) 32 + vote a (c .rightSigma) 32
      | .leftSigma => vote a (c .left) 32 + vote a (c .zero) 16 + vote a (c .leftTau) 16
      | .rightSigma => vote a (c .right) 32 + vote a (c .zero) 16 + vote a (c .rightTau) 16
      | .leftTau => vote a (c .leftSigma) 16 + vote a (c .one) 8 + vote a (c .leftDelta) 8
      | .rightTau => vote a (c .rightSigma) 16 + vote a (c .one) 8 + vote a (c .rightDelta) 8
      | .leftDelta => vote a (c .leftTau) 8 + vote a (c .zero) 8 +
        vote a (c .rightDelta) 4 + vote a (c .beta) 4
      | .rightDelta => vote a (c .rightTau) 8 + vote a (c .zero) 8 +
        vote a (c .leftDelta) 4 + vote a (c .beta) 4
      | .beta => vote a (c .leftDelta) 4 + vote a (c .rightDelta) 4 +
        vote a (c .u9) 2 + vote a (c .gamma) 2
      | .gamma => vote a (c .u12) 2 + vote a (c .beta) 2 + vote a (c .one) 1 +
        vote a (c .monitor) 1
      | .u9 => vote a (c .beta) 2 + vote a (c .u10) 2
      | .u10 => vote a (c .u9) 2 + vote a (c .gate) 2
      | .u11 => vote a (c .gate) 2 + vote a (c .u12) 2
      | .u12 => vote a (c .u11) 2 + vote a (c .gamma) 2
      | .gate => vote a (c .u10) 2 + vote a (c .u11) 2
      | .monitor => vote a (c .gamma) 1
      | .zero => vote a (c .left) 32 + vote a (c .right) 32 + vote a (c .leftSigma) 16 +
        vote a (c .rightSigma) 16 + vote a (c .leftDelta) 8 + vote a (c .rightDelta) 8
      | .one => vote a (c .leftTau) 8 + vote a (c .rightTau) 8 + vote a (c .gamma) 1 := by
  unfold vertexGain
  rw [cutWeight_flip_sub_eq_edgeVotes]
  cases v <;> simp [lowerArmEdges, edgeVote, label.injective.eq_iff, add_assoc]

/-- The preferred internal color in the lower arm. In transition the left path
uses `!left && !right`, the conjunction of the two upper alpha colors. -/
def LowerArmVertex.preferred (v : LowerArmVertex) (active left right : Bool) : Bool :=
  match v with
  | .leftSigma | .rightSigma | .leftDelta | .rightDelta | .gamma | .u11 => !active
  | .leftTau | .rightTau | .beta | .u12 => active
  | .u9 => if active then !(left || right) else true
  | .u10 => if active then left || right else false
  | _ => false

/-- Assemble the lower-arm local inequalities when the mode and switch
are both `active` and the two input colors set the left path preference. -/
theorem lowerArmStable_all (a : LowerArmVertex → ℕ) (side : ℕ → Bool) (active : Bool) :
    let lower := active && (side (a .left) || side (a .right))
    let ok (u : LowerArmVertex) (pref : Bool) :=
      StableWithBias (vertexGain (lowerArmEdges a) side (a u)) (side (a u)) pref
    (ok .leftSigma (!active) ∧ ok .rightSigma (!active) ∧ ok .leftTau active ∧
      ok .rightTau active ∧ ok .leftDelta (!active) ∧ ok .rightDelta (!active) ∧
      ok .beta active ∧ ok .gamma (!active) ∧ ok .u9 (!lower) ∧ ok .u10 lower ∧
      ok .u11 (!active) ∧ ok .u12 active) →
    ∀ u ∈ ([.leftSigma, .rightSigma, .leftTau, .rightTau, .leftDelta, .rightDelta,
      .beta, .gamma, .u9, .u10, .u11, .u12] : List LowerArmVertex),
      ok u (u.preferred active (side (a .left)) (side (a .right))) := by
  dsimp only
  rintro ⟨hs₀, hs₁, ht₀, ht₁, hd₀, hd₁, hb, hg, h₉, h₁₀, h₁₁, h₁₂⟩ u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs₀
  · exact hs₁
  · exact ht₀
  · exact ht₁
  · exact hd₀
  · exact hd₁
  · exact hb
  · exact hg
  · cases active <;> simpa [LowerArmVertex.preferred] using h₉
  · cases active <;> simpa [LowerArmVertex.preferred] using h₁₀
  · exact h₁₁
  · exact h₁₂

/-- In reset the lower arm contributes zero gain at either input. In transition
the beta vertex carries their OR, and the detector and gate gains support gate repair. -/
theorem lowerArmEdges_spec (label : LowerArmVertex ↪ ℕ) (side : ℕ → Bool) (active : Bool)
    (hzero : side (label .zero) = false) (hone : side (label .one) = true)
    (hstable : ∀ v ∈ ([.leftSigma, .rightSigma, .leftTau, .rightTau, .leftDelta,
      .rightDelta, .beta, .gamma, .u9, .u10, .u11, .u12] : List LowerArmVertex),
      StableWithBias (vertexGain (lowerArmEdges label) side (label v)) (side (label v))
        (v.preferred active (side (label .left)) (side (label .right)))) :
    let c (v : LowerArmVertex) := side (label v)
    (active = false → c .monitor = false → c .beta = false ∧ c .gamma = true ∧
      vertexGain (lowerArmEdges label) side (label .left) = 0 ∧
      vertexGain (lowerArmEdges label) side (label .right) = 0) ∧
    (active = true →
      let expected := c .left || c .right
      c .beta = expected ∧ (c .gate = !expected → c .gamma = false) ∧
        (c .gate = expected → 0 ≤ vertexGain (lowerArmEdges label) side (label .gate))) := by
  dsimp only
  let c (v : LowerArmVertex) := side (label v)
  have hs₁ : sigmaStable active (c .left) (c .leftSigma) (c .leftTau) := by
    simpa only [lowerArmEdgeGains, hzero, LowerArmVertex.preferred] using
      hstable .leftSigma (by decide)
  have hs₂ : sigmaStable active (c .right) (c .rightSigma) (c .rightTau) := by
    simpa only [lowerArmEdgeGains, hzero, LowerArmVertex.preferred] using
      hstable .rightSigma (by decide)
  have ht₁ : tauStable active (c .leftSigma) (c .leftTau) (c .leftDelta) := by
    simpa only [lowerArmEdgeGains, hone, LowerArmVertex.preferred] using
      hstable .leftTau (by decide)
  have ht₂ : tauStable active (c .rightSigma) (c .rightTau) (c .rightDelta) := by
    simpa only [lowerArmEdgeGains, hone, LowerArmVertex.preferred] using
      hstable .rightTau (by decide)
  have hd₁ : deltaStable active (c .leftTau) (c .leftDelta) (c .rightDelta) (c .beta) := by
    simpa only [lowerArmEdgeGains, hzero, LowerArmVertex.preferred] using
      hstable .leftDelta (by decide)
  have hd₂ : deltaStable active (c .rightTau) (c .rightDelta) (c .leftDelta) (c .beta) := by
    simpa only [lowerArmEdgeGains, hzero, LowerArmVertex.preferred] using
      hstable .rightDelta (by decide)
  have hb : lowerBetaStable active (c .leftDelta) (c .rightDelta) (c .beta) (c .gamma)
      (c .u9) := by
    simpa only [lowerArmEdgeGains, LowerArmVertex.preferred] using hstable .beta (by decide)
  have hg : lowerGammaStable active (c .monitor) (c .beta) (c .gamma) (c .u12) := by
    simpa only [lowerArmEdgeGains, hone, LowerArmVertex.preferred] using hstable .gamma (by decide)
  let p := LowerArmVertex.u9.preferred active (c .left) (c .right)
  have hpaths (hn : c .beta ≠ p ∨ c .gate ≠ !p) : c .u9 = p ∧ c .u10 = !p := by
    have hp : LowerArmVertex.u10.preferred active (c .left) (c .right) = !p := by
      cases active <;> simp [p, LowerArmVertex.preferred]
    refine pathColors p (c .beta) (c .gate) (c .u9) (c .u10) hn ?_ ?_
    · simpa only [lowerArmEdgeGains] using hstable .u9 (by decide)
    · rw [← hp]
      simpa only [lowerArmEdgeGains] using hstable .u10 (by decide)
  have hleft (hmode : c .gate = p) : c .u9 = p := by
    have hn : c .gate ≠ !p := by
      rw [hmode]
      cases p <;> decide
    exact (hpaths (Or.inr hn)).1
  have hright (hm : c .gate = active) : c .u12 = active := by
    have hn : c .gate ≠ !active := by
      rw [hm]
      cases active <;> decide
    refine pathColor active (c .gamma) (c .gate) (c .u12) (c .u11) hn ?_ ?_
    · simpa only [lowerArmEdgeGains, LowerArmVertex.preferred, add_comm] using
        hstable .u12 (by decide)
    · simpa only [lowerArmEdgeGains, LowerArmVertex.preferred, add_comm] using
        hstable .u11 (by decide)
  constructor
  · intro hm hz
    subst active
    change c .monitor = false at hz
    have hd := delta_reset_some (c .leftTau) (c .leftDelta) (c .rightDelta) (c .beta)
      hd₁
    have hl : c .gate = true → c .u9 = true := by
      simpa [p, LowerArmVertex.preferred] using hleft
    rw [hz] at hg
    obtain ⟨hbeta, hgamma⟩ := lowerBridge_reset (c .gate) (c .leftDelta) (c .rightDelta)
      (c .beta) (c .gamma) (c .u9) (c .u12) hd hl hright hb hg
    rw [hbeta] at hd₁ hd₂
    have hσ₁ := sigma_reset (c .left) (c .leftSigma) (c .leftTau) (c .leftDelta)
      (c .rightDelta) hd₁ ht₁ hs₁
    have hσ₂ := sigma_reset (c .right) (c .rightSigma) (c .rightTau) (c .rightDelta)
      (c .leftDelta) hd₂ ht₂ hs₂
    refine ⟨hbeta, hgamma, ?_, ?_⟩
    · rw [lowerArmEdgeGains]
      dsimp only
      rw [hzero, show side (label .leftSigma) = true from hσ₁]
      cases side (label .left) <;> decide
    · rw [lowerArmEdgeGains]
      dsimp only
      rw [hzero, show side (label .rightSigma) = true from hσ₂]
      cases side (label .right) <;> decide
  · intro hm
    subst active
    have htLeft := tau_transition (c .left) (c .leftSigma) (c .leftTau) (c .leftDelta)
      hs₁ ht₁
    have htRight := tau_transition (c .right) (c .rightSigma) (c .rightTau) (c .rightDelta)
      hs₂ ht₂
    rw [htLeft] at hd₁
    rw [htRight] at hd₂
    have hdelta := delta_transition (c .left) (c .right) (c .leftDelta) (c .rightDelta)
      (c .beta) hd₁ hd₂
    let expected := c .left || c .right
    have hl : c .gate = !expected → c .u9 = !expected := by
      simpa [p, expected, LowerArmVertex.preferred] using hleft
    have hbeta := lowerBridge_transition expected (c .gate) (c .monitor) (c .leftDelta)
      (c .rightDelta) (c .beta) (c .gamma) (c .u9) (c .u12) hdelta hl
      hright hb hg
    refine ⟨hbeta, ?_, ?_⟩
    · intro hgaten
      change c .gate = !expected at hgaten
      apply lower_gamma_transition (c .monitor) (c .beta) (c .gamma) (c .u12) _ hg
      by_cases he : expected = false
      · exact Or.inr (hright (by simpa only [he, Bool.not_false] using hgaten))
      · exact Or.inl (hbeta.trans (Bool.eq_true_of_ne_false he))
    · intro hgaten
      change c .gate = expected at hgaten
      have hp : p = !expected := by simp [p, expected, LowerArmVertex.preferred]
      have hn : c .beta ≠ p := by
        rw [hp, hbeta]
        cases expected <;> decide
      have hu := (hpaths (Or.inl hn)).2
      rw [hp, Bool.not_not] at hu
      have hgain : 0 ≤ vote (c .gate) (c .u10) 2 + vote (c .gate) (c .u11) 2 := by
        rw [hu, ← hgaten]
        cases c .gate <;> cases c .u11 <;> decide
      simpa only [lowerArmEdgeGains] using hgain

private theorem lower_zero_delta :
    ∀ active sigma tau delta other beta : Bool, sigmaStable active false sigma tau →
      tauStable active sigma tau delta → deltaStable active tau delta other beta →
      delta = true := by
  intro active sigma tau
  cases active <;> cases sigma <;> cases tau <;> decide

private theorem lower_fault_gamma :
    ∀ monitor beta gamma u₉ : Bool, lowerBetaStable true true true beta gamma u₉ →
      lowerGammaStable true monitor beta gamma false → gamma = true := by
  intro monitor
  cases monitor <;> decide

/-- With two natural boundary monitors, two false inputs and an erroneous false
gate output make the lower detector match its true reference. The lower path
keeps its equal-boundary bias, rather than its transition bias. -/
theorem lowerArmEdges_detector_fault (label : LowerArmVertex ↪ ℕ) (side : ℕ → Bool)
    (hzero : side (label .zero) = false) (hone : side (label .one) = true)
    (hleft : side (label .left) = false) (hright : side (label .right) = false)
    (hgate : side (label .gate) = false)
    (hstable :
      let ok (v : LowerArmVertex) (pref : Bool) :=
        StableWithBias (vertexGain (lowerArmEdges label) side (label v)) (side (label v)) pref
      ok .leftSigma false ∧ ok .rightSigma false ∧ ok .leftTau true ∧ ok .rightTau true ∧
      ok .leftDelta false ∧ ok .rightDelta false ∧ ok .beta true ∧ ok .gamma false ∧
      ok .u11 true ∧ ok .u12 false) :
    side (label .gamma) = true := by
  dsimp only at hstable
  simp only [lowerArmEdgeGains, hzero, hone, hleft, hright, hgate] at hstable
  obtain ⟨hs₁, hs₂, ht₁, ht₂, hd₁, hd₂, hb, hg, h₁₁, h₁₂⟩ := hstable
  have hδ₁ := lower_zero_delta true _ _ _ _ _ hs₁ ht₁ hd₁
  have hδ₂ := lower_zero_delta true _ _ _ _ _ hs₂ ht₂ hd₂
  have hu := pathColor false (side (label .gamma)) false (side (label .u12))
    (side (label .u11)) (by decide) (by simpa only [add_comm] using h₁₂)
    (by simpa only [add_comm, Bool.not_false] using h₁₁)
  rw [hδ₁, hδ₂] at hb
  rw [hu] at hg
  exact lower_fault_gamma _ _ _ _ hb hg

end Cslib.Complexity.MaxCut
