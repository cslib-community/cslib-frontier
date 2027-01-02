/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.Scheme
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith

/-!
# Unconditional and Perfect Blindness for Salted Threshold OPRFs

Information-theoretic client-input blindness of the salted `t`-out-of-`n` threshold OPRF against
arbitrary (even all-corrupt, computationally unbounded) malicious servers:

1. **Single-session perfect blindness (`threshOPRFBlindView_eq_uniformNonzero`,
   `threshOPRFBlindView_eq`, `advantage_singleSessionBlindness_eq_zero`):** when `g` generates `G`
   (`Function.Surjective (fun k : F => k * g)`), for any fixed random-oracle table `H`, salt `a`,
   and input `x` with `hashIn H a x != 0`, the blinded request `M = rho * H_in(a, x)` under
   uniform `rho <- F*` has the exact uniform distribution on nonzero group elements
   `(PMF.uniformOfFintype F*).map (fun rho => (rho : F) * g)` (mass `1 / |F*|` on every `y != 0`,
   mass `0` on `0`), completely independent of `x`, giving exact distinguishing advantage `0`.
2. **Two-session malicious-server perfect blindness (`threshOPRFBlindnessGame_false_eq_true`,
   `advantage_threshOPRFBlindnessGame_eq_zero`):** against a malicious stateful server coalition
   choosing any Feldman commitment vector `C` (even maliciously generated), seeing both blinded
   queries `(M0, M1)`, returning arbitrary authorized coalitions and partial evaluations, and even
   learning both canonical-order final outputs `(y(x0), y(x1))` whenever both sessions pass
   `ShareValid` share verification, the server's distinguishing advantage is identically `0`
   whenever `hashIn H a x0 != 0` and `hashIn H a x1 != 0`.
3. **Unconditional random-oracle-averaged blindness (`advantage_roSingleSessionBlindness_le`):**
   averaging over a uniform random oracle `H` removes the `hashIn H a x != 0` precondition, giving
   distinguishing advantage at most `2 / |G|` even against a malicious server given the entire
   oracle table `H`.

As in `CslibFrontier.Crypto.Protocols.OPRF.DiffieHellman`, the nonzero-hash condition
`hashIn H a x != 0` is mathematically necessary for fixed-`H` exact blindness because
`rho * 0 = 0` for every `rho : F*` (recorded in the closed boundary witness at the end of this
module).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFBlindView`: single-session server view
  `(PMF.uniformOfFintype F*).map (threshOPRFBlind H a x)`.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFBlindnessGame`: two-session malicious-server
  blindness game with arbitrary commitment vector `C`, share verification, and canonical output
  reveal.

## Main results

* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFBlindView_eq_uniformNonzero`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFBlindView_eq`: exact uniformity on `G \ {0}`
  and input independence.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFBlindView_apply_of_ne_zero`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFBlindView_apply_zero`: exact pointwise mass on
  nonzero elements and zero mass on `0`.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.advantage_singleSessionBlindness_eq_zero`: exact `0`
  single-session distinguishing advantage against arbitrary malicious servers.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFBlindnessGame_false_eq_true`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.advantage_threshOPRFBlindnessGame_eq_zero`: exact `0`
  two-session malicious-server blindness advantage.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.advantage_roSingleSessionBlindness_le`: unconditional
  `2 / |G|` blindness over a uniform random oracle without `hashIn != 0`.
-/

namespace Cslib.Crypto.AIROM.SaltedThresholdOPRF

open Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing

/-! ### Single-Session Perfect Blindness -/

section SingleSession

variable {F G Salt X Out : Type}
  [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]

/-- Single-session view observed by servers on client input `x`: the blinded group element
`M = rho * H_in(a, x)` for uniform `rho <- F*`. -/
@[expose] public noncomputable def threshOPRFBlindView
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (a : Salt) (x : X) : PMF G :=
  (PMF.uniformOfFintype Fˣ).map (threshOPRFBlind H a x)

private theorem uniform_bind_units_smul_of_ne_zero {α : Type} {g h : G}
    (hg : Function.Surjective fun k : F => k • g) (hh : h ≠ 0) (f : G → PMF α) :
    ((PMF.uniformOfFintype Fˣ).bind fun ρ => f ((ρ : F) • h)) =
      (PMF.uniformOfFintype Fˣ).bind fun ρ => f ((ρ : F) • g) := by
  obtain ⟨c, rfl⟩ := hg h
  have hc : c ≠ 0 := fun h0 => hh (h0 ▸ zero_smul F g)
  let u : Fˣ := Units.mk0 c hc
  have hrew : (fun ρ : Fˣ => f ((ρ : F) • (c • g))) =
      fun ρ : Fˣ => f (((ρ * u : Fˣ) : F) • g) := by
    funext ρ
    simp [u, mul_smul]
  rw [hrew]
  exact Probability.PMF.uniformOfFintype_bind_equiv (Equiv.mulRight u)
    fun ρ : Fˣ => f ((ρ : F) • g)

/-- **Exact Uniformity on Nonzero Group Elements.** When `g` generates `G` and `hashIn H a x != 0`,
`threshOPRFBlindView H a x` is identically `(PMF.uniformOfFintype F*).map (fun rho => rho * g)`,
independent of `x`. -/
public theorem threshOPRFBlindView_eq_uniformNonzero {g : G}
    (hg : Function.Surjective fun k : F => k • g)
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (a : Salt) (x : X)
    (hh : hashIn H a x ≠ 0) :
    threshOPRFBlindView (F := F) H a x =
      (PMF.uniformOfFintype Fˣ).map fun ρ : Fˣ => (ρ : F) • g := by
  simp only [threshOPRFBlindView, threshOPRFBlind, ← PMF.bind_pure_comp, Function.comp_def]
  exact uniform_bind_units_smul_of_ne_zero hg hh PMF.pure

/-- **Single-Session Exact Input Independence.** For any two inputs `x0, x1` with nonzero hashes
`hashIn H a x0 != 0` and `hashIn H a x1 != 0`, their blinded request distributions are identical.
-/
public theorem threshOPRFBlindView_eq {g : G}
    (hg : Function.Surjective fun k : F => k • g)
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (a : Salt) {x₀ x₁ : X}
    (h₀ : hashIn H a x₀ ≠ 0) (h₁ : hashIn H a x₁ ≠ 0) :
    threshOPRFBlindView (F := F) H a x₀ = threshOPRFBlindView (F := F) H a x₁ := by
  rw [threshOPRFBlindView_eq_uniformNonzero hg H a x₀ h₀,
    threshOPRFBlindView_eq_uniformNonzero hg H a x₁ h₁]

/-- When `g` generates `G` and `hashIn H a x != 0`, `threshOPRFBlindView H a x` assigns exact
probability `1 / |F*|` to every nonzero element `y != 0`. -/
public theorem threshOPRFBlindView_apply_of_ne_zero {g : G}
    (hg : Function.Surjective fun k : F => k • g)
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (a : Salt) (x : X)
    (hh : hashIn H a x ≠ 0) {y : G} (hy : y ≠ 0) :
    (threshOPRFBlindView (F := F) H a x y).toReal = 1 / (Fintype.card Fˣ : ℝ) := by
  have hg0 : g ≠ 0 := fun h0 => by
    obtain ⟨c, hc⟩ := hg (hashIn H a x)
    exact hh (hc.symm.trans (by simp [h0]))
  rw [threshOPRFBlindView_eq_uniformNonzero hg H a x hh, PMF.map_apply, tsum_fintype]
  obtain ⟨c, rfl⟩ := hg y
  have hc : c ≠ 0 := fun h0 => hy (h0 ▸ zero_smul F g)
  let u : Fˣ := Units.mk0 c hc
  rw [Finset.sum_eq_single u]
  · simp [u, one_div]
  · intro ρ _ hne
    have hneq : c • g ≠ (ρ : F) • g := fun heq =>
      hne (Units.ext (smul_left_injective F hg0 heq).symm)
    simp [hneq]
  · intro hm
    exact absurd (Finset.mem_univ u) hm

/-- When `hashIn H a x != 0`, `threshOPRFBlindView H a x` assigns probability `0` to the identity
element `0`. -/
public theorem threshOPRFBlindView_apply_zero
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (a : Salt) (x : X)
    (hh : hashIn H a x ≠ 0) :
    (threshOPRFBlindView (F := F) H a x 0).toReal = 0 := by
  classical
  rw [threshOPRFBlindView, PMF.map_apply, tsum_fintype]
  have hzero : ∑ ρ : Fˣ,
      (if (0 : G) = threshOPRFBlind H a x ρ then PMF.uniformOfFintype Fˣ ρ else 0) = 0 :=
    Finset.sum_eq_zero fun ρ _ => by
      have hne : (0 : G) ≠ (ρ : F) • hashIn H a x := (smul_ne_zero ρ.ne_zero hh).symm
      simp [threshOPRFBlind, hne]
  rw [hzero, ENNReal.toReal_zero]

/-- **Single-Session Exact Zero Blindness Advantage.** Against any arbitrary (unbounded, possibly
all-corrupt) server distinguisher `D : G -> ProbComp Bool`, for any fixed `H, a` and inputs
`x0, x1` with `hashIn H a x0 != 0` and `hashIn H a x1 != 0`, distinguishing advantage is `0`. -/
public theorem advantage_singleSessionBlindness_eq_zero {g : G}
    (hg : Function.Surjective fun k : F => k • g)
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (a : Salt) {x₀ x₁ : X}
    (h₀ : hashIn H a x₀ ≠ 0) (h₁ : hashIn H a x₁ ≠ 0) (D : G → ProbComp Bool) :
    Game.advantage
      ((threshOPRFBlindView (F := F) H a x₀).bind fun M => ProbComp.eval (D M))
      ((threshOPRFBlindView (F := F) H a x₁).bind fun M => ProbComp.eval (D M)) = 0 := by
  rw [threshOPRFBlindView_eq hg H a h₀ h₁, Game.advantage_self]

end SingleSession

/-! ### Two-Session Malicious-Server Perfect Blindness -/

section TwoSession

variable {F Party G Salt X Out St : Type}
  [Field F] [Fintype F] [DecidableEq F] [Fintype Party] [AddCommGroup G] [Module F G]

/-- Response emitted by a malicious server coalition in two interleaved OPRF sessions: private
state `state`, two chosen coalitions `coalition0`, `coalition1`, and their partial evaluations. -/
public structure TwoSessionServerReply (Party G St : Type) where
  /-- Arbitrary malicious server state forwarded to the distinguisher. -/
  state : St
  /-- Coalition chosen for session 0. -/
  coalition₀ : Finset Party
  /-- Partial evaluations returned for session 0. -/
  partials₀ : coalition₀ → G
  /-- Coalition chosen for session 1. -/
  coalition₁ : Finset Party
  /-- Partial evaluations returned for session 1. -/
  partials₁ : coalition₁ → G

/-- Two-session malicious-server blindness game against an arbitrary commitment vector `C` (even
maliciously generated), arbitrary stateful server `servers`, and arbitrary distinguisher `D`:
the client runs sessions on `(x0, x1)` (`b = false`) or `(x1, x0)` (`b = true`) with independent
uniform blinding factors `(rho0, rho1) <- F* x F*`, checks authorized coalitions and `ShareValid`
for both sessions against `C`, and reveals the canonical-order outputs `(y(x0), y(x1))` iff both
sessions verify (otherwise `none`). -/
@[expose] public noncomputable def threshOPRFBlindnessGame
    (params : Shamir.Params F Party) (g : G) (C : Fin (params.threshold + 1) → G)
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (a : Salt) (x₀ x₁ : X)
    (servers : G × G → PMF (TwoSessionServerReply Party G St))
    (D : St → Option (Out × Out) → PMF Bool) (b : Bool) : Game :=
  open scoped Classical in
  (PMF.uniformOfFintype (Fˣ × Fˣ)).bind fun (ρ₀, ρ₁) =>
    let xA := if b then x₁ else x₀
    let xB := if b then x₀ else x₁
    let M₀ := threshOPRFBlind H a xA ρ₀
    let M₁ := threshOPRFBlind H a xB ρ₁
    (servers (M₀, M₁)).bind fun rep =>
      let ok₀ := Shamir.authorized params rep.coalition₀ ∧
        ∀ i : rep.coalition₀,
          ShareValid F g (Shamir.Feldman.evalCommit C (params.point i.val)) M₀ (rep.partials₀ i)
      let ok₁ := Shamir.authorized params rep.coalition₁ ∧
        ∀ i : rep.coalition₁,
          ShareValid F g (Shamir.Feldman.evalCommit C (params.point i.val)) M₁ (rep.partials₁ i)
      D rep.state (if ok₀ ∧ ok₁ then
        let yA := threshOPRFClientEval params rep.coalition₀ H a xA ρ₀ rep.partials₀
        let yB := threshOPRFClientEval params rep.coalition₁ H a xB ρ₁ rep.partials₁
        some (if b then (yB, yA) else (yA, yB))
        else none)

private noncomputable def canonTwoSessionBody
    (params : Shamir.Params F Party) (g : G) (C : Fin (params.threshold + 1) → G)
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (a : Salt) (x₀ x₁ : X)
    (servers : G × G → PMF (TwoSessionServerReply Party G St))
    (D : St → Option (Out × Out) → PMF Bool) (M₀ M₁ : G) : Game :=
  open scoped Classical in
  (servers (M₀, M₁)).bind fun rep =>
    let ok₀ := Shamir.authorized params rep.coalition₀ ∧
      ∀ i : rep.coalition₀,
        ShareValid F g (Shamir.Feldman.evalCommit C (params.point i.val)) M₀ (rep.partials₀ i)
    let ok₁ := Shamir.authorized params rep.coalition₁ ∧
      ∀ i : rep.coalition₁,
        ShareValid F g (Shamir.Feldman.evalCommit C (params.point i.val)) M₁ (rep.partials₁ i)
    D rep.state (if hok : ok₀ ∧ ok₁ then
      let sk : F := Classical.choose (match hok with
        | ⟨⟨hAuth₀, hVer₀⟩, _⟩ =>
          threshOPRFCombine_of_shareValid params g C hAuth₀ M₀ rep.partials₀ hVer₀)
      some (threshOPRFEval H a sk x₀, threshOPRFEval H a sk x₁) else none)

private theorem threshOPRFBlindnessGame_eq_canon
    (params : Shamir.Params F Party) {g : G}
    (hg : Function.Surjective fun k : F => k • g) (C : Fin (params.threshold + 1) → G)
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (a : Salt) {x₀ x₁ : X}
    (h₀ : hashIn H a x₀ ≠ 0) (h₁ : hashIn H a x₁ ≠ 0)
    (servers : G × G → PMF (TwoSessionServerReply Party G St))
    (D : St → Option (Out × Out) → PMF Bool) (b : Bool) :
    threshOPRFBlindnessGame params g C H a x₀ x₁ servers D b =
      (PMF.uniformOfFintype Fˣ).bind fun ρ₀ => (PMF.uniformOfFintype Fˣ).bind fun ρ₁ =>
        canonTwoSessionBody params g C H a x₀ x₁ servers D ((ρ₀ : F) • g) ((ρ₁ : F) • g) := by
  classical
  have hg0 : g ≠ 0 := fun h0 => by
    obtain ⟨c, hc⟩ := hg (hashIn H a x₀)
    exact h₀ (hc.symm.trans (by simp [h0]))
  have hprod : (PMF.uniformOfFintype (Fˣ × Fˣ)) =
      (PMF.uniformOfFintype Fˣ).bind fun ρ₀ =>
        (PMF.uniformOfFintype Fˣ).bind fun ρ₁ => PMF.pure (ρ₀, ρ₁) := by
    simpa only [PMF.bind_pure, Equiv.refl_apply] using
      (Probability.PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl (Fˣ × Fˣ)) PMF.pure).symm
  have hEval (x : X) (ρ : Fˣ) (S : Finset Party) (hS : Shamir.authorized params S)
      (partials : S → G) (hver : ∀ i : S,
        ShareValid F g (Shamir.Feldman.evalCommit C (params.point i.val))
          (threshOPRFBlind H a x ρ) (partials i)) (sk : F) (hsk : sk • g = C 0) :
      threshOPRFClientEval params S H a x ρ partials = threshOPRFEval H a sk x := by
    obtain ⟨sk', hsk'g, hcomb⟩ := threshOPRFCombine_of_shareValid params g C hS _ partials hver
    have heq : sk' = sk := smul_left_injective F hg0 (hsk'g.trans hsk.symm)
    rw [threshOPRFClientEval, hcomb, heq, threshOPRFUnblind, threshOPRFBlind,
      smul_comm (ρ : F)⁻¹ sk, ← mul_smul (ρ : F)⁻¹ (ρ : F), inv_mul_cancel₀ ρ.ne_zero, one_smul]
    rfl
  rw [threshOPRFBlindnessGame, hprod]
  simp only [PMF.bind_bind, PMF.pure_bind]
  have hA : hashIn H a (if b then x₁ else x₀) ≠ 0 := by cases b <;> assumption
  have hB : hashIn H a (if b then x₀ else x₁) ≠ 0 := by cases b <;> assumption
  have hbody : ((PMF.uniformOfFintype Fˣ).bind fun ρ₀ => (PMF.uniformOfFintype Fˣ).bind fun ρ₁ =>
      canonTwoSessionBody params g C H a x₀ x₁ servers D
        (threshOPRFBlind H a (if b then x₁ else x₀) ρ₀)
        (threshOPRFBlind H a (if b then x₀ else x₁) ρ₁)) =
      ((PMF.uniformOfFintype Fˣ).bind fun ρ₀ => (PMF.uniformOfFintype Fˣ).bind fun ρ₁ =>
        canonTwoSessionBody params g C H a x₀ x₁ servers D ((ρ₀ : F) • g) ((ρ₁ : F) • g)) :=
    (uniform_bind_units_smul_of_ne_zero hg hA fun M₀ =>
      (PMF.uniformOfFintype Fˣ).bind fun ρ₁ =>
        canonTwoSessionBody params g C H a x₀ x₁ servers D M₀
          ((ρ₁ : F) • hashIn H a (if b then x₀ else x₁))).trans <|
      congrArg (PMF.bind _) (funext fun ρ₀ =>
        uniform_bind_units_smul_of_ne_zero hg hB fun M₁ =>
          canonTwoSessionBody params g C H a x₀ x₁ servers D ((ρ₀ : F) • g) M₁)
  refine (congrArg (PMF.bind _) (funext fun ρ₀ => congrArg (PMF.bind _) (funext fun ρ₁ =>
    congrArg (PMF.bind _) (funext fun rep : TwoSessionServerReply Party G St =>
      congrArg (D rep.state) ?_)))).trans hbody
  dsimp only [canonTwoSessionBody]
  by_cases hok :
      (Shamir.authorized params rep.coalition₀ ∧
        ∀ i : rep.coalition₀, ShareValid F g (Shamir.Feldman.evalCommit C (params.point i.val))
          (threshOPRFBlind H a (if b then x₁ else x₀) ρ₀) (rep.partials₀ i)) ∧
      (Shamir.authorized params rep.coalition₁ ∧
        ∀ i : rep.coalition₁, ShareValid F g (Shamir.Feldman.evalCommit C (params.point i.val))
          (threshOPRFBlind H a (if b then x₀ else x₁) ρ₁) (rep.partials₁ i))
  · rw [ite_eq_left hok, dite_eq_left hok]
    obtain ⟨⟨hAuth₀, hVer₀⟩, ⟨hAuth₁, hVer₁⟩⟩ := hok
    have hsk := (Classical.choose_spec
      (threshOPRFCombine_of_shareValid params g C hAuth₀ _ rep.partials₀ hVer₀)).1
    cases b
    · simp [hEval x₀ ρ₀ rep.coalition₀ hAuth₀ rep.partials₀ hVer₀ _ hsk,
        hEval x₁ ρ₁ rep.coalition₁ hAuth₁ rep.partials₁ hVer₁ _ hsk]
    · simp [hEval x₁ ρ₀ rep.coalition₀ hAuth₀ rep.partials₀ hVer₀ _ hsk,
        hEval x₀ ρ₁ rep.coalition₁ hAuth₁ rep.partials₁ hVer₁ _ hsk]
  · rw [ite_eq_right hok, dite_eq_right hok]

/-- **Two-Session Malicious-Server Perfect Blindness.** For any commitment vector `C`, any
malicious stateful server coalition `servers`, and any distinguisher `D`, the two-session blindness
game has the exact same distribution for both session orders whenever `hashIn H a x0 != 0` and
`hashIn H a x1 != 0`. -/
public theorem threshOPRFBlindnessGame_false_eq_true
    (params : Shamir.Params F Party) {g : G}
    (hg : Function.Surjective fun k : F => k • g) (C : Fin (params.threshold + 1) → G)
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (a : Salt) {x₀ x₁ : X}
    (h₀ : hashIn H a x₀ ≠ 0) (h₁ : hashIn H a x₁ ≠ 0)
    (servers : G × G → PMF (TwoSessionServerReply Party G St))
    (D : St → Option (Out × Out) → PMF Bool) :
    threshOPRFBlindnessGame params g C H a x₀ x₁ servers D false =
      threshOPRFBlindnessGame params g C H a x₀ x₁ servers D true := by
  rw [threshOPRFBlindnessGame_eq_canon params hg C H a h₀ h₁ servers D false,
    threshOPRFBlindnessGame_eq_canon params hg C H a h₀ h₁ servers D true]

/-- **Exact Zero Two-Session Malicious-Server Blindness Advantage.** -/
public theorem advantage_threshOPRFBlindnessGame_eq_zero
    (params : Shamir.Params F Party) {g : G}
    (hg : Function.Surjective fun k : F => k • g) (C : Fin (params.threshold + 1) → G)
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (a : Salt) {x₀ x₁ : X}
    (h₀ : hashIn H a x₀ ≠ 0) (h₁ : hashIn H a x₁ ≠ 0)
    (servers : G × G → PMF (TwoSessionServerReply Party G St))
    (D : St → Option (Out × Out) → PMF Bool) :
    Game.advantage (threshOPRFBlindnessGame params g C H a x₀ x₁ servers D false)
      (threshOPRFBlindnessGame params g C H a x₀ x₁ servers D true) = 0 := by
  rw [threshOPRFBlindnessGame_false_eq_true params hg C H a h₀ h₁ servers D,
    Game.advantage_self]

end TwoSession

/-! ### Unconditional Random-Oracle-Averaged Blindness -/

section ROBlindness

variable {F G Salt X Out : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X]
  [Fintype Out] [Nonempty Out]

private theorem prob_uniformOracle_hashIn_eq_zero (a : Salt) (x : X) :
    ∑ H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out,
        (uniformOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) H).toReal *
          (if hashIn H a x = 0 then (1 : ℝ) else 0) =
      1 / (Fintype.card G : ℝ) := by
  classical
  let d : SaltedThreshOPRFDomain Salt X G := (a, .hashIn x)
  let μ := uniformOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out)
  have hmap : μ.map (fun H => H d) = PMF.uniformOfFintype (OPRFOReply G Out) := by
    simpa [μ, uniformOracle] using Probability.PMF.uniformOfFintype_pi_map_eval d
  have hbind : μ.bind (fun H => PMF.pure (decide (hashIn H a x = 0))) =
      (PMF.uniformOfFintype (OPRFOReply G Out)).bind fun r =>
        PMF.pure (decide (r.groupElem = 0)) := by
    rw [← hmap, PMF.bind_map]
    rfl
  have hlhs : ((μ.bind fun H => PMF.pure (decide (hashIn H a x = 0))) true).toReal =
      ∑ H, (μ H).toReal * (if hashIn H a x = 0 then (1 : ℝ) else 0) := by
    rw [Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun H _ => congrArg ((μ H).toReal * ·) ?_
    by_cases h : hashIn H a x = 0 <;> simp [h]
  have hrhs : (((PMF.uniformOfFintype (OPRFOReply G Out)).bind fun r =>
        PMF.pure (decide (r.groupElem = 0))) true).toReal =
      ∑ r : OPRFOReply G Out, (PMF.uniformOfFintype (OPRFOReply G Out) r).toReal *
        (if r.groupElem = 0 then (1 : ℝ) else 0) := by
    rw [Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun r _ => congrArg _ ?_
    by_cases h : r.groupElem = 0 <;> simp [h]
  have heq : ∑ H, (μ H).toReal * (if hashIn H a x = 0 then (1 : ℝ) else 0) =
      ∑ r : OPRFOReply G Out, (PMF.uniformOfFintype (OPRFOReply G Out) r).toReal *
        (if r.groupElem = 0 then (1 : ℝ) else 0) := by
    rw [← hlhs, hbind, hrhs]
  rw [heq]
  have hcard : Fintype.card (OPRFOReply G Out) = Fintype.card G * Fintype.card Out := by
    rw [Fintype.card_congr (OPRFOReply.equivProd G Out), Fintype.card_prod]
  have hsum : ∑ r : OPRFOReply G Out, (if r.groupElem = 0 then (1 : ℝ) else 0) =
      (Fintype.card Out : ℝ) := by
    rw [Fintype.sum_equiv (OPRFOReply.equivProd G Out)
      (fun r : OPRFOReply G Out => if r.groupElem = 0 then (1 : ℝ) else 0)
      (fun p : G × Out => if p.1 = 0 then (1 : ℝ) else 0) (fun _ => rfl),
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : G)] <;> simp
  have hOut : (Fintype.card Out : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Out)
  simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum, hsum, hcard,
    Nat.cast_mul, mul_inv]
  field_simp [hOut]

/-- **Unconditional Random-Oracle-Averaged Single-Session Blindness.** Averaged over a uniform
random oracle `H`, even a malicious server given the entire oracle table `H` has distinguishing
advantage at most `2 / |G|` between any two inputs `x0, x1 : X` (with no `hashIn != 0`
precondition). -/
public theorem advantage_roSingleSessionBlindness_le {g : G}
    (hg : Function.Surjective fun k : F => k • g) (a : Salt) (x₀ x₁ : X)
    (D : (SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) → G → ProbComp Bool) :
    let μ := uniformOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out)
    (Game.advantage
      (μ.bind fun H => (threshOPRFBlindView (F := F) H a x₀).bind fun M => ProbComp.eval (D H M))
      (μ.bind fun H => (threshOPRFBlindView (F := F) H a x₁).bind fun M => ProbComp.eval (D H M)) :
      ℝ) ≤ 2 / (Fintype.card G : ℝ) := by
  classical
  intro μ
  have hpt (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) :
      (Game.advantage
        ((threshOPRFBlindView (F := F) H a x₀).bind fun M => ProbComp.eval (D H M))
        ((threshOPRFBlindView (F := F) H a x₁).bind fun M => ProbComp.eval (D H M)) : ℝ) ≤
      (if hashIn H a x₀ = 0 then (1 : ℝ) else 0) + (if hashIn H a x₁ = 0 then (1 : ℝ) else 0) := by
    by_cases h0 : hashIn H a x₀ = 0
    · have hnn : (0 : ℝ) ≤ if hashIn H a x₁ = 0 then 1 else 0 := by split_ifs <;> norm_num
      simp only [h0, ↓reduceIte]
      exact le_trans (NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)) (by linarith)
    · by_cases h1 : hashIn H a x₁ = 0
      · simp only [h0, h1, ↓reduceIte, zero_add]
        exact NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)
      · rw [advantage_singleSessionBlindness_eq_zero hg H a h0 h1 (D H)]
        simp [h0, h1]
  have hmix := Game.coe_advantage_bind_le_tsum μ
    (fun H => (threshOPRFBlindView (F := F) H a x₀).bind fun M => ProbComp.eval (D H M))
    (fun H => (threshOPRFBlindView (F := F) H a x₁).bind fun M => ProbComp.eval (D H M))
  rw [tsum_fintype] at hmix
  have hreal :
      (Game.advantage
        (μ.bind fun H =>
          (threshOPRFBlindView (F := F) H a x₀).bind fun M => ProbComp.eval (D H M))
        (μ.bind fun H =>
          (threshOPRFBlindView (F := F) H a x₁).bind fun M => ProbComp.eval (D H M)) :
        ℝ) ≤
      ∑ H, (μ H).toReal * (Game.advantage
        ((threshOPRFBlindView (F := F) H a x₀).bind fun M => ProbComp.eval (D H M))
        ((threshOPRFBlindView (F := F) H a x₁).bind fun M => ProbComp.eval (D H M)) : ℝ) := by
    have hfin : ∑ H, μ H * (Game.advantage
        ((threshOPRFBlindView (F := F) H a x₀).bind fun M => ProbComp.eval (D H M))
        ((threshOPRFBlindView (F := F) H a x₁).bind fun M => ProbComp.eval (D H M)) :
          ENNReal) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun H _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.coe_ne_top
    have hle := ENNReal.toReal_mono hfin hmix
    rw [ENNReal.coe_toReal, ENNReal.toReal_sum fun H _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.coe_ne_top] at hle
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using hle
  refine hreal.trans ?_
  calc ∑ H, (μ H).toReal * (Game.advantage _ _ : ℝ)
      ≤ ∑ H, (μ H).toReal *
          ((if hashIn H a x₀ = 0 then (1 : ℝ) else 0) +
            (if hashIn H a x₁ = 0 then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hpt H) ENNReal.toReal_nonneg
    _ = (∑ H, (μ H).toReal * (if hashIn H a x₀ = 0 then (1 : ℝ) else 0)) +
          (∑ H, (μ H).toReal * (if hashIn H a x₁ = 0 then (1 : ℝ) else 0)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ = 1 / (Fintype.card G : ℝ) + 1 / (Fintype.card G : ℝ) := by
        rw [prob_uniformOracle_hashIn_eq_zero a x₀, prob_uniformOracle_hashIn_eq_zero a x₁]
    _ = 2 / (Fintype.card G : ℝ) := by ring

end ROBlindness

/-! ### Nonzero-Hash Necessity Boundary Witness -/

/-- Boundary witness: when `hashIn H a x = 0`, every blinding factor `rho : F*` maps `x` to the
identity element `0` (so fixed-`H` exact blindness genuinely requires `hashIn H a x != 0`). -/
private example :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let H : SaltedThreshOPRFDomain Unit Bool (ZMod 5) → OPRFOReply (ZMod 5) Bool :=
      fun d => match d.2 with
        | .hashIn false => ⟨0, false⟩
        | .hashIn true => ⟨1, false⟩
        | .hashOut _ _ => ⟨0, false⟩
    (∀ ρ : (ZMod 5)ˣ, threshOPRFBlind H () false ρ = 0) ∧
      (∀ ρ : (ZMod 5)ˣ, threshOPRFBlind H () true ρ ≠ 0) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro H
  refine ⟨fun ρ => by simp [threshOPRFBlind, hashIn, H], fun ρ => ?_⟩
  simp [threshOPRFBlind, hashIn, H, ρ.ne_zero]

/-- Negative witness: without `hashIn H a x != 0`, a malicious server distinguishes the two
session orders in `threshOPRFBlindnessGame` with exact advantage `1`. -/
private example :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 5) (by decide) (by decide)
    let H : SaltedThreshOPRFDomain Unit Bool (ZMod 5) → OPRFOReply (ZMod 5) Bool :=
      fun d => match d.2 with
        | .hashIn false => ⟨0, false⟩
        | .hashIn true => ⟨1, false⟩
        | .hashOut _ _ => ⟨0, false⟩
    let servers : ZMod 5 × ZMod 5 → PMF (TwoSessionServerReply (Fin 3) (ZMod 5) Bool) :=
      fun (M₀, _) => PMF.pure
        ⟨decide (M₀ ≠ 0), ∅, fun i => absurd i.property (Finset.notMem_empty _),
          ∅, fun i => absurd i.property (Finset.notMem_empty _)⟩
    let D : Bool → Option (Bool × Bool) → PMF Bool := fun st _ => PMF.pure st
    Game.advantage (threshOPRFBlindnessGame params (1 : ZMod 5) (fun _ => 0) H () false true
        servers D false)
      (threshOPRFBlindnessGame params (1 : ZMod 5) (fun _ => 0) H () false true
        servers D true) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro params H servers D
  have hfalse : threshOPRFBlindnessGame params (1 : ZMod 5) (fun _ => 0) H () false true
      servers D false = PMF.pure false := by
    simp [threshOPRFBlindnessGame, threshOPRFBlind, hashIn, H, servers, D]
  have htrue : threshOPRFBlindnessGame params (1 : ZMod 5) (fun _ => 0) H () false true
      servers D true = PMF.pure true := by
    simp only [threshOPRFBlindnessGame, threshOPRFBlind, hashIn, H, servers, D, ↓reduceIte,
      smul_eq_mul, mul_one, PMF.pure_bind]
    have hcongr : (fun p : (ZMod 5)ˣ × (ZMod 5)ˣ => PMF.pure (decide ((p.1 : ZMod 5) ≠ 0))) =
        fun _ => PMF.pure true :=
      funext fun p => by simp [p.1.ne_zero]
    rw [hcongr, PMF.bind_const]
  rw [hfalse, htrue]
  simp [Game.advantage, Game.succProbability]

end Cslib.Crypto.AIROM.SaltedThresholdOPRF
