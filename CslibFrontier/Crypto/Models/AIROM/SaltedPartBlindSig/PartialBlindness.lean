/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.Defs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Abel

/-!
# Information-Theoretic Partial Blindness and Distinct-Info Refutation

This module proves exact, unconditional partial blindness for the salted random-oracle partially
blind signature scheme defined in `CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.Defs`:

1. **Single-session uniform blinding (`saltedPbsBlindDist_eq_uniform`):** for every `(pk, a, info,
   m, H)`, blinding under a uniform `r <- $t G` produces the exact uniform distribution on `G`,
   completely independent of `m`, `info`, `a`, and `H`.
2. **Concurrent two-session malicious-signer partial blindness
   (`saltedPbsTwoSessionView_eq_of_eq_info`, `advantage_saltedPbsTwoSessionGame_eq_zero`,
   `advantage_saltedPbsPartialBlindnessGame_eq_zero`):** against an arbitrary computationally
   unbounded stateful malicious signer receiving `(info0, u0)` and `(info1, u1)` and emitting
   arbitrary `(st, s0', s1')` (with the standard both-must-verify `Option` guard returning
   canonical-order `(sig_m0, sig_m1)`), whenever `info0 = info1`, swapping `(m0, m1)` induces the
   exact same view distribution (`0` distinguishing advantage) pointwise for every oracle `H` and
   in the `AI-ROM` for arbitrary `S`-bit preprocessing advice. Because this is a 2-move
   (non-interactive blind request -> blind signature) protocol where the user's messages `(u0, u1)`
   do not depend on `(s0', s1')`, any adaptive sequential malicious signer (in either session
   order) is strictly subsumed by the concurrent joint function
   `signer : (Info x G) -> (Info x G) -> PMF (St x G x G)`.
3. **Distinct-info boundary refutation (`advantage_saltedPbsTwoSessionGame_diffInfo_eq_one`,
   `advantage_saltedPbsPartialBlindnessGame_diffInfo_eq_one`):** whenever `info0 != info1`, an
   honest signer and a deterministic 0-query distinguisher checking `sig0.info = info0` achieve
   exact distinguishing advantage `1`, certifying that equal common info is strictly necessary.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsBlindDist`: single-session blinded element law.
* `Cslib.Crypto.AIROM.SaltedPartBlindSig.SaltedPBSBlindnessView`: full two-session view record.
* `Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsTwoSessionView`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsTwoSessionGame`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsPartialBlindnessGame`: two-session partial
  blindness views and games (fixed-oracle and `AI-ROM`).

## Main results

* `Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsBlindDist_eq_uniform`: single-session uniform
  blinding.
* `Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsTwoSessionView_eq_of_eq_info`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.advantage_saltedPbsTwoSessionGame_eq_zero`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.advantage_saltedPbsPartialBlindnessGame_eq_zero`: exact
  `0`-advantage partial blindness for equal `info`.
* `Cslib.Crypto.AIROM.SaltedPartBlindSig.advantage_saltedPbsTwoSessionGame_diffInfo_eq_one`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.advantage_saltedPbsPartialBlindnessGame_diffInfo_eq_one`:
  exact advantage-`1` boundary refutation when `info0 != info1`.
-/

namespace Cslib.Crypto.AIROM.SaltedPartBlindSig

open Cslib.Probability
open scoped NNReal

/-! ### Single-Session Uniform Blinding -/

/-- Distribution of the blinded element `H <a, info, m> + f pk info r` for uniform `r <- $t G`. -/
@[expose] public noncomputable def saltedPbsBlindDist {PK Salt Info M G : Type}
    [AddCommGroup G] [Fintype G]
    (f : PK → Info → (G ≃+ G)) (H : SaltedPBSDomain Salt Info M → G)
    (pk : PK) (a : Salt) (info : Info) (m : M) : PMF G :=
  (PMF.uniformOfFintype G).map fun r =>
    saltedPbsBlind (fun p i x => f p i x) H pk a info m r

/-- **Single-Session Uniform Blinding.** For every `(pk, a, info, m, H)`, the blinded element is
distributed uniformly on `G`, completely independent of `m`. -/
public theorem saltedPbsBlindDist_eq_uniform {PK Salt Info M G : Type}
    [AddCommGroup G] [Fintype G]
    (f : PK → Info → (G ≃+ G)) (H : SaltedPBSDomain Salt Info M → G)
    (pk : PK) (a : Salt) (info : Info) (m : M) :
    saltedPbsBlindDist f H pk a info m = PMF.uniformOfFintype G := by
  let e : G ≃ G := (f pk info).toEquiv.trans (Equiv.addLeft (H ⟨a, info, m⟩))
  have hfn : (fun r => saltedPbsBlind (fun p i x => f p i x) H pk a info m r) = e := by
    funext r
    rfl
  rw [saltedPbsBlindDist, hfn]
  exact Probability.PMF.uniformOfFintype_map_equiv e

/-! ### Two-Session Malicious-Signer Partial Blindness -/

/-- Distinguisher view in the concurrent two-session partial-blindness experiment: both session
tags and blinded elements, the signer's final state, and canonical-order `(sig_m0, sig_m1)` if
both sessions produced valid signatures (otherwise `none`). -/
@[ext] public structure SaltedPBSBlindnessView (Salt Info G St : Type) where
  /-- Common info tag of session 0. -/
  info₀ : Info
  /-- Blinded element sent in session 0. -/
  blinded₀ : G
  /-- Common info tag of session 1. -/
  info₁ : Info
  /-- Blinded element sent in session 1. -/
  blinded₁ : G
  /-- Signer's final private state. -/
  state : St
  /-- Canonical-order `(sig_m0, sig_m1)` when both sessions verify, else `none`. -/
  sigs : Option (SaltedPBSSig Salt Info G × SaltedPBSSig Salt Info G)
  deriving DecidableEq

/-- Assemble the canonical-order two-session view from session blinded elements `(u0, u1)`,
blinding factors `(r0, r1)`, signer output `(st, s0', s1')`, and challenge bit `side`. -/
@[expose] public def saltedPbsAssembleView {PK Salt Info M G St : Type}
    [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq G]
    (fwd : PK → Info → G → G) (H : SaltedPBSDomain Salt Info M → G)
    (pk : PK) (a : Salt) (info₀ info₁ : Info) (m₀ m₁ : M) (side : Bool)
    (u₀ u₁ r₀ r₁ : G) (out : St × G × G) : SaltedPBSBlindnessView Salt Info G St :=
  let (st, s₀', s₁') := out
  let sigA := saltedPbsUnblind a info₀ s₀' r₀
  let sigB := saltedPbsUnblind a info₁ s₁' r₁
  let ok :=
    if side then
      saltedPbsVerify fwd H pk a info₀ m₁ sigA && saltedPbsVerify fwd H pk a info₁ m₀ sigB
    else
      saltedPbsVerify fwd H pk a info₀ m₀ sigA && saltedPbsVerify fwd H pk a info₁ m₁ sigB
  let sigs := if ok then some (if side then (sigB, sigA) else (sigA, sigB)) else none
  ⟨info₀, u₀, info₁, u₁, st, sigs⟩

/-- Concurrent two-session partial-blindness view distribution against an arbitrary stateful
malicious signer `signer : (Info x G) -> (Info x G) -> PMF (St x G x G)`. Since the blinding
protocol is 2-move (user blinded messages `(u0, u1)` do not depend on signer replies `(s0', s1')`),
this concurrent formulation strictly subsumes adaptive sequential malicious signers in either
session order. -/
@[expose] public noncomputable def saltedPbsTwoSessionView {PK Salt Info M G St : Type}
    [AddCommGroup G] [Fintype G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq G]
    (f : PK → Info → (G ≃+ G)) (H : SaltedPBSDomain Salt Info M → G)
    (pk : PK) (a : Salt) (info₀ info₁ : Info) (m₀ m₁ : M)
    (signer : (Info × G) → (Info × G) → PMF (St × G × G)) (side : Bool) :
    PMF (SaltedPBSBlindnessView Salt Info G St) :=
  (PMF.uniformOfFintype (G × G)).bind fun r =>
    let u₀ := saltedPbsBlind (fun p i x => f p i x) H pk a info₀ (if side then m₁ else m₀) r.1
    let u₁ := saltedPbsBlind (fun p i x => f p i x) H pk a info₁ (if side then m₀ else m₁) r.2
    (signer (info₀, u₀) (info₁, u₁)).map
      (saltedPbsAssembleView (fun p i x => f p i x) H pk a info₀ info₁ m₀ m₁ side u₀ u₁ r.1 r.2)

/-- Two-session partial-blindness game for fixed `(H, pk, a)` and distinguisher `D`. -/
@[expose] public noncomputable def saltedPbsTwoSessionGame {PK Salt Info M G St : Type}
    [AddCommGroup G] [Fintype G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq G]
    (f : PK → Info → (G ≃+ G)) (H : SaltedPBSDomain Salt Info M → G)
    (pk : PK) (a : Salt) (info₀ info₁ : Info) (m₀ m₁ : M)
    (signer : (Info × G) → (Info × G) → PMF (St × G × G))
    (D : SaltedPBSBlindnessView Salt Info G St → PMF Bool) (side : Bool) : Game :=
  (saltedPbsTwoSessionView f H pk a info₀ info₁ m₀ m₁ signer side).bind D

/-- `AI-ROM` partial-blindness game: samples uniform `H`, `pk`, and `a`, computes arbitrary `S`-bit
offline preprocessing advice `preprocess H`, runs the advice- and oracle-dependent malicious
signer `signer H sigma pk a`, and feeds the resulting view to `D H sigma pk a`. -/
@[expose] public noncomputable def saltedPbsPartialBlindnessGame {PK Salt Info M G St : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : ℕ} (f : PK → Info → (G ≃+ G)) (info₀ info₁ : Info) (m₀ m₁ : M)
    (preprocess : (SaltedPBSDomain Salt Info M → G) → BitString S)
    (signer : (SaltedPBSDomain Salt Info M → G) → BitString S → PK → Salt →
      (Info × G) → (Info × G) → PMF (St × G × G))
    (D : (SaltedPBSDomain Salt Info M → G) → BitString S → PK → Salt →
      SaltedPBSBlindnessView Salt Info G St → PMF Bool)
    (side : Bool) : Game :=
  (uniformOracle (SaltedPBSDomain Salt Info M) G).bind fun H =>
    (PMF.uniformOfFintype PK).bind fun pk =>
      (PMF.uniformOfFintype Salt).bind fun a =>
        saltedPbsTwoSessionGame f H pk a info₀ info₁ m₀ m₁
          (signer H (preprocess H) pk a) (D H (preprocess H) pk a) side

private theorem verify_unblind_iff_fwd_eq {PK Salt Info M G : Type}
    [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq G]
    (f : PK → Info → (G ≃+ G)) (H : SaltedPBSDomain Salt Info M → G)
    (pk : PK) (a : Salt) (info : Info) (m : M) (s' r : G) :
    saltedPbsVerify (fun p i x => f p i x) H pk a info m (saltedPbsUnblind a info s' r) = true ↔
      f pk info s' = saltedPbsBlind (fun p i x => f p i x) H pk a info m r := by
  simp only [saltedPbsVerify, saltedPbsSigMatches, saltedPbsUnblind, saltedPbsBlind,
    decide_eq_true_eq, true_and, map_sub, sub_eq_iff_eq_add]

private theorem assembleView_eq_of_eq_info {PK Salt Info M G St : Type}
    [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq G]
    (f : PK → Info → (G ≃+ G)) (H : SaltedPBSDomain Salt Info M → G)
    (pk : PK) (a : Salt) (info : Info) (m₀ m₁ : M) (r₀ r₁ : G) (out : St × G × G) :
    let δ : G := (f pk info).symm (H ⟨a, info, m₀⟩ - H ⟨a, info, m₁⟩)
    let u₀ := saltedPbsBlind (fun p i x => f p i x) H pk a info m₀ r₀
    let u₁ := saltedPbsBlind (fun p i x => f p i x) H pk a info m₁ r₁
    saltedPbsAssembleView (fun p i x => f p i x) H pk a info info m₀ m₁ false u₀ u₁ r₀ r₁ out =
      saltedPbsAssembleView (fun p i x => f p i x) H pk a info info m₀ m₁ true u₀ u₁
        (r₀ + δ) (r₁ - δ) out := by
  rcases out with ⟨st, s₀', s₁'⟩
  dsimp only [saltedPbsAssembleView]
  have hu₀ : saltedPbsBlind (fun p i x => f p i x) H pk a info m₁
      (r₀ + (f pk info).symm (H ⟨a, info, m₀⟩ - H ⟨a, info, m₁⟩)) =
      saltedPbsBlind (fun p i x => f p i x) H pk a info m₀ r₀ := by
    simp only [saltedPbsBlind, map_add, AddEquiv.apply_symm_apply]
    abel
  have hu₁ : saltedPbsBlind (fun p i x => f p i x) H pk a info m₀
      (r₁ - (f pk info).symm (H ⟨a, info, m₀⟩ - H ⟨a, info, m₁⟩)) =
      saltedPbsBlind (fun p i x => f p i x) H pk a info m₁ r₁ := by
    simp only [saltedPbsBlind, map_sub, AddEquiv.apply_symm_apply]
    abel
  have hok₀ : saltedPbsVerify (fun p i x => f p i x) H pk a info m₀
      (saltedPbsUnblind a info s₀' r₀) =
      saltedPbsVerify (fun p i x => f p i x) H pk a info m₁
        (saltedPbsUnblind a info s₀'
          (r₀ + (f pk info).symm (H ⟨a, info, m₀⟩ - H ⟨a, info, m₁⟩))) := by
    apply Bool.eq_iff_iff.mpr
    rw [verify_unblind_iff_fwd_eq, verify_unblind_iff_fwd_eq, hu₀]
  have hok₁ : saltedPbsVerify (fun p i x => f p i x) H pk a info m₁
      (saltedPbsUnblind a info s₁' r₁) =
      saltedPbsVerify (fun p i x => f p i x) H pk a info m₀
        (saltedPbsUnblind a info s₁'
          (r₁ - (f pk info).symm (H ⟨a, info, m₀⟩ - H ⟨a, info, m₁⟩))) := by
    apply Bool.eq_iff_iff.mpr
    rw [verify_unblind_iff_fwd_eq, verify_unblind_iff_fwd_eq, hu₁]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← hok₀, ← hok₁]
  split_ifs with hboth
  · obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp hboth
    have hsA := saltedPbsVerify_unique f H pk a info m₀ h0
    have hsB := saltedPbsVerify_unique f H pk a info m₁ h1
    have hsA' := saltedPbsVerify_unique f H pk a info m₁ (hok₀ ▸ h0)
    have hsB' := saltedPbsVerify_unique f H pk a info m₀ (hok₁ ▸ h1)
    rw [hsA, hsB, hsA', hsB']
  · rfl

/-- **Exact Concurrent Two-Session Partial Blindness (Equal `info`).** Whenever both sessions share
the same common info tag `info`, swapping `(m0, m1)` leaves the joint view-and-output distribution
identical against any computationally unbounded stateful malicious signer. -/
public theorem saltedPbsTwoSessionView_eq_of_eq_info {PK Salt Info M G St : Type}
    [AddCommGroup G] [Fintype G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq G]
    (f : PK → Info → (G ≃+ G)) (H : SaltedPBSDomain Salt Info M → G)
    (pk : PK) (a : Salt) (info : Info) (m₀ m₁ : M)
    (signer : (Info × G) → (Info × G) → PMF (St × G × G)) :
    saltedPbsTwoSessionView f H pk a info info m₀ m₁ signer false =
      saltedPbsTwoSessionView f H pk a info info m₀ m₁ signer true := by
  let δ : G := (f pk info).symm (H ⟨a, info, m₀⟩ - H ⟨a, info, m₁⟩)
  let e : G × G ≃ G × G :=
    { toFun := fun r => (r.1 + δ, r.2 - δ)
      invFun := fun r => (r.1 - δ, r.2 + δ)
      left_inv := fun ⟨r₀, r₁⟩ => by simp
      right_inv := fun ⟨r₀, r₁⟩ => by simp }
  unfold saltedPbsTwoSessionView
  rw [← Probability.PMF.uniformOfFintype_bind_equiv e.symm]
  refine congrArg (PMF.bind _) (funext fun ⟨r₀, r₁⟩ => ?_)
  have hu₀' : saltedPbsBlind (fun p i x => f p i x) H pk a info m₀ (r₀ - δ) =
      saltedPbsBlind (fun p i x => f p i x) H pk a info m₁ r₀ := by
    simp only [saltedPbsBlind, δ, map_sub, AddEquiv.apply_symm_apply]
    abel
  have hu₁' : saltedPbsBlind (fun p i x => f p i x) H pk a info m₁ (r₁ + δ) =
      saltedPbsBlind (fun p i x => f p i x) H pk a info m₀ r₁ := by
    simp only [saltedPbsBlind, δ, map_add, AddEquiv.apply_symm_apply]
    abel
  simp only [Bool.false_eq_true, ↓reduceIte, e, Equiv.coe_fn_symm_mk, hu₀', hu₁']
  exact congrArg (fun g => PMF.map g _) (funext fun out => by
    have h := assembleView_eq_of_eq_info f H pk a info m₀ m₁ (r₀ - δ) (r₁ + δ) out
    simpa only [δ, sub_add_cancel, add_sub_cancel_right, hu₀', hu₁'] using h)

/-- **Zero Advantage for Fixed-Oracle Two-Session Partial Blindness (Equal `info`).** -/
public theorem advantage_saltedPbsTwoSessionGame_eq_zero {PK Salt Info M G St : Type}
    [AddCommGroup G] [Fintype G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq G]
    (f : PK → Info → (G ≃+ G)) (H : SaltedPBSDomain Salt Info M → G)
    (pk : PK) (a : Salt) (info : Info) (m₀ m₁ : M)
    (signer : (Info × G) → (Info × G) → PMF (St × G × G))
    (D : SaltedPBSBlindnessView Salt Info G St → PMF Bool) :
    Game.advantage (saltedPbsTwoSessionGame f H pk a info info m₀ m₁ signer D false)
      (saltedPbsTwoSessionGame f H pk a info info m₀ m₁ signer D true) = 0 := by
  unfold saltedPbsTwoSessionGame
  rw [saltedPbsTwoSessionView_eq_of_eq_info, Game.advantage_self]

/-- **Zero Advantage for `AI-ROM` Partial Blindness (Equal `info`).** Even with arbitrary `S`-bit
offline preprocessing of the random oracle `H`, swapping equal-`info` messages has exact
distinguishing advantage `0`. -/
public theorem advantage_saltedPbsPartialBlindnessGame_eq_zero {PK Salt Info M G St : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : ℕ} (f : PK → Info → (G ≃+ G)) (info : Info) (m₀ m₁ : M)
    (preprocess : (SaltedPBSDomain Salt Info M → G) → BitString S)
    (signer : (SaltedPBSDomain Salt Info M → G) → BitString S → PK → Salt →
      (Info × G) → (Info × G) → PMF (St × G × G))
    (D : (SaltedPBSDomain Salt Info M → G) → BitString S → PK → Salt →
      SaltedPBSBlindnessView Salt Info G St → PMF Bool) :
    Game.advantage
      (saltedPbsPartialBlindnessGame f info info m₀ m₁ preprocess signer D false)
      (saltedPbsPartialBlindnessGame f info info m₀ m₁ preprocess signer D true) = 0 := by
  have heq : saltedPbsPartialBlindnessGame f info info m₀ m₁ preprocess signer D false =
      saltedPbsPartialBlindnessGame f info info m₀ m₁ preprocess signer D true := by
    unfold saltedPbsPartialBlindnessGame saltedPbsTwoSessionGame
    refine congrArg (PMF.bind _) (funext fun H =>
      congrArg (PMF.bind _) (funext fun pk =>
        congrArg (PMF.bind _) (funext fun a => ?_)))
    rw [saltedPbsTwoSessionView_eq_of_eq_info]
  rw [heq, Game.advantage_self]

/-! ### Distinct-Info Boundary Refutation -/

/-- Honest two-session blind signer used to witness distinct-info distinguishability. -/
@[expose] public noncomputable def honestTwoSessionSigner {PK Info G : Type} [AddCommGroup G]
    (f : PK → Info → (G ≃+ G)) (pk : PK) : (Info × G) → (Info × G) → PMF (Unit × G × G) :=
  fun s₀ s₁ => PMF.pure ((), saltedPbsBlindSign f pk s₀.1 s₀.2, saltedPbsBlindSign f pk s₁.1 s₁.2)

/-- Deterministic distinguisher checking whether `sig_m0` carries tag `info0`. -/
@[expose] public noncomputable def diffInfoDistinguisher {Salt Info G St : Type} [DecidableEq Info]
    (info₀ : Info) (v : SaltedPBSBlindnessView Salt Info G St) : PMF Bool :=
  PMF.pure <|
    match v.sigs with
    | some (sig₀, _) => decide (sig₀.info = info₀)
    | none => false

private theorem twoSessionGame_honest_diffInfo {PK Salt Info M G : Type}
    [AddCommGroup G] [Fintype G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq G]
    (f : PK → Info → (G ≃+ G)) (H : SaltedPBSDomain Salt Info M → G)
    (pk : PK) (a : Salt) {info₀ info₁ : Info} (hne : info₀ ≠ info₁) (m₀ m₁ : M) (side : Bool) :
    saltedPbsTwoSessionGame f H pk a info₀ info₁ m₀ m₁ (honestTwoSessionSigner f pk)
      (diffInfoDistinguisher info₀) side = PMF.pure (!side) := by
  unfold saltedPbsTwoSessionGame saltedPbsTwoSessionView honestTwoSessionSigner
  rw [PMF.bind_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (!side)) fun r _ => ?_).trans
    (PMF.bind_const _ _)
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_map, PMF.pure_bind,
      saltedPbsAssembleView, saltedPbsVerify_unblind_blindSign_blind, Bool.and_self,
      diffInfoDistinguisher, Bool.not_false]
    simp [saltedPbsUnblind]
  · simp only [↓reduceIte, PMF.pure_map, PMF.pure_bind, saltedPbsAssembleView,
      saltedPbsVerify_unblind_blindSign_blind, Bool.and_self, diffInfoDistinguisher,
      Bool.not_true]
    simp [saltedPbsUnblind, Ne.symm hne]

/-- **Distinct-Info Boundary Refutation (Fixed Oracle).** Whenever `info0 != info1`, partial
blindness fails with exact advantage `1`: `diffInfoDistinguisher info0` separates `false` from
`true` against the honest signer. -/
public theorem advantage_saltedPbsTwoSessionGame_diffInfo_eq_one {PK Salt Info M G : Type}
    [AddCommGroup G] [Fintype G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq G]
    (f : PK → Info → (G ≃+ G)) (H : SaltedPBSDomain Salt Info M → G)
    (pk : PK) (a : Salt) {info₀ info₁ : Info} (hne : info₀ ≠ info₁) (m₀ m₁ : M) :
    Game.advantage
      (saltedPbsTwoSessionGame f H pk a info₀ info₁ m₀ m₁ (honestTwoSessionSigner f pk)
        (diffInfoDistinguisher info₀) false)
      (saltedPbsTwoSessionGame f H pk a info₀ info₁ m₀ m₁ (honestTwoSessionSigner f pk)
        (diffInfoDistinguisher info₀) true) = 1 := by
  rw [twoSessionGame_honest_diffInfo f H pk a hne m₀ m₁ false,
    twoSessionGame_honest_diffInfo f H pk a hne m₀ m₁ true]
  simp [Game.advantage, Game.succProbability]

/-- **Distinct-Info Boundary Refutation (`AI-ROM`).** Whenever `info0 != info1`, `AI-ROM` partial
blindness fails with exact advantage `1`, even with `S = 0` advice bits. -/
public theorem advantage_saltedPbsPartialBlindnessGame_diffInfo_eq_one {PK Salt Info M G : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : PK → Info → (G ≃+ G)) {info₀ info₁ : Info} (hne : info₀ ≠ info₁) (m₀ m₁ : M) :
    Game.advantage
      (saltedPbsPartialBlindnessGame (Salt := Salt) (S := 0) f info₀ info₁ m₀ m₁ (fun _ _ => false)
        (fun _ _ pk _ => honestTwoSessionSigner f pk)
        (fun _ _ _ _ => diffInfoDistinguisher info₀) false)
      (saltedPbsPartialBlindnessGame (Salt := Salt) (S := 0) f info₀ info₁ m₀ m₁ (fun _ _ => false)
        (fun _ _ pk _ => honestTwoSessionSigner f pk)
        (fun _ _ _ _ => diffInfoDistinguisher info₀) true) = 1 := by
  unfold saltedPbsPartialBlindnessGame
  have hstep (H : SaltedPBSDomain Salt Info M → G) (pk : PK) (a : Salt) (side : Bool) :
      saltedPbsTwoSessionGame f H pk a info₀ info₁ m₀ m₁ (honestTwoSessionSigner f pk)
        (diffInfoDistinguisher info₀) side = PMF.pure (!side) :=
    twoSessionGame_honest_diffInfo f H pk a hne m₀ m₁ side
  simp_rw [hstep, PMF.bind_const]
  simp [Game.advantage, Game.succProbability]

end Cslib.Crypto.AIROM.SaltedPartBlindSig
