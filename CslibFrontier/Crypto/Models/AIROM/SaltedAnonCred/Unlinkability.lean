/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Defs
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Algebra.Field.ZMod -- shake: keep

/-!
# Perfect Multi-Presentation User Unlinkability for Salted Anonymous Credentials

Information-theoretic multi-presentation unlinkability / anonymity of `SaltedAnonCred` against
unbounded adaptive adversaries, even when the adversary acts as a corrupt issuer holding the
full issuer secret key `sk = (skX, skY)` and both distinct issued credentials `cred0, cred1`
(on distinct user secrets `u0 != u1`).

For every fixed random-oracle table `H`, issuer secret key `sk`, salt `a`, attribute `attr`,
context `ctx`, and user secrets `u0, u1`, an explicit bijection on `ShowCoins F` maps every
presentation of `anonCredIssue H sk a attr u0` to the identical presentation of
`anonCredIssue H sk a attr u1` (`eval_anonCredShowProg_eq`). By induction over `k` adaptive
presentation rounds, the two worlds `b = false` and `b = true` induce the exact same distribution
for every `H`, yielding exact distinguishing advantage `0` in `BF-ROM`, `AI-ROM`, and `S = 0`
pure-ROM (`bfrom_anonCredUnlink_advantage_eq_zero`, `airom_anonCredUnlink_advantage_eq_zero`,
`rom_anonCredUnlink_advantage_eq_zero`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedAnonCred.anonCredShowProg`: single-presentation distribution as a
  `ProbComp`.
* `Cslib.Crypto.AIROM.SaltedAnonCred.AnonCredUnlinkChallenge`, `.AnonCredUnlinkAction`,
  `.AnonCredUnlinkOnline`, `.AnonCredUnlinkAdversary`: adaptive `k`-presentation unlinkability
  adversary interfaces.
* `Cslib.Crypto.AIROM.SaltedAnonCred.anonCredUnlinkLoop`, `.anonCredUnlinkExp`,
  `.anonCredUnlinkGame`: adaptive `k`-presentation unlinkability experiment and `AI-ROM` game.

## Main results

* `Cslib.Crypto.AIROM.SaltedAnonCred.eval_anonCredShowProg_eq`: single-presentation perfect
  unlinkability for every fixed oracle `H`.
* `Cslib.Crypto.AIROM.SaltedAnonCred.isQueryBounded_anonCredUnlinkExp`: experiment query bound.
* `Cslib.Crypto.AIROM.SaltedAnonCred.bfrom_anonCredUnlink_false_eq_true`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.bfrom_anonCredUnlink_advantage_eq_zero`: exact zero
  `BF-ROM` multi-presentation unlinkability advantage.
* `Cslib.Crypto.AIROM.SaltedAnonCred.airom_anonCredUnlink_false_eq_true`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.airom_anonCredUnlink_advantage_eq_zero`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.rom_anonCredUnlink_advantage_eq_zero`: exact zero `AI-ROM`
  and pure-ROM multi-presentation unlinkability advantage.
-/

namespace Cslib.Crypto.AIROM.SaltedAnonCred

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Single-Presentation Perfect Unlinkability -/

section SingleShow

variable {F G₀ G₁ Gₜ Salt Attr Ctx : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Single-presentation sampling program: draws uniform `coins <- $t ShowCoins F` and outputs
`anonCredShow`. -/
@[expose] public noncomputable def anonCredShowProg
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (pk : IssuerPK G₁)
    (H : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (a : Salt) (attr : Attr) (ctx : Ctx) (cred : AnonCred F G₀) :
    ProbComp (ShowProof G₀ Gₜ F) := do
  let coins ← $ᵗ (ShowCoins F)
  return anonCredShow pair g₁ pk H a attr ctx cred coins

private def shiftCoins
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (sk : IssuerSK F)
    (H : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (a : Salt) (attr : Attr) (ctx : Ctx) (u₀ u₁ : F) (coins : ShowCoins F) : ShowCoins F :=
  let h := (H (a, .issue attr)).elem.val
  let sig1 := (coins.blind : F) • h
  let sig2 := (coins.blind : F) • ((anonCredIssue H sk a attr u₀).elem + coins.shift • h)
  let commit1 := coins.randR • h
  let commit2 := coins.randU • pair sig1 (sk.pkOf g₁).pkY + coins.randT • pair sig1 g₁
  let c := (H (a, .showChal ⟨attr, ctx, sig1, sig2, commit1, commit2⟩)).chal
  let du := u₀ - u₁
  ⟨coins.blind, coins.shift + du * sk.skY, coins.randR,
    coins.randU + c * du, coins.randT - c * (du * sk.skY)⟩

private theorem show_shiftCoins_eq
    {F G₀ G₁ Gₜ Salt Attr Ctx : Type} [Field F]
    [AddCommGroup G₀] [Module F G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (sk : IssuerSK F)
    (H : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (a : Salt) (attr : Attr) (ctx : Ctx) (u₀ u₁ : F) (coins : ShowCoins F) :
    anonCredShow pair g₁ (sk.pkOf g₁) H a attr ctx (anonCredIssue H sk a attr u₁)
        (shiftCoins pair g₁ sk H a attr ctx u₀ u₁ coins) =
      anonCredShow pair g₁ (sk.pkOf g₁) H a attr ctx (anonCredIssue H sk a attr u₀) coins := by
  set h := (H (a, .issue attr)).elem.val
  set sig1 := (coins.blind : F) • h
  set sig2 := (coins.blind : F) • ((anonCredIssue H sk a attr u₀).elem + coins.shift • h)
  set commit1 := coins.randR • h
  set commit2 := coins.randU • pair sig1 (sk.pkOf g₁).pkY + coins.randT • pair sig1 g₁
  set c := (H (a, .showChal ⟨attr, ctx, sig1, sig2, commit1, commit2⟩)).chal
  have hsig2 : (anonCredIssue H sk a attr u₁).elem +
      (coins.shift + (u₀ - u₁) * sk.skY) • h =
      (anonCredIssue H sk a attr u₀).elem + coins.shift • h := by
    simp only [anonCredIssue]
    change ((sk.skX : F) + u₁ * sk.skY) • h + (coins.shift + (u₀ - u₁) * sk.skY) • h =
      ((sk.skX : F) + u₀ * sk.skY) • h + coins.shift • h
    rw [← add_smul, ← add_smul]
    congr 1
    ring
  have hcom2 : (coins.randU + c * (u₀ - u₁)) • pair sig1 (sk.pkOf g₁).pkY +
      (coins.randT - c * ((u₀ - u₁) * sk.skY)) • pair sig1 g₁ = commit2 := by
    simp only [commit2, IssuerSK.pkOf, map_smul, add_smul, sub_smul, mul_smul]
    abel
  unfold anonCredShow shiftCoins
  dsimp only
  change ShowProof.mk sig1 ((coins.blind : F) • ((anonCredIssue H sk a attr u₁).elem +
      (coins.shift + (u₀ - u₁) * sk.skY) • h)) commit1
      ((coins.randU + c * (u₀ - u₁)) • pair sig1 (sk.pkOf g₁).pkY +
        (coins.randT - c * ((u₀ - u₁) * sk.skY)) • pair sig1 g₁) _ _ _ = _
  rw [hsig2, hcom2]
  have hrespU : coins.randU + c * (u₀ - u₁) + c * u₁ = coins.randU + c * u₀ := by ring
  have hrespT : coins.randT - c * ((u₀ - u₁) * sk.skY) +
      c * (coins.shift + (u₀ - u₁) * sk.skY) = coins.randT + c * coins.shift := by ring
  exact congrArg₂ (ShowProof.mk sig1 sig2 commit1 commit2 (coins.randR + c * (coins.blind : F)))
    hrespU hrespT

private theorem shiftCoins_inv
    {F G₀ G₁ Gₜ Salt Attr Ctx : Type} [Field F]
    [AddCommGroup G₀] [Module F G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (sk : IssuerSK F)
    (H : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (a : Salt) (attr : Attr) (ctx : Ctx) (u₀ u₁ : F) (coins : ShowCoins F) :
    shiftCoins pair g₁ sk H a attr ctx u₁ u₀
      (shiftCoins pair g₁ sk H a attr ctx u₀ u₁ coins) = coins := by
  have hshow := show_shiftCoins_eq pair g₁ sk H a attr ctx u₀ u₁ coins
  have hcom : (anonCredShow pair g₁ (sk.pkOf g₁) H a attr ctx (anonCredIssue H sk a attr u₁)
      (shiftCoins pair g₁ sk H a attr ctx u₀ u₁ coins)).commitOf attr ctx =
      (anonCredShow pair g₁ (sk.pkOf g₁) H a attr ctx (anonCredIssue H sk a attr u₀)
        coins).commitOf attr ctx :=
    congrArg (ShowProof.commitOf attr ctx) hshow
  have hcEq : (H (a, .showChal ((anonCredShow pair g₁ (sk.pkOf g₁) H a attr ctx
      (anonCredIssue H sk a attr u₁)
      (shiftCoins pair g₁ sk H a attr ctx u₀ u₁ coins)).commitOf attr ctx))).chal =
      (H (a, .showChal ((anonCredShow pair g₁ (sk.pkOf g₁) H a attr ctx
        (anonCredIssue H sk a attr u₀) coins).commitOf attr ctx))).chal :=
    congrArg (fun inp => (H (a, .showChal inp)).chal) hcom
  set c' := shiftCoins pair g₁ sk H a attr ctx u₀ u₁ coins
  dsimp only [anonCredShow, ShowProof.commitOf] at hcEq
  conv_lhs => unfold shiftCoins
  dsimp only
  rw [hcEq]
  dsimp only [c', shiftCoins]
  cases coins with
  | mk blind shift randR randU randT =>
    dsimp only
    congr 1 <;> ring

private def showCoinsEquivUsers
    {F G₀ G₁ Gₜ Salt Attr Ctx : Type} [Field F]
    [AddCommGroup G₀] [Module F G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (sk : IssuerSK F)
    (H : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (a : Salt) (attr : Attr) (ctx : Ctx) (u₀ u₁ : F) : ShowCoins F ≃ ShowCoins F where
  toFun := shiftCoins pair g₁ sk H a attr ctx u₀ u₁
  invFun := shiftCoins pair g₁ sk H a attr ctx u₁ u₀
  left_inv := shiftCoins_inv pair g₁ sk H a attr ctx u₀ u₁
  right_inv := shiftCoins_inv pair g₁ sk H a attr ctx u₁ u₀

/-- **Single-Presentation Perfect User Unlinkability.** For every fixed oracle `H`, issuer secret
key `sk`, salt `a`, attribute `attr`, context `ctx`, and user secrets `u0, u1`, the randomized
presentation of `anonCredIssue H sk a attr u0` has the exact same distribution as that of
`anonCredIssue H sk a attr u1`. -/
public theorem eval_anonCredShowProg_eq
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (sk : IssuerSK F)
    (H : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (a : Salt) (attr : Attr) (ctx : Ctx) (u₀ u₁ : F) :
    ProbComp.eval (anonCredShowProg pair g₁ (sk.pkOf g₁) H a attr ctx
        (anonCredIssue H sk a attr u₀)) =
      ProbComp.eval (anonCredShowProg pair g₁ (sk.pkOf g₁) H a attr ctx
        (anonCredIssue H sk a attr u₁)) := by
  simp only [anonCredShowProg, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  change (PMF.uniformOfFintype (ShowCoins F)).map _ = (PMF.uniformOfFintype (ShowCoins F)).map _
  conv_rhs =>
    rw [← Probability.PMF.uniformOfFintype_map_equiv
      (showCoinsEquivUsers pair g₁ sk H a attr ctx u₀ u₁), PMF.map_comp]
  exact congrArg (PMF.map · (PMF.uniformOfFintype (ShowCoins F))) (funext fun c =>
    (show_shiftCoins_eq pair g₁ sk H a attr ctx u₀ u₁ c).symm)

end SingleShow

/-! ### Adaptive `k`-Presentation Unlinkability Experiment and `AI-ROM` Game -/

/-- Per-round input delivered to an adaptive multi-presentation unlinkability adversary (acting as
a corrupt issuer holding the full secret key `sk` and both issued credentials). -/
public structure AnonCredUnlinkChallenge (F Salt G₀ Gₜ State : Type) [Monoid F] where
  /-- Full issuer secret key `(skX, skY)` leaked to the corrupt issuer/verifier. -/
  sk : IssuerSK F
  /-- Public per-issuer salt. -/
  salt : Salt
  /-- Issued credentials `(cred0, cred1)` once chosen in round 0. -/
  creds : Option (AnonCred F G₀ × AnonCred F G₀)
  /-- Adversary state and previous presentation proof, if any. -/
  reply : Option (State × Option (ShowProof G₀ Gₜ F))

/-- Adaptive multi-presentation unlinkability adversary action. -/
public inductive AnonCredUnlinkAction (Attr Ctx F State : Type) where
  /-- Round-0 choice of attribute `attr` and two user secrets `(u0, u1)`. -/
  | choose (attr : Attr) (u₀ u₁ : F) (nextState : State)
  /-- Request a fresh presentation of the challenge user's credential on context `ctx`. -/
  | present (ctx : Ctx) (nextState : State)
  /-- Output the distinguishing bit guess. -/
  | guess (bit : Bool)

/-- Type alias for the online stage of an adaptive multi-presentation unlinkability adversary. -/
public abbrev AnonCredUnlinkOnline (F Salt Attr Ctx G₀ Gₜ State : Type) [Monoid F] [Zero G₀] :=
  AnonCredUnlinkChallenge F Salt G₀ Gₜ State →
    ProbOracleComp (fun _ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx => AnonCredOut G₀ F)
      (AnonCredUnlinkAction Attr Ctx F State)

/-- Type alias for an `S`-bit-advice `AI-ROM` unlinkability adversary. -/
public abbrev AnonCredUnlinkAdversary (F Salt Attr Ctx G₀ Gₜ State : Type)
    [Monoid F] [Zero G₀] (S : ℕ) :=
  AIROMAdversary (Salt × AnonCredQuery Attr G₀ Gₜ Ctx) (AnonCredOut G₀ F) S
    (AnonCredUnlinkChallenge F Salt G₀ Gₜ State) (AnonCredUnlinkAction Attr Ctx F State)

/-- Adaptive `r`-presentation loop for challenge user `b : Bool` holding `cred_b` on `attr`,
where the adversary already sees `sk` and `(cred0, cred1)` and adaptively chooses contexts `ctx`. -/
@[expose] public noncomputable def anonCredUnlinkLoop
    {F G₀ G₁ Gₜ Salt Attr Ctx State : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (sk : IssuerSK F) (a : Salt) (attr : Attr)
    (cred₀ cred₁ : AnonCred F G₀) (b : Bool)
    (B : AnonCredUnlinkOnline F Salt Attr Ctx G₀ Gₜ State) :
    ℕ → State → Option (ShowProof G₀ Gₜ F) →
      ProbOracleComp (fun _ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx => AnonCredOut G₀ F) Bool
  | r, st, prev => do
    match ← B ⟨sk, a, some (cred₀, cred₁), some (st, prev)⟩ with
    | .guess bit => return bit
    | .choose _ _ _ _ => return false
    | .present ctx st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let coins ← ProbOracleComp.sample ($ᵗ (ShowCoins F))
        let hOut ← ProbOracleComp.query (a, .issue attr)
        let cred := if b then cred₁ else cred₀
        let h := hOut.elem.val
        let sig1 := (coins.blind : F) • h
        let sig2 := (coins.blind : F) • (cred.elem + coins.shift • h)
        let commit1 := coins.randR • h
        let commit2 := coins.randU • pair sig1 (sk.pkOf g₁).pkY + coins.randT • pair sig1 g₁
        let cOut ← ProbOracleComp.query (a, .showChal ⟨attr, ctx, sig1, sig2, commit1, commit2⟩)
        let pf : ShowProof G₀ Gₜ F :=
          ⟨sig1, sig2, commit1, commit2,
            coins.randR + cOut.chal * (coins.blind : F),
            coins.randU + cOut.chal * cred.userSecret,
            coins.randT + cOut.chal * coins.shift⟩
        anonCredUnlinkLoop pair g₁ sk a attr cred₀ cred₁ b B r' st' (some pf)

/-- Adaptive `k`-presentation unlinkability experiment (corrupt issuer + adaptive verifier):
samples uniform `sk <- $t IssuerSK F` and `a <- $t Salt`, lets `B` pick `(attr, u0, u1)`, issues
both `cred0` and `cred1` to `B`, and answers up to `k` adaptive presentation queries using
`if b then cred1 else cred0`. -/
@[expose] public noncomputable def anonCredUnlinkExp
    {F G₀ G₁ Gₜ Salt Attr Ctx State : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ]
    [Fintype Salt] [Nonempty Salt]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ) (b : Bool)
    (B : AnonCredUnlinkOnline F Salt Attr Ctx G₀ Gₜ State) :
    ProbOracleComp (fun _ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx => AnonCredOut G₀ F) Bool := do
  let sk ← ProbOracleComp.sample ($ᵗ (IssuerSK F))
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  match ← B ⟨sk, a, none, none⟩ with
  | .guess bit => return bit
  | .present _ _ => return false
  | .choose attr u₀ u₁ st =>
    let hOut ← ProbOracleComp.query (a, .issue attr)
    let cred₀ : AnonCred F G₀ := ⟨u₀, ((sk.skX : F) + u₀ * sk.skY) • hOut.elem.val⟩
    let cred₁ : AnonCred F G₀ := ⟨u₁, ((sk.skX : F) + u₁ * sk.skY) • hOut.elem.val⟩
    anonCredUnlinkLoop pair g₁ sk a attr cred₀ cred₁ b B k st none

/-- The `AI-ROM` adaptive `k`-presentation unlinkability game for `SaltedAnonCred`. -/
@[expose] public noncomputable def anonCredUnlinkGame
    {F G₀ G₁ Gₜ Salt Attr Ctx State : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀] [Nontrivial G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Attr] [DecidableEq Attr] [Fintype Ctx] [DecidableEq Ctx]
    {S : ℕ} (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ) (b : Bool)
    (A : AnonCredUnlinkAdversary F Salt Attr Ctx G₀ Gₜ State S) : Game :=
  airomGame (anonCredUnlinkExp pair g₁ k b) A

private theorem isQueryBounded_anonCredUnlinkLoop
    {F G₀ G₁ Gₜ Salt Attr Ctx State : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] {T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (sk : IssuerSK F) (a : Salt) (attr : Attr)
    (cred₀ cred₁ : AnonCred F G₀) (b : Bool)
    {B : AnonCredUnlinkOnline F Salt Attr Ctx G₀ Gₜ State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : State) (prev : Option (ShowProof G₀ Gₜ F)),
      (anonCredUnlinkLoop pair g₁ sk a attr cred₀ cred₁ b B r st prev).IsQueryBounded
        ((r + 1) * T + 2 * r)
  | 0, st, prev => by
    unfold anonCredUnlinkLoop
    refine ((hB _).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp <;> exact .pure _ 0
  | r' + 1, st, prev => by
    unfold anonCredUnlinkLoop
    have hle : T + (2 + ((r' + 1) * T + 2 * r')) ≤ (r' + 2) * T + 2 * (r' + 1) := by
      have : (r' + 2) * T = T + (r' + 1) * T := by ring
      omega
    refine ((hB _).bind (m := 2 + ((r' + 1) * T + 2 * r')) fun resp => ?_).mono hle
    cases resp with
    | guess bit => exact .pure bit _
    | choose _ _ _ _ => exact .pure false _
    | present ctx st' =>
      refine ((IsQueryBounded.sample ($ᵗ (ShowCoins F))).bind fun _ =>
        (IsQueryBounded.query (a, AnonCredQuery.issue attr)).bind fun _ =>
        (IsQueryBounded.query (a, AnonCredQuery.showChal _)).bind fun _ =>
        isQueryBounded_anonCredUnlinkLoop pair g₁ sk a attr cred₀ cred₁ b hB r' st' _).mono ?_
      omega

/-- `anonCredUnlinkExp pair g1 k b` lifts a per-round `T`-query adversary to a
`((k + 2) * T + 2 * k + 1)`-query experiment. -/
public theorem isQueryBounded_anonCredUnlinkExp
    {F G₀ G₁ Gₜ Salt Attr Ctx State : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ]
    [Fintype Salt] [Nonempty Salt] {k T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (b : Bool)
    {B : AnonCredUnlinkOnline F Salt Attr Ctx G₀ Gₜ State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (anonCredUnlinkExp pair g₁ k b B).IsQueryBounded ((k + 2) * T + 2 * k + 1) := by
  unfold anonCredUnlinkExp
  have hle : T + (1 + ((k + 1) * T + 2 * k)) ≤ (k + 2) * T + 2 * k + 1 := by
    have : (k + 2) * T = T + (k + 1) * T := by ring
    omega
  refine ((IsQueryBounded.sample ($ᵗ (IssuerSK F))).bind fun _ =>
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    ((hB _).bind (m := 1 + ((k + 1) * T + 2 * k)) fun resp => ?_).mono hle).mono (by omega)
  cases resp with
  | guess bit => exact .pure bit _
  | present _ _ => exact .pure false _
  | choose attr u₀ u₁ st =>
    exact (IsQueryBounded.query (a, AnonCredQuery.issue attr)).bind fun _ =>
      isQueryBounded_anonCredUnlinkLoop pair g₁ _ a attr _ _ b hB k st none

/-! ### Exact Zero Unlinkability Advantage in `BF-ROM`, `AI-ROM`, and Pure-ROM -/

section ExactUnlink

variable {F G₀ G₁ Gₜ Salt Attr Ctx State : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

private theorem eval_anonCredUnlinkLoop_false_eq_true
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (sk : IssuerSK F) (a : Salt) (attr : Attr)
    (H : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F) (u₀ u₁ : F)
    (B : AnonCredUnlinkOnline F Salt Attr Ctx G₀ Gₜ State) :
    ∀ (r : ℕ) (st : State) (prev : Option (ShowProof G₀ Gₜ F)),
      ProbComp.eval ((anonCredUnlinkLoop pair g₁ sk a attr
          (anonCredIssue H sk a attr u₀) (anonCredIssue H sk a attr u₁) false B r st prev).run
          fun x => pure (H x)) =
        ProbComp.eval ((anonCredUnlinkLoop pair g₁ sk a attr
          (anonCredIssue H sk a attr u₀) (anonCredIssue H sk a attr u₁) true B r st prev).run
          fun x => pure (H x))
  | r, st, prev => by
    rw [anonCredUnlinkLoop, anonCredUnlinkLoop]
    simp only [run_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | guess bit => rfl
    | choose _ _ _ _ => rfl
    | present ctx st' =>
      cases r with
      | zero => rfl
      | succ r' =>
        simp only [run_bind, run_sample, run_query, pure_bind, ProbComp.eval_bind,
          ProbComp.eval_uniform, Bool.false_eq_true, ↓reduceIte]
        have hshow := eval_anonCredShowProg_eq pair g₁ sk H a attr ctx u₀ u₁
        simp only [anonCredShowProg, ProbComp.eval_bind, ProbComp.eval_uniform,
          ProbComp.eval_pure] at hshow
        have hbind : ∀ (cont : ShowProof G₀ Gₜ F → PMF Bool),
            ((PMF.uniformOfFintype (ShowCoins F)).bind fun coins =>
                cont (anonCredShow pair g₁ (sk.pkOf g₁) H a attr ctx
                  (anonCredIssue H sk a attr u₀) coins)) =
              ((PMF.uniformOfFintype (ShowCoins F)).bind fun coins =>
                cont (anonCredShow pair g₁ (sk.pkOf g₁) H a attr ctx
                  (anonCredIssue H sk a attr u₁) coins)) := fun cont => by
          change (PMF.uniformOfFintype (ShowCoins F)).bind
              (cont ∘ anonCredShow pair g₁ (sk.pkOf g₁) H a attr ctx
                (anonCredIssue H sk a attr u₀)) =
            (PMF.uniformOfFintype (ShowCoins F)).bind
              (cont ∘ anonCredShow pair g₁ (sk.pkOf g₁) H a attr ctx
                (anonCredIssue H sk a attr u₁))
          rw [← PMF.bind_map, ← PMF.bind_map]
          exact congrArg (PMF.bind · cont) hshow
        have hcont := hbind fun pf =>
          ProbComp.eval ((anonCredUnlinkLoop pair g₁ sk a attr
            (anonCredIssue H sk a attr u₀) (anonCredIssue H sk a attr u₁) false B r' st'
            (some pf)).run fun x => pure (H x))
        refine hcont.trans (congrArg (PMF.bind _) (funext fun coins => ?_))
        exact eval_anonCredUnlinkLoop_false_eq_true pair g₁ sk a attr H u₀ u₁ B r' st' _

private theorem eval_anonCredUnlinkExp_false_eq_true [Fintype Salt] [Nonempty Salt]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ)
    (B : AnonCredUnlinkOnline F Salt Attr Ctx G₀ Gₜ State)
    (H : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F) :
    ProbComp.eval ((anonCredUnlinkExp pair g₁ k false B).run fun x => pure (H x)) =
      ProbComp.eval ((anonCredUnlinkExp pair g₁ k true B).run fun x => pure (H x)) := by
  unfold anonCredUnlinkExp
  simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun sk => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun resp => ?_)))
  cases resp with
  | guess bit => rfl
  | present _ _ => rfl
  | choose attr u₀ u₁ st =>
    simp only [run_bind, run_query, pure_bind]
    exact eval_anonCredUnlinkLoop_false_eq_true pair g₁ sk a attr H u₀ u₁ B k st none

/-- **BF-ROM Multi-Presentation Perfect Unlinkability.** For every `P`-bit-fixing oracle `O` and
every adaptive `k`-presentation adversary `B` (even holding `sk` and both issued credentials), the
two worlds `b = false` and `b = true` are identically distributed. -/
public theorem bfrom_anonCredUnlink_false_eq_true
    [Fintype G₀] [DecidableEq G₀] [Nontrivial G₀] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Attr] [DecidableEq Attr] [Fintype Ctx] [DecidableEq Ctx] {P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ)
    (O : BitFixingOracle (Salt × AnonCredQuery Attr G₀ Gₜ Ctx) (AnonCredOut G₀ F) P)
    (B : AnonCredUnlinkOnline F Salt Attr Ctx G₀ Gₜ State) :
    bfromGame O (anonCredUnlinkExp pair g₁ k false) B =
      bfromGame O (anonCredUnlinkExp pair g₁ k true) B := by
  unfold bfromGame evalAgainstOracle
  exact congrArg (PMF.bind O.toPMF) (funext fun H =>
    eval_anonCredUnlinkExp_false_eq_true pair g₁ k B H)

/-- **Exact Zero `BF-ROM` Unlinkability Advantage.** -/
public theorem bfrom_anonCredUnlink_advantage_eq_zero
    [Fintype G₀] [DecidableEq G₀] [Nontrivial G₀] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Attr] [DecidableEq Attr] [Fintype Ctx] [DecidableEq Ctx] {P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ)
    (O : BitFixingOracle (Salt × AnonCredQuery Attr G₀ Gₜ Ctx) (AnonCredOut G₀ F) P)
    (B : AnonCredUnlinkOnline F Salt Attr Ctx G₀ Gₜ State) :
    Game.advantage (bfromGame O (anonCredUnlinkExp pair g₁ k false) B)
      (bfromGame O (anonCredUnlinkExp pair g₁ k true) B) = 0 := by
  rw [bfrom_anonCredUnlink_false_eq_true, Game.advantage_self]

/-- **AI-ROM Multi-Presentation Perfect Unlinkability.** For every `S`-bit-advice `AI-ROM`
adversary `A` (unbounded `S` and `T`, holding `sk` and both issued credentials), the two worlds
`b = false` and `b = true` are identically distributed. -/
public theorem airom_anonCredUnlink_false_eq_true
    [Fintype G₀] [DecidableEq G₀] [Nontrivial G₀] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Attr] [DecidableEq Attr] [Fintype Ctx] [DecidableEq Ctx] {S : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ)
    (A : AnonCredUnlinkAdversary F Salt Attr Ctx G₀ Gₜ State S) :
    anonCredUnlinkGame pair g₁ k false A = anonCredUnlinkGame pair g₁ k true A := by
  unfold anonCredUnlinkGame airomGame
  exact congrArg (PMF.bind _) (funext fun H =>
    eval_anonCredUnlinkExp_false_eq_true pair g₁ k (A.online (A.preprocess H)) H)

/-- **Exact Zero `AI-ROM` Multi-Presentation Unlinkability Advantage.** -/
public theorem airom_anonCredUnlink_advantage_eq_zero
    [Fintype G₀] [DecidableEq G₀] [Nontrivial G₀] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Attr] [DecidableEq Attr] [Fintype Ctx] [DecidableEq Ctx] {S : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ)
    (A : AnonCredUnlinkAdversary F Salt Attr Ctx G₀ Gₜ State S) :
    Game.advantage (anonCredUnlinkGame pair g₁ k false A)
      (anonCredUnlinkGame pair g₁ k true A) = 0 := by
  rw [airom_anonCredUnlink_false_eq_true, Game.advantage_self]

/-- **Junk-Free Pure-ROM (`S = 0`) Multi-Presentation Unlinkability Corollary.** -/
public theorem rom_anonCredUnlink_advantage_eq_zero
    [Fintype G₀] [DecidableEq G₀] [Nontrivial G₀] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Attr] [DecidableEq Attr] [Fintype Ctx] [DecidableEq Ctx]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ)
    (A : AnonCredUnlinkAdversary F Salt Attr Ctx G₀ Gₜ State 0) :
    Game.advantage (anonCredUnlinkGame pair g₁ k false A)
      (anonCredUnlinkGame pair g₁ k true A) = 0 :=
  airom_anonCredUnlink_advantage_eq_zero pair g₁ k A

end ExactUnlink

/-! ### Closed Non-Vacuity and Game-Satisfiability Witnesses -/

/-- Closed witness that `anonCredUnlinkGame` outputs `true` with exact probability `1` on an
adversary that requests `k = 1` presentation and outputs `true` after seeing it. -/
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let pair := LinearMap.mul (ZMod 17) (ZMod 17)
    let A : AnonCredUnlinkAdversary (ZMod 17) Unit Unit Unit (ZMod 17) (ZMod 17) Unit 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ c =>
          match c.reply with
          | none => pure (.choose () 0 1 ())
          | some (_, none) => pure (.present () ())
          | some (_, some _) => pure (.guess true) }
    Game.succProbability (anonCredUnlinkGame pair (1 : ZMod 17) 1 false A) = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro pair A
  have hgame : anonCredUnlinkGame pair (1 : ZMod 17) 1 false A = PMF.pure true := by
    unfold anonCredUnlinkGame airomGame anonCredUnlinkExp A
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, run_query, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ => ?_).trans
      (PMF.bind_const _ _)
    rw [anonCredUnlinkLoop]
    simp only [run_bind, run_sample, run_query, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
      (PMF.bind_const _ _)
    rw [anonCredUnlinkLoop]
    simp
  rw [hgame]
  simp [Game.succProbability]

/-- Closed witness that `bfromGame O (anonCredUnlinkExp ...)` outputs `true` with probability `1`
and that the two users hold genuinely distinct issued credentials on `ZMod 17`. -/
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let pair := LinearMap.mul (ZMod 17) (ZMod 17)
    let O : BitFixingOracle (Unit × AnonCredQuery Unit (ZMod 17) (ZMod 17) Unit)
        (AnonCredOut (ZMod 17) (ZMod 17)) 0 :=
      { fixed := ∅, card_le := le_rfl, vals := fun _ => ⟨⟨1, one_ne_zero⟩, 0⟩ }
    let B : AnonCredUnlinkOnline (ZMod 17) Unit Unit Unit (ZMod 17) (ZMod 17) Unit :=
      fun _ => pure (.guess true)
    Game.succProbability (bfromGame O (anonCredUnlinkExp pair (1 : ZMod 17) 1 false) B) = 1 ∧
      ∀ H : Unit × AnonCredQuery Unit (ZMod 17) (ZMod 17) Unit → AnonCredOut (ZMod 17) (ZMod 17),
        (anonCredIssue H ⟨1, 1⟩ () () 0).elem ≠ (anonCredIssue H ⟨1, 1⟩ () () 1).elem := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro pair O B
  refine ⟨?_, fun H => anonCredIssue_ne_of_ne ⟨1, 1⟩ H () () one_ne_zero zero_ne_one⟩
  have hgame : bfromGame O (anonCredUnlinkExp pair (1 : ZMod 17) 1 false) B = PMF.pure true := by
    unfold bfromGame evalAgainstOracle anonCredUnlinkExp B
    simp only [run_bind, run_sample, run_pure, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_const]
  rw [hgame]
  simp [Game.succProbability]

end Cslib.Crypto.AIROM.SaltedAnonCred
