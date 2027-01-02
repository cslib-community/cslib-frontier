/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Defs
import CslibFrontier.Probability.PMF.Uniform

/-!
# Perfect Information-Theoretic Blindness of Salted Blind BLS

Information-theoretic blindness of Boldyreva-style salted random-oracle Blind BLS signatures
against unbounded malicious stateful signers.

For a generator `g0 : G0` with `k |-> k * g0` bijective (`F -> G0`), uniform blinding factor
`r <- F` yields a blinded message `H (a, m) + r * g0` that is exactly uniform on `G0`
(`eval_blindBlsView_eq_uniform`), independent of `m`, `a`, and `H`.

In the two-session blindness experiment `blindBlsBlindnessGame` against a malicious stateful signer
and distinguisher, under any key pair `(pk0, pk1)` passing the pairing check
`pair pk0 g1 = pair g0 pk1` (no secret key assumed!) and injective `sigma |-> pair sigma g1`, a
response `s` to blinded value `y` passes unblinding verification iff `pair s g1 = pair y pk1`, and
whenever it does, the unblinded signature is the unique solution to
`pair sigma g1 = pair (H (a, m)) pk1` (independent of `r`). Hence both session orders produce the
exact same output distribution and distinguishing advantage is `0`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsView`: single-session signer view as a `ProbComp G0`.
* `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsBlindnessProg`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsBlindnessGame`: two-session blindness experiment
  against a malicious stateful signer.

## Main results

* `Cslib.Crypto.AIROM.SaltedBlindBLS.eval_blindBlsView_eq_uniform`: exact uniform single-session
  signer view.
* `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsVerify_unblind_iff`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsUnblind_eq_of_pair_eq`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsUnblind_eq_smul_of_pair_eq`: verification and
  uniqueness of unblinded malicious signer responses.
* `Cslib.Crypto.AIROM.SaltedBlindBLS.blindBlsBlindnessGame_false_eq_true`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.advantage_blindBlsBlindnessGame_eq_zero`: exact zero
  two-session blindness advantage.
-/

namespace Cslib.Crypto.AIROM.SaltedBlindBLS

open Cslib.Probability

section View

variable {G₀ Salt M : Type} [AddCommGroup G₀]

/-- The signer's view of one Blind BLS session on `m`: the blinded message `H (a, m) + r * g0`
for a uniform blinding factor `r <- F`. -/
@[expose] public noncomputable def blindBlsView (F : Type) [Field F] [Fintype F] [Module F G₀]
    (g₀ : G₀) (H : Salt × M → G₀) (a : Salt) (m : M) : ProbComp G₀ := do
  let r ← $ᵗ F
  return blindBlsBlind g₀ H a m r

private noncomputable def blindBlsBlindEquiv {F : Type} [Field F] [Module F G₀] (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (H : Salt × M → G₀) (a : Salt) (m : M) :
    F ≃ G₀ :=
  (Equiv.ofBijective (fun k : F => k • g₀) hg₀).trans (Equiv.addLeft (H (a, m)))

/-- **Single-Session Perfect Blindness.** Whenever `k |-> k * g0` is bijective, the signer's view
of a single session is exactly uniform on `G0`, independent of `m`, `a`, and `H`. -/
public theorem eval_blindBlsView_eq_uniform {F : Type} [Field F] [Fintype F] [Module F G₀]
    [Fintype G₀] [Nonempty G₀]
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (H : Salt × M → G₀) (a : Salt) (m : M) :
    ProbComp.eval (blindBlsView F g₀ H a m) = ProbComp.eval ($ᵗ G₀) := by
  simp only [blindBlsView, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  change (PMF.uniformOfFintype F).map (blindBlsBlindEquiv g₀ hg₀ H a m) = PMF.uniformOfFintype G₀
  exact Probability.PMF.uniformOfFintype_map_equiv (blindBlsBlindEquiv g₀ hg₀ H a m)

end View

section TwoSession

variable {F G₀ G₁ Gₜ Salt M St : Type} [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Two-session blindness experiment against a malicious stateful signer. For `b = false` the user
blinds `(m0, m1)`; for `b = true` the user blinds `(m1, m0)` with independent uniform scalars
`r0, r1 <- F`. After the signer outputs `(st, s0, s1)`, the user unblinds and verifies both
responses, returning both signatures in canonical order `(sigma m0, sigma m1)` iff both verify,
and `none` otherwise; finally `D st out` guesses `b`. -/
@[expose] public noncomputable def blindBlsBlindnessProg [Fintype F] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁) (H : Salt × M → G₀)
    (pk₀ : G₀) (pk₁ : G₁) (a : Salt) (m0 m1 : M)
    (signer : G₀ × G₀ → ProbComp (St × G₀ × G₀))
    (D : St → Option (G₀ × G₀) → ProbComp Bool) (b : Bool) : ProbComp Bool := do
  let r0 ← $ᵗ F
  let r1 ← $ᵗ F
  let (st, s0, s1) ← signer (blindBlsBlind g₀ H a (if b then m1 else m0) r0,
    blindBlsBlind g₀ H a (if b then m0 else m1) r1)
  let σ0 := blindBlsUnblind pk₀ r0 s0
  let σ1 := blindBlsUnblind pk₀ r1 s1
  let out := if blindBlsVerify pair g₁ H pk₁ a (if b then m1 else m0) σ0 &&
      blindBlsVerify pair g₁ H pk₁ a (if b then m0 else m1) σ1 then
    some (if b then (σ1, σ0) else (σ0, σ1))
    else none
  D st out

/-- The two-session Blind BLS blindness game. -/
@[expose] public noncomputable def blindBlsBlindnessGame [Fintype F] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁) (H : Salt × M → G₀)
    (pk₀ : G₀) (pk₁ : G₁) (a : Salt) (m0 m1 : M)
    (signer : G₀ × G₀ → ProbComp (St × G₀ × G₀))
    (D : St → Option (G₀ × G₀) → ProbComp Bool) (b : Bool) : Game :=
  ProbComp.eval (blindBlsBlindnessProg pair g₀ g₁ H pk₀ pk₁ a m0 m1 signer D b)

/-- Under any pairing-consistent public key pair `pair pk0 g1 = pair g0 pk1` (no secret key
required), the user accepts a (possibly malicious) signer response `s` to `blindBlsBlind g0 H a m r`
iff `pair s g1 = pair (blindBlsBlind g0 H a m r) pk1`. -/
public theorem blindBlsVerify_unblind_iff [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁) (H : Salt × M → G₀)
    {pk₀ : G₀} {pk₁ : G₁} (hpk : pair pk₀ g₁ = pair g₀ pk₁)
    (a : Salt) (m : M) (r : F) (s : G₀) :
    blindBlsVerify pair g₁ H pk₁ a m (blindBlsUnblind pk₀ r s) = true ↔
      pair s g₁ = pair (blindBlsBlind g₀ H a m r) pk₁ := by
  rw [blindBlsVerify, decide_eq_true_eq]
  simp only [blindBlsUnblind, blindBlsBlind, map_sub, LinearMap.sub_apply,
    map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hpk, sub_eq_iff_eq_add]

/-- Every accepted unblinded signature agrees with any fixed valid signature `sigmaStar` satisfying
`pair sigmaStar g1 = pair (H (a, m)) pk1` (without assuming knowledge of a secret key). -/
public theorem blindBlsUnblind_eq_of_pair_eq
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (g₀ : G₀) (H : Salt × M → G₀) {pk₀ : G₀} {pk₁ : G₁}
    (hpk : pair pk₀ g₁ = pair g₀ pk₁) (a : Salt) (m : M) {r : F} {s σStar : G₀}
    (hσ : pair σStar g₁ = pair (H (a, m)) pk₁)
    (hs : pair s g₁ = pair (blindBlsBlind g₀ H a m r) pk₁) :
    blindBlsUnblind pk₀ r s = σStar := by
  apply hpair
  dsimp only
  rw [hσ]
  simp only [blindBlsUnblind, blindBlsBlind, map_sub, LinearMap.sub_apply,
    map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hpk] at hs ⊢
  rw [hs, add_sub_cancel_right]

/-- For an honest key pair `(sk * g0, sk * g1)`, every accepted unblinded signature equals the
deterministic salted BLS signature `sk * H (a, m)`. -/
public theorem blindBlsUnblind_eq_smul_of_pair_eq
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (g₀ : G₀) (H : Salt × M → G₀) (sk : Fˣ) (a : Salt) (m : M) {r : F} {s : G₀}
    (hs : pair s g₁ = pair (blindBlsBlind g₀ H a m r) ((sk : F) • g₁)) :
    blindBlsUnblind ((sk : F) • g₀) r s = (sk : F) • H (a, m) :=
  blindBlsUnblind_eq_of_pair_eq hpair g₀ H (by rw [LinearMap.map_smul₂, map_smul]) a m
    (by rw [LinearMap.map_smul₂, map_smul]) hs

private noncomputable def canonOut (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : Salt × M → G₀) (pk₁ : G₁) (a : Salt) (m0 m1 : M) : Option (G₀ × G₀) :=
  open scoped Classical in
  if h : (∃ σ0 : G₀, pair σ0 g₁ = pair (H (a, m0)) pk₁) ∧
      (∃ σ1 : G₀, pair σ1 g₁ = pair (H (a, m1)) pk₁) then
    some (h.1.choose, h.2.choose)
  else none

private theorem unblind_branch_eq_canon [DecidableEq Gₜ]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (g₀ : G₀) (H : Salt × M → G₀) {pk₀ : G₀} {pk₁ : G₁}
    (hpk : pair pk₀ g₁ = pair g₀ pk₁) (a : Salt) (m0 m1 : M)
    (r0 r1 : F) (s0 s1 : G₀) (b : Bool) :
    (if blindBlsVerify pair g₁ H pk₁ a (if b then m1 else m0) (blindBlsUnblind pk₀ r0 s0) &&
        blindBlsVerify pair g₁ H pk₁ a (if b then m0 else m1) (blindBlsUnblind pk₀ r1 s1) then
      some (if b then (blindBlsUnblind pk₀ r1 s1, blindBlsUnblind pk₀ r0 s0)
        else (blindBlsUnblind pk₀ r0 s0, blindBlsUnblind pk₀ r1 s1))
      else none) =
    (if pair s0 g₁ = pair (blindBlsBlind g₀ H a (if b then m1 else m0) r0) pk₁ ∧
        pair s1 g₁ = pair (blindBlsBlind g₀ H a (if b then m0 else m1) r1) pk₁ then
      canonOut pair g₁ H pk₁ a m0 m1 else none) := by
  simp only [Bool.and_eq_true, blindBlsVerify_unblind_iff pair g₀ g₁ H hpk]
  by_cases h0 : pair s0 g₁ = pair (blindBlsBlind g₀ H a (if b then m1 else m0) r0) pk₁
  · by_cases h1 : pair s1 g₁ = pair (blindBlsBlind g₀ H a (if b then m0 else m1) r1) pk₁
    · have hv0 : pair (blindBlsUnblind pk₀ r0 s0) g₁ =
          pair (H (a, if b then m1 else m0)) pk₁ := by
        simpa [blindBlsVerify] using
          (blindBlsVerify_unblind_iff pair g₀ g₁ H hpk a _ r0 s0).mpr h0
      have hv1 : pair (blindBlsUnblind pk₀ r1 s1) g₁ =
          pair (H (a, if b then m0 else m1)) pk₁ := by
        simpa [blindBlsVerify] using
          (blindBlsVerify_unblind_iff pair g₀ g₁ H hpk a _ r1 s1).mpr h1
      cases b
      · have hex : (∃ σ0, pair σ0 g₁ = pair (H (a, m0)) pk₁) ∧
            (∃ σ1, pair σ1 g₁ = pair (H (a, m1)) pk₁) := ⟨⟨_, hv0⟩, ⟨_, hv1⟩⟩
        have e0 := blindBlsUnblind_eq_of_pair_eq hpair g₀ H hpk a m0 hex.1.choose_spec h0
        have e1 := blindBlsUnblind_eq_of_pair_eq hpair g₀ H hpk a m1 hex.2.choose_spec h1
        simp [h0, h1, canonOut, hex, e0, e1]
      · have hex : (∃ σ0, pair σ0 g₁ = pair (H (a, m0)) pk₁) ∧
            (∃ σ1, pair σ1 g₁ = pair (H (a, m1)) pk₁) := ⟨⟨_, hv1⟩, ⟨_, hv0⟩⟩
        have e0 := blindBlsUnblind_eq_of_pair_eq hpair g₀ H hpk a m0 hex.1.choose_spec h1
        have e1 := blindBlsUnblind_eq_of_pair_eq hpair g₀ H hpk a m1 hex.2.choose_spec h0
        simp [h0, h1, canonOut, hex, e0, e1]
    · simp [h1]
  · simp [h0]

private theorem blindBlsBlindnessGame_eq_canon [Fintype F] [Fintype G₀] [DecidableEq Gₜ]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (H : Salt × M → G₀) {pk₀ : G₀} {pk₁ : G₁} (hpk : pair pk₀ g₁ = pair g₀ pk₁)
    (a : Salt) (m0 m1 : M)
    (signer : G₀ × G₀ → ProbComp (St × G₀ × G₀))
    (D : St → Option (G₀ × G₀) → ProbComp Bool) (b : Bool) :
    blindBlsBlindnessGame pair g₀ g₁ H pk₀ pk₁ a m0 m1 signer D b =
      (PMF.uniformOfFintype (G₀ × G₀)).bind fun y =>
        (ProbComp.eval (signer y)).bind fun (st, s0, s1) =>
          ProbComp.eval (D st (if pair s0 g₁ = pair y.1 pk₁ ∧ pair s1 g₁ = pair y.2 pk₁ then
            canonOut pair g₁ H pk₁ a m0 m1 else none)) := by
  have hprod : (PMF.uniformOfFintype F).bind (fun r0 => (PMF.uniformOfFintype F).bind fun r1 =>
        (ProbComp.eval (signer (blindBlsBlind g₀ H a (if b then m1 else m0) r0,
          blindBlsBlind g₀ H a (if b then m0 else m1) r1))).bind fun (st, s0, s1) =>
          ProbComp.eval (D st (if pair s0 g₁ =
              pair (blindBlsBlind g₀ H a (if b then m1 else m0) r0) pk₁ ∧
            pair s1 g₁ = pair (blindBlsBlind g₀ H a (if b then m0 else m1) r1) pk₁ then
              canonOut pair g₁ H pk₁ a m0 m1 else none))) =
      (PMF.uniformOfFintype (F × F)).bind fun r =>
        (ProbComp.eval (signer (blindBlsBlindEquiv g₀ hg₀ H a (if b then m1 else m0) r.1,
          blindBlsBlindEquiv g₀ hg₀ H a (if b then m0 else m1) r.2))).bind fun (st, s0, s1) =>
          ProbComp.eval (D st (if pair s0 g₁ =
              pair (blindBlsBlindEquiv g₀ hg₀ H a (if b then m1 else m0) r.1) pk₁ ∧
            pair s1 g₁ = pair (blindBlsBlindEquiv g₀ hg₀ H a (if b then m0 else m1) r.2) pk₁ then
              canonOut pair g₁ H pk₁ a m0 m1 else none)) := by
    rw [show PMF.uniformOfFintype (F × F) =
      (PMF.uniformOfFintype F).bind fun r0 => (PMF.uniformOfFintype F).map (r0, ·) by
        ext ⟨r0, r1⟩
        simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
          Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr
            Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _))]
        rw [Finset.sum_eq_single r0]
        · rw [Finset.sum_eq_single r1]
          · simp
          · intro b _ hb
            simp [hb.symm]
          · intro h
            exact absurd (Finset.mem_univ _) h
        · intro a _ ha
          simp [ha.symm]
        · intro h
          exact absurd (Finset.mem_univ _) h]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, blindBlsBlindEquiv,
      Equiv.trans_apply, Equiv.ofBijective_apply, Equiv.coe_addLeft, blindBlsBlind]
    refine congrArg _ (funext fun r0 => congrArg _ (funext fun r1 => ?_))
    simp [add_comm]
  unfold blindBlsBlindnessGame blindBlsBlindnessProg
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
  have hrw : (PMF.uniformOfFintype F).bind (fun r0 => (PMF.uniformOfFintype F).bind fun r1 =>
      (ProbComp.eval (signer (blindBlsBlind g₀ H a (if b then m1 else m0) r0,
        blindBlsBlind g₀ H a (if b then m0 else m1) r1))).bind fun (st, s0, s1) =>
        ProbComp.eval (D st (if blindBlsVerify pair g₁ H pk₁ a (if b then m1 else m0)
            (blindBlsUnblind pk₀ r0 s0) &&
          blindBlsVerify pair g₁ H pk₁ a (if b then m0 else m1) (blindBlsUnblind pk₀ r1 s1) then
          some (if b then (blindBlsUnblind pk₀ r1 s1, blindBlsUnblind pk₀ r0 s0)
            else (blindBlsUnblind pk₀ r0 s0, blindBlsUnblind pk₀ r1 s1)) else none))) =
      (PMF.uniformOfFintype F).bind fun r0 => (PMF.uniformOfFintype F).bind fun r1 =>
        (ProbComp.eval (signer (blindBlsBlind g₀ H a (if b then m1 else m0) r0,
          blindBlsBlind g₀ H a (if b then m0 else m1) r1))).bind fun (st, s0, s1) =>
          ProbComp.eval (D st (if pair s0 g₁ =
              pair (blindBlsBlind g₀ H a (if b then m1 else m0) r0) pk₁ ∧
            pair s1 g₁ = pair (blindBlsBlind g₀ H a (if b then m0 else m1) r1) pk₁ then
              canonOut pair g₁ H pk₁ a m0 m1 else none)) := by
    refine congrArg _ (funext fun r0 => congrArg _ (funext fun r1 =>
      congrArg _ (funext fun ⟨st, s0, s1⟩ => congrArg (fun o => ProbComp.eval (D st o)) ?_)))
    exact unblind_branch_eq_canon hpair g₀ H hpk a m0 m1 r0 r1 s0 s1 b
  rw [hrw, hprod]
  exact Probability.PMF.uniformOfFintype_bind_bijective
    ((blindBlsBlindEquiv g₀ hg₀ H a (if b then m1 else m0)).bijective.prodMap
      (blindBlsBlindEquiv g₀ hg₀ H a (if b then m0 else m1)).bijective) fun _ => rfl

/-- **Two-Session Perfect Blindness.** For every pairing-consistent public key pair
`pair pk0 g1 = pair g0 pk1`, every salt, oracle table, message pair, malicious stateful signer,
and distinguisher, the two-session blindness game has the exact same output distribution for both
session orders. -/
public theorem blindBlsBlindnessGame_false_eq_true [Fintype F] [Finite G₀] [DecidableEq Gₜ]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (H : Salt × M → G₀) {pk₀ : G₀} {pk₁ : G₁} (hpk : pair pk₀ g₁ = pair g₀ pk₁)
    (a : Salt) (m0 m1 : M)
    (signer : G₀ × G₀ → ProbComp (St × G₀ × G₀))
    (D : St → Option (G₀ × G₀) → ProbComp Bool) :
    blindBlsBlindnessGame pair g₀ g₁ H pk₀ pk₁ a m0 m1 signer D false =
      blindBlsBlindnessGame pair g₀ g₁ H pk₀ pk₁ a m0 m1 signer D true := by
  have := Fintype.ofFinite G₀
  rw [blindBlsBlindnessGame_eq_canon hpair g₀ hg₀ H hpk,
    blindBlsBlindnessGame_eq_canon hpair g₀ hg₀ H hpk]

/-- **Exact Zero Blindness Advantage.** Every malicious stateful signer has distinguishing
advantage `0` in `blindBlsBlindnessGame`. -/
public theorem advantage_blindBlsBlindnessGame_eq_zero [Fintype F] [Finite G₀] [DecidableEq Gₜ]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (H : Salt × M → G₀) {pk₀ : G₀} {pk₁ : G₁} (hpk : pair pk₀ g₁ = pair g₀ pk₁)
    (a : Salt) (m0 m1 : M)
    (signer : G₀ × G₀ → ProbComp (St × G₀ × G₀))
    (D : St → Option (G₀ × G₀) → ProbComp Bool) :
    Game.advantage (blindBlsBlindnessGame pair g₀ g₁ H pk₀ pk₁ a m0 m1 signer D false)
      (blindBlsBlindnessGame pair g₀ g₁ H pk₀ pk₁ a m0 m1 signer D true) = 0 := by
  rw [blindBlsBlindnessGame_false_eq_true hpair g₀ hg₀ H hpk, Game.advantage_self]

/-- Non-vacuity witness for `blindBlsBlindnessGame`: an honest signer returning `(sk * y0, sk * y1)`
causes the acceptance-checking distinguisher `fun _ out => pure out.isSome` to output `true` with
exact probability `1` (both blinded sessions verify and unblind successfully). -/
public theorem blindBlsBlindnessGame_honest_eq_pure_true [Fintype F] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁) (H : Salt × M → G₀)
    (sk : Fˣ) (a : Salt) (m0 m1 : M) (b : Bool) :
    blindBlsBlindnessGame pair g₀ g₁ H ((sk : F) • g₀) ((sk : F) • g₁) a m0 m1
      (fun (y0, y1) => pure ((), blindBlsSign sk y0, blindBlsSign sk y1))
      (fun _ out => pure out.isSome) b = PMF.pure true := by
  unfold blindBlsBlindnessGame blindBlsBlindnessProg
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind,
    blindBlsVerify_unblind_sign, Bool.and_self, ↓reduceIte, Option.isSome_some, PMF.bind_const]

end TwoSession

end Cslib.Crypto.AIROM.SaltedBlindBLS
