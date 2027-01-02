/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.Defs
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.FieldTheory.Finite.Basic

/-!
# Perfect Information-Theoretic Blindness of Salted Blind Schnorr

Information-theoretic blindness of salted random-oracle Blind Schnorr signatures against unbounded
malicious stateful (possibly aborting) signers, whenever `k |-> k * g` is surjective (`F -> G`),
handling both the standard generator case (`g != 0`, where `k |-> k * g` is a bijection `F <-> G`)
and the degenerate trivial-group case (`g = 0`, where `|G| = 1`).

All public signatures avoid `ENNReal`, `PMF`, and `ProbComp.eval`: single-session uniformity and
parallel two-session blindness are stated directly as `Game` equalities and `Game.advantage = 0`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrSessionViewGame`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.uniformBlindOutputGame`: single-session signer-view
  distinguishing games over `BlindOutput G F`.
* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.BlindSchnorrSigner`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.BlindSchnorrView`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.assembleBlindSchnorrOut`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrBlindnessGame`: parallel two-session
  interactive blindness game against a malicious stateful signer.

## Main results

* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrSessionViewGame_eq_uniform`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.advantage_blindSchnorrSessionViewGame_eq_zero`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.advantage_blindSchnorrSessionView_pair_eq_zero`: exact
  uniformity of the single-session transcript `(R', c')`.
* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrBlindnessGame_false_eq_true`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.advantage_blindSchnorrBlindnessGame_eq_zero`: exact zero
  two-session blindness advantage for arbitrary `(pk, a0, a1, m0, m1, H)`.
* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.succProbability_blindSchnorrBlindnessGame_honest_eq_one`:
  honest-signer non-vacuity witness outputting `true` with exact probability `1`.
-/

namespace Cslib.Crypto.AIROM.SaltedBlindSchnorr

open Cslib.Probability

/-! ### Private Prime/Field Bijection Helpers -/

section Helpers

variable {F G Salt M : Type} [Field F] [AddCommGroup G] [Module F G]

private theorem bijective_smul_of_surj_ne_zero {g : G} (hg : g ≠ 0)
    (hsurj : Function.Surjective fun k : F => k • g) :
    Function.Bijective fun k : F => k • g :=
  ⟨fun k₁ k₂ heq => sub_eq_zero.mp
      ((smul_eq_zero.mp (by rwa [sub_smul, sub_eq_zero])).resolve_right hg), hsurj⟩

private noncomputable def smulGenEquiv {g : G} (hg : g ≠ 0)
    (hsurj : Function.Surjective fun k : F => k • g) : F ≃ G :=
  Equiv.ofBijective (fun k : F => k • g) (bijective_smul_of_surj_ne_zero hg hsurj)

private noncomputable def blindEquiv {g : G} (hg : g ≠ 0)
    (hsurj : Function.Surjective fun k : F => k • g)
    (H : BlindSchnorrDomain Salt G M → F) (pk R : G) (a : Salt) (m : M) :
    BlindFactor F ≃ BlindOutput G F where
  toFun := blindSchnorrBlind g pk R H a m
  invFun o :=
    let beta := o.c' - H (a, (pk, o.R', m))
    ⟨(smulGenEquiv hg hsurj).symm (o.R' - R - beta • pk), beta⟩
  left_inv bf := by
    have hbeta : blindSchnorrChallenge g pk R H a m bf -
        H (a, (pk, blindSchnorrNonce g pk R bf, m)) = bf.beta := by
      rw [blindSchnorrChallenge, add_sub_cancel_left]
    have hnonce : blindSchnorrNonce g pk R bf - R - bf.beta • pk = bf.alpha • g := by
      rw [blindSchnorrNonce]
      abel
    ext
    · change (smulGenEquiv hg hsurj).symm
        (blindSchnorrNonce g pk R bf - R -
          (blindSchnorrChallenge g pk R H a m bf -
            H (a, (pk, blindSchnorrNonce g pk R bf, m))) • pk) = bf.alpha
      rw [hbeta, hnonce]
      exact (smulGenEquiv hg hsurj).symm_apply_apply bf.alpha
    · exact hbeta
  right_inv o := by
    let beta := o.c' - H (a, (pk, o.R', m))
    have hsmul : (smulGenEquiv hg hsurj).symm (o.R' - R - beta • pk) • g =
        o.R' - R - beta • pk := (smulGenEquiv hg hsurj).apply_symm_apply _
    have hR' : R + (smulGenEquiv hg hsurj).symm (o.R' - R - beta • pk) • g + beta • pk =
        o.R' := by
      rw [hsmul]
      abel
    ext
    · exact hR'
    · change H (a, (pk, R + (smulGenEquiv hg hsurj).symm (o.R' - R - beta • pk) • g +
        beta • pk, m)) + beta = o.c'
      rw [hR']
      dsimp only [beta]
      rw [add_sub_cancel]

private noncomputable def validSig {g : G} (hg : g ≠ 0)
    (hsurj : Function.Surjective fun k : F => k • g)
    (H : BlindSchnorrDomain Salt G M → F) (pk : G) (a : Salt) (m : M) (R' : G) : Sig G F :=
  ⟨R', (smulGenEquiv hg hsurj).symm (R' + H (a, (pk, R', m)) • pk)⟩

private theorem eq_validSig_of_verify [DecidableEq G] {g : G} (hg : g ≠ 0)
    (hsurj : Function.Surjective fun k : F => k • g)
    (H : BlindSchnorrDomain Salt G M → F) (pk : G) (a : Salt) (m : M) {sig : Sig G F}
    (hsig : blindSchnorrVerify g H pk a m sig = true) :
    sig = validSig hg hsurj H pk a m sig.R := by
  ext
  · rfl
  · apply (smulGenEquiv hg hsurj).injective
    change sig.s • g =
      smulGenEquiv hg hsurj ((smulGenEquiv hg hsurj).symm
        (sig.R + H (a, (pk, sig.R, m)) • pk))
    rw [(smulGenEquiv hg hsurj).apply_symm_apply]
    exact of_decide_eq_true hsig

private theorem bind_blindFactor_eq_uniform_prod [Fintype F] [Fintype G]
    {α : Type} {g : G} (hg : g ≠ 0) (hsurj : Function.Surjective fun k : F => k • g)
    (H : BlindSchnorrDomain Salt G M → F) (pk R : G) (a : Salt) (m : M)
    (K : G → F → PMF α) :
    (PMF.uniformOfFintype (BlindFactor F)).bind
      (fun bf => K (blindSchnorrNonce g pk R bf) (blindSchnorrChallenge g pk R H a m bf)) =
      (PMF.uniformOfFintype G).bind fun R' =>
        (PMF.uniformOfFintype F).bind fun c' => K R' c' := by
  relabel_uniform ((blindEquiv hg hsurj H pk R a m).trans (blindOutputEquiv G F))

end Helpers

/-! ### Single-Session Perfect Blindness -/

section SingleSession

variable {F G Salt M : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] [Fintype G]

/-- Single-session signer-view distinguishing game: draws uniform blinding scalars
`bf <- BlindFactor F`, forms `o = blindSchnorrBlind g pk R H a m bf`, and runs distinguisher `D`. -/
@[expose] public noncomputable def blindSchnorrSessionViewGame
    (g pk R : G) (H : BlindSchnorrDomain Salt G M → F) (a : Salt) (m : M)
    (D : BlindOutput G F → ProbComp Bool) : Game :=
  ProbComp.eval do
    let bf ← $ᵗ BlindFactor F
    D (blindSchnorrBlind g pk R H a m bf)

/-- Reference distinguishing game feeding a uniform `BlindOutput G F` sample to `D`. -/
@[expose] public noncomputable def uniformBlindOutputGame
    (D : BlindOutput G F → ProbComp Bool) : Game :=
  ProbComp.eval do
    let o ← $ᵗ BlindOutput G F
    D o

/-- **Single-Session Perfect Uniformity.** Whenever `k |-> k * g` is surjective, the signer's
single-session view `(R', c')` is identically distributed to uniform on `BlindOutput G F`,
independent of `pk`, `R`, `a`, `m`, and `H`. -/
public theorem blindSchnorrSessionViewGame_eq_uniform
    (g : G) (hsurj : Function.Surjective fun k : F => k • g)
    (pk R : G) (H : BlindSchnorrDomain Salt G M → F) (a : Salt) (m : M)
    (D : BlindOutput G F → ProbComp Bool) :
    blindSchnorrSessionViewGame g pk R H a m D = uniformBlindOutputGame D := by
  unfold blindSchnorrSessionViewGame uniformBlindOutputGame
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
  rcases eq_or_ne g 0 with rfl | hne
  · have hzero : ∀ x : G, x = 0 := fun x =>
      (hsurj x).elim fun k hk => hk ▸ smul_zero k
    have hcardG : Fintype.card G = 1 := Fintype.card_eq_one_iff.mpr ⟨0, hzero⟩
    let _ := hcardG
    have hleft : (PMF.uniformOfFintype (BlindFactor F)).bind
        (fun bf => ProbComp.eval (D (blindSchnorrBlind 0 pk R H a m bf))) =
        (PMF.uniformOfFintype F).bind fun c' => ProbComp.eval (D ⟨0, c'⟩) := by
      rw [← Probability.PMF.uniformOfFintype_map_equiv (blindFactorEquiv F).symm, PMF.bind_map]
      simp only [Function.comp_def, blindFactorEquiv, Equiv.coe_fn_symm_mk, blindSchnorrBlind,
        blindSchnorrNonce, blindSchnorrChallenge, hzero pk, hzero R, smul_zero, add_zero]
      have hprod : (PMF.uniformOfFintype (F × F)).bind
          (fun p => ProbComp.eval (D ⟨0, H (a, (0, 0, m)) + p.2⟩)) =
          (PMF.uniformOfFintype F).bind fun beta =>
            ProbComp.eval (D ⟨0, H (a, (0, 0, m)) + beta⟩) := by
        rw [show (fun p : F × F => ProbComp.eval (D ⟨0, H (a, (0, 0, m)) + p.2⟩)) =
            (fun beta => ProbComp.eval (D ⟨0, H (a, (0, 0, m)) + beta⟩)) ∘ Prod.snd from rfl,
          ← PMF.bind_map, Probability.PMF.uniformOfFintype_prod_map_snd]
      rw [hprod, show (fun beta => ProbComp.eval (D ⟨0, H (a, (0, 0, m)) + beta⟩)) =
          (fun c' => ProbComp.eval (D ⟨0, c'⟩)) ∘ Equiv.addLeft (H (a, (0, 0, m))) from rfl,
        ← PMF.bind_map, Probability.PMF.uniformOfFintype_map_equiv]
    have hright : (PMF.uniformOfFintype (BlindOutput G F)).bind (fun o => ProbComp.eval (D o)) =
        (PMF.uniformOfFintype F).bind fun c' => ProbComp.eval (D ⟨0, c'⟩) := by
      rw [← Probability.PMF.uniformOfFintype_map_equiv (blindOutputEquiv G F).symm, PMF.bind_map]
      simp only [Function.comp_def, blindOutputEquiv, Equiv.coe_fn_symm_mk]
      have heqG (p : G × F) : p.1 = 0 := hzero p.1
      simp_rw [heqG]
      rw [show (fun p : G × F => ProbComp.eval (D ⟨0, p.2⟩)) =
          (fun c' => ProbComp.eval (D ⟨0, c'⟩)) ∘ Prod.snd from rfl,
        ← PMF.bind_map, Probability.PMF.uniformOfFintype_prod_map_snd]
    exact hleft.trans hright.symm
  · rw [← Probability.PMF.uniformOfFintype_map_equiv (blindEquiv hne hsurj H pk R a m),
      PMF.bind_map]
    rfl

/-- Exact zero distinguishing advantage against uniform `BlindOutput G F`. -/
public theorem advantage_blindSchnorrSessionViewGame_eq_zero
    (g : G) (hsurj : Function.Surjective fun k : F => k • g)
    (pk R : G) (H : BlindSchnorrDomain Salt G M → F) (a : Salt) (m : M)
    (D : BlindOutput G F → ProbComp Bool) :
    Game.advantage (blindSchnorrSessionViewGame g pk R H a m D)
      (uniformBlindOutputGame D) = 0 := by
  rw [blindSchnorrSessionViewGame_eq_uniform g hsurj, Game.advantage_self]

omit [Fintype G] in
/-- Any two tuples `(pk, R, a, m, H)` induce indistinguishable single-session views. -/
public theorem advantage_blindSchnorrSessionView_pair_eq_zero [Finite G]
    (g : G) (hsurj : Function.Surjective fun k : F => k • g)
    (pk₀ pk₁ R₀ R₁ : G) (H₀ H₁ : BlindSchnorrDomain Salt G M → F)
    (a₀ a₁ : Salt) (m₀ m₁ : M) (D : BlindOutput G F → ProbComp Bool) :
    Game.advantage (blindSchnorrSessionViewGame g pk₀ R₀ H₀ a₀ m₀ D)
      (blindSchnorrSessionViewGame g pk₁ R₁ H₁ a₁ m₁ D) = 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [blindSchnorrSessionViewGame_eq_uniform g hsurj,
    blindSchnorrSessionViewGame_eq_uniform g hsurj, Game.advantage_self]

end SingleSession

/-! ### Parallel Two-Session Blindness Against Malicious Stateful Signers -/

/-- Unbounded stateful possibly-aborting malicious signer running two parallel Blind Schnorr
sessions. -/
public structure BlindSchnorrSigner (St₁ St₂ G F : Type) where
  /-- Round 1: emit initial commitments `(R0, R1)` and internal state `st1`. -/
  commit : ProbComp (St₁ × G × G)
  /-- Round 2: given `st1` and blinded challenges `(c'0, c'1)`, emit `(st2, s'0, s'1)`. -/
  respond : St₁ → F → F → ProbComp (St₂ × F × F)

/-- Complete view exposed to the distinguisher in the two-session blindness game. -/
public structure BlindSchnorrView (St₂ G F : Type) where
  /-- Signer commitment in session 0. -/
  R₀ : G
  /-- Signer commitment in session 1. -/
  R₁ : G
  /-- Blinded challenge sent to session 0. -/
  c'₀ : F
  /-- Blinded challenge sent to session 1. -/
  c'₁ : F
  /-- Final internal state output by the signer. -/
  st : St₂
  /-- Signer response in session 0. -/
  s'₀ : F
  /-- Signer response in session 1. -/
  s'₁ : F
  /-- Released signatures ordered as `(sig_m0, sig_m1)`, or `none` if either session failed. -/
  out : Option (Sig G F × Sig G F)

section TwoSession

variable {F G Salt M St₁ St₂ : Type} [Field F] [Fintype F]
  [AddCommGroup G] [Module F G] [DecidableEq G]

/-- Verify both signer transcripts and assemble `(sig_m0, sig_m1)` in canonical order, returning
`none` if either transcript fails `blindSchnorrVerifyBlind`. -/
@[expose] public def assembleBlindSchnorrOut
    (g pk R₀ R₁ : G) (c'₀ c'₁ s'₀ s'₁ : F)
    (bf₀ bf₁ : BlindFactor F) (b : Bool) : Option (Sig G F × Sig G F) :=
  if blindSchnorrVerifyBlind g pk R₀ c'₀ s'₀ &&
      blindSchnorrVerifyBlind g pk R₁ c'₁ s'₁ then
    let sig₀ := blindSchnorrUnblind g pk R₀ s'₀ bf₀
    let sig₁ := blindSchnorrUnblind g pk R₁ s'₁ bf₁
    some (if b then (sig₁, sig₀) else (sig₀, sig₁))
  else none

/-- Parallel two-session Blind Schnorr blindness experiment against a malicious stateful signer.
For `b = false`, session 0 signs `(a0, m0)` and session 1 signs `(a1, m1)`; for `b = true`, the
order is swapped. Both signatures are released in `(m0, m1)` order iff both sessions verify. -/
@[expose] public noncomputable def blindSchnorrBlindnessGame
    (g : G) (H : BlindSchnorrDomain Salt G M → F) (pk : G)
    (a₀ a₁ : Salt) (m₀ m₁ : M)
    (signer : BlindSchnorrSigner St₁ St₂ G F)
    (D : BlindSchnorrView St₂ G F → ProbComp Bool) (b : Bool) : Game :=
  ProbComp.eval do
    let (st₁, R₀, R₁) ← signer.commit
    let bf₀ ← $ᵗ BlindFactor F
    let bf₁ ← $ᵗ BlindFactor F
    let c'₀ := blindSchnorrChallenge g pk R₀ H (if b then a₁ else a₀) (if b then m₁ else m₀) bf₀
    let c'₁ := blindSchnorrChallenge g pk R₁ H (if b then a₀ else a₁) (if b then m₀ else m₁) bf₁
    let (st₂, s'₀, s'₁) ← signer.respond st₁ c'₀ c'₁
    D ⟨R₀, R₁, c'₀, c'₁, st₂, s'₀, s'₁,
      assembleBlindSchnorrOut g pk R₀ R₁ c'₀ c'₁ s'₀ s'₁ bf₀ bf₁ b⟩

omit [Fintype F] in
private theorem assemble_eq_validSig {g : G} (hg : g ≠ 0)
    (hsurj : Function.Surjective fun k : F => k • g)
    (H : BlindSchnorrDomain Salt G M → F) (pk R₀ R₁ : G)
    (a₀ a₁ : Salt) (m₀ m₁ : M) (s'₀ s'₁ : F)
    (bf₀ bf₁ : BlindFactor F) (b : Bool) :
    assembleBlindSchnorrOut g pk R₀ R₁
        (blindSchnorrChallenge g pk R₀ H (if b then a₁ else a₀) (if b then m₁ else m₀) bf₀)
        (blindSchnorrChallenge g pk R₁ H (if b then a₀ else a₁) (if b then m₀ else m₁) bf₁)
        s'₀ s'₁ bf₀ bf₁ b =
      if blindSchnorrVerifyBlind g pk R₀
            (blindSchnorrChallenge g pk R₀ H (if b then a₁ else a₀) (if b then m₁ else m₀) bf₀)
            s'₀ &&
          blindSchnorrVerifyBlind g pk R₁
            (blindSchnorrChallenge g pk R₁ H (if b then a₀ else a₁) (if b then m₀ else m₁) bf₁)
            s'₁ then
        some (if b then
          (validSig hg hsurj H pk a₀ m₀ (blindSchnorrNonce g pk R₁ bf₁),
            validSig hg hsurj H pk a₁ m₁ (blindSchnorrNonce g pk R₀ bf₀))
        else
          (validSig hg hsurj H pk a₀ m₀ (blindSchnorrNonce g pk R₀ bf₀),
            validSig hg hsurj H pk a₁ m₁ (blindSchnorrNonce g pk R₁ bf₁)))
      else none := by
  cases b <;>
    simp only [assembleBlindSchnorrOut, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs with h <;> try rfl
  all_goals
    obtain ⟨h₀, h₁⟩ := Bool.and_eq_true_iff.mp h
    rw [eq_validSig_of_verify hg hsurj H pk _ _ ((blindSchnorrVerify_unblind_iff ..).trans h₀),
      eq_validSig_of_verify hg hsurj H pk _ _ ((blindSchnorrVerify_unblind_iff ..).trans h₁)]
    rfl

private theorem uniform_bind_pair_eq {F : Type} [Field F] [Fintype F] :
    PMF.uniformOfFintype (F × F) =
      (PMF.uniformOfFintype F).bind fun α => (PMF.uniformOfFintype F).map fun t => (α, t) := by
  ext ⟨α, t⟩
  simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, Fintype.card_prod,
    Nat.cast_mul, tsum_fintype]
  rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))]
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single t]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  · intro x _ hne
    simp [Ne.symm hne]
  · intro h
    exact absurd (Finset.mem_univ α) h

private theorem bind_bf_shift_zero {F : Type} [Field F] [Fintype F]
    (β : F) (K : F → F → PMF Bool) :
    (PMF.uniformOfFintype (BlindFactor F)).bind (fun bf => K (β + bf.beta) bf.alpha) =
      (PMF.uniformOfFintype F).bind fun c' => (PMF.uniformOfFintype F).bind fun α => K c' α := by
  rw [← Probability.PMF.uniformOfFintype_map_equiv (blindFactorEquiv F).symm, PMF.bind_map]
  simp only [Function.comp_def, blindFactorEquiv, Equiv.coe_fn_symm_mk, uniform_bind_pair_eq,
    PMF.bind_bind, PMF.bind_map]
  rw [PMF.bind_comm]
  rw [show (fun b => (PMF.uniformOfFintype F).bind fun a => K (β + b) a) =
      (fun c' => (PMF.uniformOfFintype F).bind fun a => K c' a) ∘ Equiv.addLeft β from rfl,
    ← PMF.bind_map, Probability.PMF.uniformOfFintype_map_equiv]

private theorem bind_shift_pair_comm {F St₂ : Type} [Field F] [Fintype F]
    (ν : PMF (St₂ × F × F)) (K : St₂ × F × F → F → F → PMF Bool) :
    ((PMF.uniformOfFintype F).bind fun α₀ => (PMF.uniformOfFintype F).bind fun α₁ =>
      ν.bind fun (st₂, s'₀, s'₁) => K (st₂, s'₀, s'₁) (s'₀ + α₀) (s'₁ + α₁)) =
    ν.bind fun (st₂, s'₀, s'₁) =>
      (PMF.uniformOfFintype F).bind fun u₀ => (PMF.uniformOfFintype F).bind fun u₁ =>
        K (st₂, s'₀, s'₁) u₀ u₁ := by
  have hshift (s : F) (L : F → PMF Bool) :
      (PMF.uniformOfFintype F).bind (fun α => L (s + α)) = (PMF.uniformOfFintype F).bind L := by
    rw [show (fun α => L (s + α)) = L ∘ Equiv.addLeft s from rfl, ← PMF.bind_map,
      Probability.PMF.uniformOfFintype_map_equiv]
  rw [PMF.bind_comm, show ((PMF.uniformOfFintype F).bind fun α₁ =>
      (PMF.uniformOfFintype F).bind fun α₀ =>
        ν.bind fun (st₂, s'₀, s'₁) => K (st₂, s'₀, s'₁) (s'₀ + α₀) (s'₁ + α₁)) =
    (PMF.uniformOfFintype F).bind fun α₁ =>
      ν.bind fun (st₂, s'₀, s'₁) =>
        (PMF.uniformOfFintype F).bind fun α₀ => K (st₂, s'₀, s'₁) (s'₀ + α₀) (s'₁ + α₁) from
      congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind ν) (funext fun ⟨st₂, s'₀, s'₁⟩ => ?_)
  dsimp only
  rw [PMF.bind_comm, hshift s'₀ (fun u₀ => (PMF.uniformOfFintype F).bind fun a =>
    K (st₂, s'₀, s'₁) u₀ (s'₁ + a))]
  exact congrArg (PMF.bind _) (funext fun u₀ => hshift s'₁ (K (st₂, s'₀, s'₁) u₀))

private theorem blindness_zero_eq (H : BlindSchnorrDomain Salt G M → F) (pk : G)
    (hzero : ∀ x : G, x = 0) (a₀ a₁ : Salt) (m₀ m₁ : M)
    (signer : BlindSchnorrSigner St₁ St₂ G F)
    (D : BlindSchnorrView St₂ G F → ProbComp Bool) (b : Bool) :
    blindSchnorrBlindnessGame 0 H pk a₀ a₁ m₀ m₁ signer D b =
      (ProbComp.eval signer.commit).bind fun (st₁, R₀, R₁) =>
        (PMF.uniformOfFintype F).bind fun c'₀ =>
          (PMF.uniformOfFintype F).bind fun c'₁ =>
            (ProbComp.eval (signer.respond st₁ c'₀ c'₁)).bind fun (st₂, s'₀, s'₁) =>
              (PMF.uniformOfFintype F).bind fun u₀ =>
                (PMF.uniformOfFintype F).bind fun u₁ =>
                  ProbComp.eval (D ⟨R₀, R₁, c'₀, c'₁, st₂, s'₀, s'₁,
                    some (⟨0, u₀⟩, ⟨0, u₁⟩)⟩) := by
  unfold blindSchnorrBlindnessGame
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, blindSchnorrChallenge,
    blindSchnorrNonce, blindSchnorrUnblind, assembleBlindSchnorrOut, blindSchnorrVerifyBlind,
    hzero pk, smul_zero, add_zero]
  refine congrArg (PMF.bind _) (funext fun ⟨st₁, R₀, R₁⟩ => ?_)
  dsimp only
  simp only [hzero R₀, hzero R₁, decide_true, Bool.and_self, ↓reduceIte]
  let c₀ := H (if b then a₁ else a₀, (0, 0, if b then m₁ else m₀))
  let c₁ := H (if b then a₀ else a₁, (0, 0, if b then m₀ else m₁))
  rw [bind_bf_shift_zero c₀ fun c'₀ α₀ =>
    (PMF.uniformOfFintype (BlindFactor F)).bind fun bf₁ =>
      (ProbComp.eval (signer.respond st₁ c'₀ (c₁ + bf₁.beta))).bind fun (st₂, s'₀, s'₁) =>
        ProbComp.eval (D ⟨0, 0, c'₀, c₁ + bf₁.beta, st₂, s'₀, s'₁,
          some (if b then (⟨0, s'₁ + bf₁.alpha⟩, ⟨0, s'₀ + α₀⟩)
            else (⟨0, s'₀ + α₀⟩, ⟨0, s'₁ + bf₁.alpha⟩))⟩)]
  refine congrArg (PMF.bind _) (funext fun c'₀ => ?_)
  rw [PMF.bind_comm]
  rw [bind_bf_shift_zero c₁ fun c'₁ α₁ =>
    (PMF.uniformOfFintype F).bind fun α₀ =>
      (ProbComp.eval (signer.respond st₁ c'₀ c'₁)).bind fun (st₂, s'₀, s'₁) =>
        ProbComp.eval (D ⟨0, 0, c'₀, c'₁, st₂, s'₀, s'₁,
          some (if b then (⟨0, s'₁ + α₁⟩, ⟨0, s'₀ + α₀⟩)
            else (⟨0, s'₀ + α₀⟩, ⟨0, s'₁ + α₁⟩))⟩)]
  refine congrArg (PMF.bind _) (funext fun c'₁ => ?_)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [PMF.bind_comm]
    exact bind_shift_pair_comm _ fun (st₂, s'₀, s'₁) u₀ u₁ =>
      ProbComp.eval (D ⟨0, 0, c'₀, c'₁, st₂, s'₀, s'₁, some (⟨0, u₀⟩, ⟨0, u₁⟩)⟩)
  · simp only [↓reduceIte]
    rw [PMF.bind_comm]
    refine (bind_shift_pair_comm _ fun (st₂, s'₀, s'₁) u₁ u₀ =>
      ProbComp.eval (D ⟨0, 0, c'₀, c'₁, st₂, s'₀, s'₁, some (⟨0, u₀⟩, ⟨0, u₁⟩)⟩)).trans ?_
    exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)

private theorem blindness_nz_eq [Fintype G] {g : G} (hg : g ≠ 0)
    (hsurj : Function.Surjective fun k : F => k • g)
    (H : BlindSchnorrDomain Salt G M → F) (pk : G) (a₀ a₁ : Salt) (m₀ m₁ : M)
    (signer : BlindSchnorrSigner St₁ St₂ G F)
    (D : BlindSchnorrView St₂ G F → ProbComp Bool) (b : Bool) :
    blindSchnorrBlindnessGame g H pk a₀ a₁ m₀ m₁ signer D b =
      (ProbComp.eval signer.commit).bind fun (st₁, R₀, R₁) =>
        (PMF.uniformOfFintype G).bind fun R'₀ =>
          (PMF.uniformOfFintype G).bind fun R'₁ =>
            (PMF.uniformOfFintype F).bind fun c'₀ =>
              (PMF.uniformOfFintype F).bind fun c'₁ =>
                (ProbComp.eval (signer.respond st₁ c'₀ c'₁)).bind fun (st₂, s'₀, s'₁) =>
                  ProbComp.eval (D ⟨R₀, R₁, c'₀, c'₁, st₂, s'₀, s'₁,
                    if blindSchnorrVerifyBlind g pk R₀ c'₀ s'₀ &&
                        blindSchnorrVerifyBlind g pk R₁ c'₁ s'₁ then
                      some (validSig hg hsurj H pk a₀ m₀ R'₀, validSig hg hsurj H pk a₁ m₁ R'₁)
                    else none⟩) := by
  unfold blindSchnorrBlindnessGame
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun ⟨st₁, R₀, R₁⟩ => ?_)
  dsimp only
  let body (R'₀ R'₁ : G) (c'₀ c'₁ : F) : PMF Bool :=
    (ProbComp.eval (signer.respond st₁ c'₀ c'₁)).bind fun (st₂, s'₀, s'₁) =>
      ProbComp.eval (D ⟨R₀, R₁, c'₀, c'₁, st₂, s'₀, s'₁,
        if blindSchnorrVerifyBlind g pk R₀ c'₀ s'₀ &&
            blindSchnorrVerifyBlind g pk R₁ c'₁ s'₁ then
          some (if b then
            (validSig hg hsurj H pk a₀ m₀ R'₁, validSig hg hsurj H pk a₁ m₁ R'₀)
          else
            (validSig hg hsurj H pk a₀ m₀ R'₀, validSig hg hsurj H pk a₁ m₁ R'₁))
        else none⟩)
  have hrew : (PMF.uniformOfFintype (BlindFactor F)).bind (fun bf₀ =>
      (PMF.uniformOfFintype (BlindFactor F)).bind fun bf₁ =>
        (ProbComp.eval (signer.respond st₁
          (blindSchnorrChallenge g pk R₀ H (if b then a₁ else a₀) (if b then m₁ else m₀) bf₀)
          (blindSchnorrChallenge g pk R₁ H (if b then a₀ else a₁) (if b then m₀ else m₁) bf₁))).bind
          fun (st₂, s'₀, s'₁) =>
            let c'₀ := blindSchnorrChallenge g pk R₀ H
              (if b then a₁ else a₀) (if b then m₁ else m₀) bf₀
            let c'₁ := blindSchnorrChallenge g pk R₁ H
              (if b then a₀ else a₁) (if b then m₀ else m₁) bf₁
            ProbComp.eval (D ⟨R₀, R₁, c'₀, c'₁, st₂, s'₀, s'₁,
              assembleBlindSchnorrOut g pk R₀ R₁ c'₀ c'₁ s'₀ s'₁ bf₀ bf₁ b⟩)) =
      (PMF.uniformOfFintype G).bind fun R'₀ =>
        (PMF.uniformOfFintype G).bind fun R'₁ =>
          (PMF.uniformOfFintype F).bind fun c'₀ =>
            (PMF.uniformOfFintype F).bind fun c'₁ => body R'₀ R'₁ c'₀ c'₁ := by
    trans (PMF.uniformOfFintype (BlindFactor F)).bind fun bf₀ =>
      (PMF.uniformOfFintype (BlindFactor F)).bind fun bf₁ =>
        body (blindSchnorrNonce g pk R₀ bf₀) (blindSchnorrNonce g pk R₁ bf₁)
          (blindSchnorrChallenge g pk R₀ H (if b then a₁ else a₀) (if b then m₁ else m₀) bf₀)
          (blindSchnorrChallenge g pk R₁ H (if b then a₀ else a₁) (if b then m₀ else m₁) bf₁)
    · refine congrArg (PMF.bind _) (funext fun bf₀ =>
        congrArg (PMF.bind _) (funext fun bf₁ =>
          congrArg (PMF.bind _) (funext fun ⟨st₂, s'₀, s'₁⟩ =>
            congrArg (fun o => ProbComp.eval (D ⟨R₀, R₁,
              blindSchnorrChallenge g pk R₀ H (if b then a₁ else a₀) (if b then m₁ else m₀) bf₀,
              blindSchnorrChallenge g pk R₁ H (if b then a₀ else a₁) (if b then m₀ else m₁) bf₁,
              st₂, s'₀, s'₁, o⟩))
              (assemble_eq_validSig hg hsurj H pk R₀ R₁ a₀ a₁ m₀ m₁ s'₀ s'₁ bf₀ bf₁ b))))
    rw [bind_blindFactor_eq_uniform_prod hg hsurj H pk R₀
      (if b then a₁ else a₀) (if b then m₁ else m₀)
      (fun R'₀ c'₀ => (PMF.uniformOfFintype (BlindFactor F)).bind fun bf₁ =>
        body R'₀ (blindSchnorrNonce g pk R₁ bf₁) c'₀
          (blindSchnorrChallenge g pk R₁ H (if b then a₀ else a₁) (if b then m₀ else m₁) bf₁))]
    pmf_swap with R'₀ c'₀
    exact bind_blindFactor_eq_uniform_prod hg hsurj H pk R₁
      (if b then a₀ else a₁) (if b then m₀ else m₁) fun R'₁ c'₁ => body R'₀ R'₁ c'₀ c'₁
  rw [hrew]
  cases b
  · simp only [body, Bool.false_eq_true, ↓reduceIte]
  · simp only [body, ↓reduceIte]
    exact PMF.bind_comm _ _ _

/-- **Parallel Two-Session Perfect Blindness.** For every surjective `k |-> k * g`, every
(possibly adversarial) public key `pk`, every pair of salts `(a0, a1)` and messages `(m0, m1)`,
every oracle table `H`, every unbounded malicious stateful signer, and every distinguisher `D`,
both session orders produce the exact same output distribution. -/
public theorem blindSchnorrBlindnessGame_false_eq_true
    (g : G) (hsurj : Function.Surjective fun k : F => k • g)
    (H : BlindSchnorrDomain Salt G M → F) (pk : G) (a₀ a₁ : Salt) (m₀ m₁ : M)
    (signer : BlindSchnorrSigner St₁ St₂ G F)
    (D : BlindSchnorrView St₂ G F → ProbComp Bool) :
    blindSchnorrBlindnessGame g H pk a₀ a₁ m₀ m₁ signer D false =
      blindSchnorrBlindnessGame g H pk a₀ a₁ m₀ m₁ signer D true := by
  rcases eq_or_ne g 0 with rfl | hne
  · have hzero : ∀ x : G, x = 0 := fun x => (hsurj x).elim fun k hk => hk ▸ smul_zero k
    rw [blindness_zero_eq H pk hzero a₀ a₁ m₀ m₁ signer D false,
      blindness_zero_eq H pk hzero a₀ a₁ m₀ m₁ signer D true]
  · let _ : Fintype G := Fintype.ofBijective _ (bijective_smul_of_surj_ne_zero hne hsurj)
    rw [blindness_nz_eq hne hsurj H pk a₀ a₁ m₀ m₁ signer D false,
      blindness_nz_eq hne hsurj H pk a₀ a₁ m₀ m₁ signer D true]

/-- **Exact Zero Blindness Advantage.** Every malicious stateful signer has distinguishing
advantage `0` in `blindSchnorrBlindnessGame`. -/
public theorem advantage_blindSchnorrBlindnessGame_eq_zero
    (g : G) (hsurj : Function.Surjective fun k : F => k • g)
    (H : BlindSchnorrDomain Salt G M → F) (pk : G) (a₀ a₁ : Salt) (m₀ m₁ : M)
    (signer : BlindSchnorrSigner St₁ St₂ G F)
    (D : BlindSchnorrView St₂ G F → ProbComp Bool) :
    Game.advantage (blindSchnorrBlindnessGame g H pk a₀ a₁ m₀ m₁ signer D false)
      (blindSchnorrBlindnessGame g H pk a₀ a₁ m₀ m₁ signer D true) = 0 := by
  rw [blindSchnorrBlindnessGame_false_eq_true g hsurj, Game.advantage_self]

/-- Non-vacuity witness for `blindSchnorrBlindnessGame`: an honest signer causes the
acceptance-checking distinguisher `fun v => pure v.out.isSome` to output `true` with exact
probability `1`. -/
public theorem succProbability_blindSchnorrBlindnessGame_honest_eq_one
    (g : G) (H : BlindSchnorrDomain Salt G M → F) (sk : Fˣ) (k₀ k₁ : F)
    (a₀ a₁ : Salt) (m₀ m₁ : M) (b : Bool) :
    Game.succProbability (blindSchnorrBlindnessGame g H ((sk : F) • g) a₀ a₁ m₀ m₁
      ⟨pure ((), k₀ • g, k₁ • g),
        fun _ c'₀ c'₁ => pure ((), blindSchnorrSign sk k₀ c'₀, blindSchnorrSign sk k₁ c'₁)⟩
      (fun v => pure v.out.isSome) b) = 1 := by
  have h : blindSchnorrBlindnessGame g H ((sk : F) • g) a₀ a₁ m₀ m₁
      ⟨pure ((), k₀ • g, k₁ • g),
        fun _ c'₀ c'₁ => pure ((), blindSchnorrSign sk k₀ c'₀, blindSchnorrSign sk k₁ c'₁)⟩
      (fun v => pure v.out.isSome) b = PMF.pure true := by
    unfold blindSchnorrBlindnessGame
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind,
      assembleBlindSchnorrOut, blindSchnorrVerifyBlind_honest, Bool.and_self, ↓reduceIte,
      Option.isSome_some, PMF.bind_const]
  rw [h]
  simp [Game.succProbability]

end TwoSession

/-! ### Non-Vacuity Witnesses for Single-Session Games -/

private example :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    Game.succProbability (blindSchnorrSessionViewGame (F := ZMod 5) (G := ZMod 5)
      (Salt := Unit) (M := Unit) 1 1 0 (fun _ => 0) () () fun _ => pure true) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  simp [blindSchnorrSessionViewGame, Game.succProbability]

private example :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    Game.succProbability (uniformBlindOutputGame (F := ZMod 5) (G := ZMod 5)
      fun _ => pure true) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  simp [uniformBlindOutputGame, Game.succProbability]

end Cslib.Crypto.AIROM.SaltedBlindSchnorr
