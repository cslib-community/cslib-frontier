/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.ElGamal.Algebra
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear

/-!
# Equal plaintexts under two ElGamal keys

A `DualKeyEqualPlaintextsStatement` consists of two ElGamal public keys `u₀, u₁` and ciphertexts
`ct₀ = (v₀, e₀)`, `ct₁ = (v₁, e₁)`. A witness `(r₀, r₁)` for `dualKeyEqualPlaintextsRel g`
satisfies `r₀ • g = v₀`, `r₁ • g = v₁` and `r₀ • u₀ - r₁ • u₁ = e₀ - e₁`; equivalently both
ciphertexts are ElGamal encryptions (`Cslib.Crypto.ElGamal.encrypt`) of one common message under
their own keys (`dualKeyEqualPlaintextsRel_iff`). This is the two-key case of the ElGamal
equal-plaintexts relations of [BonehShoup2023], §20.2 (tracked in #5767, item (F)), and the
statement proved by a Naor–Yung double-encryption sender ([NaorYung1990]) when both component
encryptions are ElGamal. The one-key case is `Cslib.Crypto.Protocols.SigmaProtocol.equalPlaintexts`.

The witness map `(r₀, r₁) ↦ (r₀ • g, r₁ • g, r₀ • u₀ - r₁ • u₁)` is `ZMod q`-linear, so the
protocol is the generic linear Sigma protocol `SigmaProtocol.linear` (a Chaum–Pedersen-style
proof, [ChaumPedersen1992]).

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.DualKeyEqualPlaintextsStatement`: the statement.
* `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintextsRel`: the relation.
* `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintextsPsi`,
  `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintextsTarget`: the linear witness map and
  the statement target.
* `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintexts`: the Sigma protocol.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintextsRel_iff`: a statement has a witness
  iff its two ciphertexts encrypt one common message under the two keys.
* `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintextsRel_encrypt`: honest encryptions of
  one message satisfy the relation with the two encryption exponents as witness.
* `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintexts_complete`,
  `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintexts_specialSoundness`,
  `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintexts_specialHVZK`: completeness, special
  soundness (prime `q`) and special HVZK.

## Scope

* `dualKeyEqualPlaintexts_specialSoundness` and `dualKeyEqualPlaintexts_specialHVZK` are the
  library's `SigmaProtocol.SpecialSoundness` and `SigmaProtocol.SpecialHVZK`; they do not certify
  the efficiency of the extractor `linearExtract` or of the simulator `linearSimulate`
  (`EfficientSpecialSoundness`, `EfficientSpecialHVZK` are separate).
* `dualKeyEqualPlaintexts_advantage_fiatShamirNIZKRealGame_simGame_le` and
  `dualKeyEqualPlaintexts_fiatShamirNIZK_soundness_le` are concrete single-instance steps toward
  [BonehShoup2023], Theorems 20.3 and 20.2 (not the cited results): the zero-knowledge simulator
  has no efficiency claim (#5293) and no asymptotic family statement is made.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], §20.2–20.3.
* [M. Naor, M. Yung, *Public-key cryptosystems provably secure against chosen ciphertext
  attacks*][NaorYung1990].
* [D. Chaum, T. P. Pedersen, *Wallet databases with observers*][ChaumPedersen1992].
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Cslib.Crypto

/-- A two-key equal-plaintexts statement: ElGamal public keys `u₀, u₁` and ciphertexts
`ct₀ = (v₀, e₀)`, `ct₁ = (v₁, e₁)`. -/
@[ext] structure DualKeyEqualPlaintextsStatement (G : Type) where
  /-- Public key of the first encryption. -/
  u₀ : G
  /-- Public key of the second encryption. -/
  u₁ : G
  /-- First ciphertext `(v₀, e₀)`. -/
  ct₀ : G × G
  /-- Second ciphertext `(v₁, e₁)`. -/
  ct₁ : G × G
  deriving DecidableEq

section DualKeyEqualPlaintexts

variable {q : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- The two-key equal-plaintexts relation: a witness `(r₀, r₁)` for a statement `y` satisfies
`r₀ • g = v₀`, `r₁ • g = v₁` and `r₀ • u₀ - r₁ • u₁ = e₀ - e₁`. -/
@[expose] def dualKeyEqualPlaintextsRel (g : G) (w : ZMod q × ZMod q)
    (y : DualKeyEqualPlaintextsStatement G) : Prop :=
  w.1 • g = y.ct₀.fst ∧ w.2 • g = y.ct₁.fst ∧ w.1 • y.u₀ - w.2 • y.u₁ = y.ct₀.snd - y.ct₁.snd

instance [DecidableEq G] (g : G) (w : ZMod q × ZMod q) (y : DualKeyEqualPlaintextsStatement G) :
    Decidable (dualKeyEqualPlaintextsRel g w y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Honest ElGamal encryptions of one message `m` under keys `u₀, u₁` with exponents `r₀, r₁`
satisfy the relation with witness `(r₀, r₁)`. -/
theorem dualKeyEqualPlaintextsRel_encrypt (g u₀ u₁ m : G) (r₀ r₁ : ZMod q) :
    dualKeyEqualPlaintextsRel g (r₀, r₁)
      ⟨u₀, u₁, ElGamal.encrypt g u₀ m r₀, ElGamal.encrypt g u₁ m r₁⟩ :=
  ⟨rfl, rfl, by simp only [ElGamal.encrypt, add_sub_add_right_eq_sub]⟩

/-- A statement has a witness iff its two ciphertexts are ElGamal encryptions of one common
message `m` under its keys `u₀` and `u₁`. -/
theorem dualKeyEqualPlaintextsRel_iff (g : G) (y : DualKeyEqualPlaintextsStatement G) :
    (∃ w : ZMod q × ZMod q, dualKeyEqualPlaintextsRel g w y) ↔
      ∃ (m : G) (r₀ r₁ : ZMod q),
        y.ct₀ = ElGamal.encrypt g y.u₀ m r₀ ∧ y.ct₁ = ElGamal.encrypt g y.u₁ m r₁ := by
  constructor
  · rintro ⟨⟨r₀, r₁⟩, h0, h1, hdiff⟩
    refine ⟨y.ct₀.snd - r₀ • y.u₀, r₀, r₁, Prod.ext h0.symm (add_sub_cancel _ _).symm,
      Prod.ext h1.symm ?_⟩
    have h : r₁ • y.u₁ + (y.ct₀.snd - r₀ • y.u₀) =
        y.ct₀.snd - (r₀ • y.u₀ - r₁ • y.u₁) := by abel
    change y.ct₁.snd = r₁ • y.u₁ + (y.ct₀.snd - r₀ • y.u₀)
    rw [h, hdiff, sub_sub_cancel]
  · rintro ⟨m, r₀, r₁, h0, h1⟩
    refine ⟨(r₀, r₁), ?_⟩
    obtain ⟨u₀, u₁, ct₀, ct₁⟩ := y
    simp only at h0 h1
    subst h0 h1
    exact dualKeyEqualPlaintextsRel_encrypt g u₀ u₁ m r₀ r₁

/-- The statement-dependent `ZMod q`-linear witness map
`(r₀, r₁) ↦ (r₀ • g, r₁ • g, r₀ • u₀ - r₁ • u₁)`. -/
@[expose] def dualKeyEqualPlaintextsPsi (g : G) (y : DualKeyEqualPlaintextsStatement G) :
    (ZMod q × ZMod q) →ₗ[ZMod q] (G × G × G) where
  toFun w := (w.1 • g, w.2 • g, w.1 • y.u₀ - w.2 • y.u₁)
  map_add' w₁ w₂ := by
    refine Prod.ext (add_smul _ _ _) (Prod.ext (add_smul _ _ _) ?_)
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel
  map_smul' c w := by
    refine Prod.ext (smul_assoc c w.1 g) (Prod.ext (smul_assoc c w.2 g) ?_)
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_sub, smul_assoc]

/-- The statement target `(v₀, v₁, e₀ - e₁)`. -/
@[expose] def dualKeyEqualPlaintextsTarget (y : DualKeyEqualPlaintextsStatement G) : G × G × G :=
  (y.ct₀.fst, y.ct₁.fst, y.ct₀.snd - y.ct₁.snd)

private theorem dualKeyPsi_eq_target_iff (g : G) (w : ZMod q × ZMod q)
    (y : DualKeyEqualPlaintextsStatement G) :
    dualKeyEqualPlaintextsPsi g y w = dualKeyEqualPlaintextsTarget y ↔
      dualKeyEqualPlaintextsRel g w y := by
  simp [dualKeyEqualPlaintextsPsi, dualKeyEqualPlaintextsTarget, dualKeyEqualPlaintextsRel,
    Prod.ext_iff]

/-- If `r ↦ r • g` is injective, the witness map is injective, so a statement has at most one
witness. -/
theorem dualKeyEqualPlaintextsPsi_injective {g : G}
    (hg : Function.Injective fun r : ZMod q => r • g) (y : DualKeyEqualPlaintextsStatement G) :
    Function.Injective (dualKeyEqualPlaintextsPsi (q := q) g y) := fun w₁ w₂ h => by
  simp only [dualKeyEqualPlaintextsPsi, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at h
  exact Prod.ext (hg h.1) (hg h.2.1)

variable [NeZero q] {C : Type} [DecidableEq G]

/-- The two-key equal-plaintexts Sigma protocol: `SigmaProtocol.linear` of the witness map
`dualKeyEqualPlaintextsPsi g` with target `dualKeyEqualPlaintextsTarget` and challenge embedding
`ι : C ↪ ZMod q`. -/
@[expose] noncomputable def dualKeyEqualPlaintexts (ι : C ↪ ZMod q) (g : G) :
    SigmaProtocol (ZMod q × ZMod q) (DualKeyEqualPlaintextsStatement G) (G × G × G) C
      (ZMod q × ZMod q) :=
  SigmaProtocol.linear (dualKeyEqualPlaintextsPsi g) dualKeyEqualPlaintextsTarget ι

/-- Completeness of `dualKeyEqualPlaintexts`. -/
theorem dualKeyEqualPlaintexts_complete {ι : C ↪ ZMod q} {g : G} :
    (dualKeyEqualPlaintexts ι g).Complete (dualKeyEqualPlaintextsRel g) :=
  (linear_complete _ _ ι).mono fun w y h => (dualKeyPsi_eq_target_iff g w y).mpr h

/-- Special soundness of `dualKeyEqualPlaintexts` for prime `q` (no efficiency claim on the
extractor `linearExtract`). -/
theorem dualKeyEqualPlaintexts_specialSoundness [Fact q.Prime] {ι : C ↪ ZMod q} {g : G} :
    (dualKeyEqualPlaintexts ι g).SpecialSoundness (dualKeyEqualPlaintextsRel (q := q) g)
      (linearExtract ι) :=
  (linear_specialSoundness _ _ ι).mono fun w y h => (dualKeyPsi_eq_target_iff g w y).mp h

/-- Special honest-verifier zero knowledge of `dualKeyEqualPlaintexts` (no efficiency claim on the
simulator `linearSimulate`). -/
theorem dualKeyEqualPlaintexts_specialHVZK {ι : C ↪ ZMod q} {g : G} :
    (dualKeyEqualPlaintexts ι g).SpecialHVZK (dualKeyEqualPlaintextsRel g)
      (linearSimulate (dualKeyEqualPlaintextsPsi g) dualKeyEqualPlaintextsTarget ι) :=
  (linear_specialHVZK _ _ ι).mono fun w y h => (dualKeyPsi_eq_target_iff g w y).mpr h

/-- Concrete single-instance step toward [BonehShoup2023], Theorem 20.3 (not the cited result; the
simulator has no efficiency claim, #5293): when `r ↦ r • g` is injective, every distinguisher
making at most `Qp` prover and `Qro` random-oracle calls separates real Fiat–Shamir proofs of
`dualKeyEqualPlaintextsRel` from simulated ones with advantage at most `Qp * (Qp + Qro) / q ^ 2`. -/
theorem dualKeyEqualPlaintexts_advantage_fiatShamirNIZKRealGame_simGame_le [Fintype C] [Nonempty C]
    {ι : C ↪ ZMod q} {g : G} (hg : Function.Injective fun r : ZMod q => r • g)
    {D : OracleComp (NIZKDistinguisherSpec (ZMod q × ZMod q) (DualKeyEqualPlaintextsStatement G)
      (G × G × G) C (ZMod q × ZMod q)) Bool} {Qp Qro : ℕ} (hD : NIZKCallBounded D Qp Qro) :
    (Game.advantage
      (fiatShamirNIZKRealGame (dualKeyEqualPlaintexts ι g)
        (fun w y => decide (dualKeyEqualPlaintextsRel g w y)) D)
      (fiatShamirNIZKSimGame
        (linearSimulate (dualKeyEqualPlaintextsPsi g) dualKeyEqualPlaintextsTarget ι)
        (fun w y => decide (dualKeyEqualPlaintextsRel g w y)) D) : ℝ) ≤
      Qp * (Qp + Qro) / (q : ℝ) ^ 2 := by
  have h := NNReal.coe_le_coe.mpr
    (advantage_fiatShamirNIZKRealGame_simGame_le
      (fun w y hv => (dualKeyPsi_eq_target_iff g w y).mpr (of_decide_eq_true hv))
      (linear_specialHVZK (dualKeyEqualPlaintextsPsi g) dualKeyEqualPlaintextsTarget ι)
      (linear_unpredictableCommitments_of_injective _ _ ι
        fun _ y _ => dualKeyEqualPlaintextsPsi_injective hg y) hD)
  unfold dualKeyEqualPlaintexts
  simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_inv, NNReal.coe_natCast,
    Fintype.card_prod, ZMod.card, Nat.cast_mul, sq, div_eq_mul_inv] using h

/-- Concrete single-statement step toward [BonehShoup2023], Theorem 20.2 (not the cited result):
for prime `q` and a statement whose ciphertexts do not encrypt a common message under its keys,
every prover making at most `Qro` random-oracle queries makes the Fiat–Shamir verifier accept with
probability at most `(Qro + 1) / |C|`. -/
theorem dualKeyEqualPlaintexts_fiatShamirNIZK_soundness_le [Fact q.Prime] [Fintype C] [Nonempty C]
    {ι : C ↪ ZMod q} {g : G} {y : DualKeyEqualPlaintextsStatement G}
    (hy : ¬ ∃ (m : G) (r₀ r₁ : ZMod q),
      y.ct₀ = ElGamal.encrypt g y.u₀ m r₀ ∧ y.ct₁ = ElGamal.encrypt g y.u₁ m r₁)
    (A : NIZKProver (DualKeyEqualPlaintextsStatement G) (G × G × G) C (ZMod q × ZMod q))
    {Qro : ℕ} (hQro : ∀ s, OracleComp.IsQueryBounded (A.prove y s) Qro) :
    (Game.succProbability (fiatShamirNIZKPokGame (dualKeyEqualPlaintexts ι g) A y) : ℝ) ≤
      (Qro + 1) / Fintype.card C :=
  succProbability_fiatShamirNIZKPokGame_le_of_false dualKeyEqualPlaintexts_specialSoundness
    (fun w hw => hy ((dualKeyEqualPlaintextsRel_iff g y).mp ⟨w, hw⟩)) A hQro

end DualKeyEqualPlaintexts

end Cslib.Crypto.Protocols.SigmaProtocol
