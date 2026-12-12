/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.BBS04GroupSig
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import Mathlib.Algebra.Polynomial.Div
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith

/-!
# BBS04 Short Group Signatures: ROM CPA-Full-Anonymity and `q`-SDH Algebra

Fixed-group typed random-oracle model (ROM) security reduction for CPA-full-anonymity (step toward
Theorem 5.2 and §3.2.1 of Boneh, Boyen, and Shacham [BonehBoyenShacham2004], CRYPTO 2004, LNCS
3152, pp. 41–55; section, lemma, and page locators follow `groupsigs.pdf`, 19 pp.) together with
the fixed-group `k`-SDH game and polynomial embedding/extraction core ([BonehBoyenShacham2004],
§5.1, pp. 11–12) toward Theorem 5.3, stacked on `CslibFrontier.Crypto.Protocols.BBS04GroupSig`.

## Scope

This module formalizes **fixed-group typed ROM intermediate steps** (not asymptotic strict-PPT
cited headlines and not registered in `CslibFrontierResults/`): every reduction (`linEncToDLIN`,
`cpaAnonToLinEnc`, `cpaAnonToDLIN`) is constructed explicitly on fixed additive `ZMod q`-modules
without word-level `IsPPT` / `IsOraclePPT` certificates (tracked in #5293). The full-traceability
forking reduction (Theorem 5.3, pp. 10–12) builds on the `k`-SDH polynomial embedding/extraction
machinery proved in Section 3 and is left as open work.

1. **Shared ROM queries, key law, and commitment unpredictability (§5, p. 7):** `HashQuery`,
   `LinEncPK`, `SignPreCoins`, `dlinPKDist`, `managerPKDist`, `keyGenDist`, exact marginal
   identity `map_fst_managerPKDist_eq_dlinPKDist`, support validity `mem_support_keyGenDist`, and
   `1 / q ^ 4` challenge-point min-entropy `map_signHashPoint_apply_le`.
2. **Decision Linear (DLIN) and Linear Encryption IND-CPA (§3.2, §3.2.1, pp. 3–4):** exact
   factor-of-2 equality `advantage_linEncGame_eq_two_mul_dlin` relating the two-world Linear
   encryption IND-CPA advantage to `linEncToDLIN`'s DLIN advantage for any public-key law `pkDist`.
3. **ROM CPA-full-anonymity (step toward Theorem 5.2, pp. 8–9):** for any adaptive two-phase ROM
   adversary making at most `q₁` pre-challenge hash queries (receiving `gpk` and all `n` member
   keys `gsk`), `advantage_cpaAnonGame_le_linEnc` and `advantage_cpaAnonGame_le_dlin` bound the
   anonymity advantage by Linear encryption / DLIN plus the explicit challenge-programming
   collision term `2 * q₁ / q ^ 4`.
4. **`k`-SDH polynomial embedding and extraction (§3.1 & §5.1, pp. 3, 11–12):** fixed-group
   `sdhGame`, degree-lifting `sdhLiftDeg`, exponent evaluation `evalPowers_sdhPowers`, unified
   blinded product `bbPoly` over arbitrary subsets `S : Finset (Fin n)` with `S.card + 1 ≤ k`,
   setup correctness `bbSetup_sdhPowers`, and fresh-SDH extraction soundness `bbExtractSDH_sound`
   (formalizing the polynomial reduction invoked in [BonehBoyenShacham2004], §5.1, pp. 11–12,
   attributed there to [BonehBoyen2004]).

## Main definitions

* `Cslib.Crypto.Protocols.BBS04GroupSig.HashQuery`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.LinEncPK`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.SignPreCoins`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.signPreCoinsEquiv`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.dlinPKDist`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.managerPKDist`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.keyGenDist`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.signHashPoint`: shared ROM query, key-generation laws, and
  signing hash point.
* `Cslib.Crypto.Protocols.BBS04GroupSig.dlinRealGame`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.dlinRandGame`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.LinEncChoice`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.LinEncAdversary`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.linEncGame`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.linEncToDLIN`: DLIN and Linear encryption IND-CPA games
  and reduction.
* `Cslib.Crypto.Protocols.BBS04GroupSig.CPAAnonChoice`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.CPAAnonAdversary`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.cpaAnonGame`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.CPAAnonRedState`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.cpaAnonToLinEnc`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.cpaAnonToDLIN`: ROM CPA-full-anonymity game and explicit
  reductions to Linear encryption and DLIN.
* `Cslib.Crypto.Protocols.BBS04GroupSig.sdhPowers`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.sdhGame`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.sdhLiftDeg`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.evalPowers`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.bbPoly`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.BBSetupData`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.bbSetup`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.bbExtractSDH`: fixed-group `k`-SDH game and polynomial
  embedding/extraction core.

## Main results

* `Cslib.Crypto.Protocols.BBS04GroupSig.map_fst_managerPKDist_eq_dlinPKDist`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.mem_support_keyGenDist`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.map_signHashPoint_apply_le`: key-law equivalence,
  support validity, and `1 / q ^ 4` commitment min-entropy.
* `Cslib.Crypto.Protocols.BBS04GroupSig.advantage_linEncGame_eq_two_mul_dlin`: exact factor-of-2
  reduction from Linear encryption IND-CPA to DLIN.
* `Cslib.Crypto.Protocols.BBS04GroupSig.advantage_cpaAnonGame_le_linEnc`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.advantage_cpaAnonGame_le_dlin`: fixed-group typed ROM
  CPA-full-anonymity bounds via Linear encryption and DLIN (step toward Theorem 5.2).
* `Cslib.Crypto.Protocols.BBS04GroupSig.sdhGame_sdhLiftDeg_eq`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.evalPowers_sdhPowers`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.natDegree_bbPoly_le`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.natDegree_X_mul_bbPoly_le`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.eval_bbPoly`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.bbSetup_sdhPowers`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.bbExtractSDH_sound`: `k`-SDH polynomial embedding and
  fresh-SDH extraction soundness ([BonehBoyenShacham2004], §5.1, pp. 11–12).

## References

* [D. Boneh, X. Boyen, and H. Shacham, *Short Group Signatures*][BonehBoyenShacham2004],
  CRYPTO 2004, LNCS 3152, pp. 41–55 (full version `groupsigs.pdf`, Sections 3.1, 3.2, 5.1,
  pp. 3–12).
* [D. Boneh and X. Boyen, *Short Signatures Without Random Oracles*][BonehBoyen2004],
  EUROCRYPT 2004 (cited via [BonehBoyenShacham2004], §5.1, p. 11 for the `q`-SDH polynomial
  embedding/extraction technique).
-/

public section

namespace Cslib.Crypto.Protocols.BBS04GroupSig

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ROMSignature OracleComp
open scoped ENNReal NNReal

/-! ### 1. Shared ROM Queries, Key Distribution, and Commitment Unpredictability -/

/-- Random-oracle query `(m, ct, R)` hashed to `c ∈ ZMod q` in BBS04 signing and verification
([BonehBoyenShacham2004], §5 Equations (9) and (11), p. 7). -/
@[ext] structure HashQuery (G₁ GT Msg : Type) where
  /-- Signed message `M`. -/
  msg : Msg
  /-- Linear encryption `(T₁, T₂, T₃)`. -/
  ct : LinearCiphertext G₁
  /-- Protocol 1 commitment `(R₁, R₂, R₃, R₄, R₅)`. -/
  commit : SDHCommit G₁ GT
  deriving DecidableEq

/-- Public key `(u, v, h)` of BBS04 Linear encryption ([BonehBoyenShacham2004], §3.2.1, p. 4). -/
@[ext] structure LinEncPK (G₁ : Type) where
  /-- First Linear encryption base `u ∈ G₁`. -/
  u : G₁
  /-- Second Linear encryption base `v ∈ G₁`. -/
  v : G₁
  /-- Payload masking base `h ∈ G₁`. -/
  h : G₁
  deriving DecidableEq

/-- Honest signing coins `(α, β, r)` used by BBS04 `Sign`. -/
@[ext] structure SignPreCoins (q : ℕ) where
  /-- First Linear encryption exponent `α`. -/
  α : ZMod q
  /-- Second Linear encryption exponent `β`. -/
  β : ZMod q
  /-- Five Protocol 1 blinding scalars `(rα, rβ, rₓ, rδ₁, rδ₂)`. -/
  r : Fin 5 → ZMod q

/-- Equivalence between `SignPreCoins q` and `ZMod q × ZMod q × (Fin 5 → ZMod q)`. -/
@[expose] def signPreCoinsEquiv (q : ℕ) :
    SignPreCoins q ≃ ZMod q × ZMod q × (Fin 5 → ZMod q) where
  toFun c := (c.α, c.β, c.r)
  invFun := fun (α, β, r) => ⟨α, β, r⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeSignPreCoins (q : ℕ) [NeZero q] : Fintype (SignPreCoins q) :=
  Fintype.ofEquiv _ (signPreCoinsEquiv q).symm

instance instNonemptySignPreCoins (q : ℕ) : Nonempty (SignPreCoins q) :=
  ⟨⟨0, 0, 0⟩⟩

section SetupAndEntropy

variable {G₁ G₂ GT Msg : Type} {q : ℕ} [Fact q.Prime]
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- Uniform distribution on nonzero multiples `(ru • g₁, rv • g₁, rh • g₁)` used as the Linear
encryption and DLIN public key distribution ([BonehBoyenShacham2004], §3.2, pp. 3–4). -/
@[expose] noncomputable def dlinPKDist (g₁ : G₁) : PMF (LinEncPK G₁) := do
  let ru ← PMF.uniformOfFintype (ZMod q)ˣ
  let rv ← PMF.uniformOfFintype (ZMod q)ˣ
  let rh ← PMF.uniformOfFintype (ZMod q)ˣ
  return ⟨(ru : ZMod q) • g₁, (rv : ZMod q) • g₁, (rh : ZMod q) • g₁⟩

/-- Joint distribution on `(lpk, gmsk)` sampling `rh, ξ₁, ξ₂ ← (ZMod q)ˣ`, setting `h = rh • g₁`,
`u = ξ₁⁻¹ • h`, and `v = ξ₂⁻¹ • h` ([BonehBoyenShacham2004], §5 `KeyGen`, p. 7). -/
@[expose] noncomputable def managerPKDist (g₁ : G₁) : PMF (LinEncPK G₁ × ManagerSecretKey q) := do
  let rh ← PMF.uniformOfFintype (ZMod q)ˣ
  let ξ₁ ← PMF.uniformOfFintype (ZMod q)ˣ
  let ξ₂ ← PMF.uniformOfFintype (ZMod q)ˣ
  let h := (rh : ZMod q) • g₁
  return (⟨((ξ₁ : ZMod q))⁻¹ • h, ((ξ₂ : ZMod q))⁻¹ • h, h⟩, ⟨ξ₁, ξ₂⟩)

/-- The public-key marginal `(u, v, h)` of `managerPKDist g₁` equals `dlinPKDist g₁` identically,
via the bijection `(ξ₁, ξ₂, rh) ↦ (ξ₁⁻¹ * rh, ξ₂⁻¹ * rh, rh)` on `((ZMod q)ˣ)³`. -/
theorem map_fst_managerPKDist_eq_dlinPKDist (g₁ : G₁) :
    (managerPKDist (q := q) g₁).map Prod.fst = dlinPKDist (q := q) g₁ := by
  simp only [managerPKDist, dlinPKDist, pmf_norm]
  symm
  pmf_hoist (occ := 3) (PMF.uniformOfFintype (ZMod q)ˣ)
  refine congrArg (PMF.bind _) (funext fun rh => ?_)
  relabel_uniform ← ((Equiv.inv (ZMod q)ˣ).trans (Equiv.mulRight rh)) with ξ₁
  relabel_uniform ← ((Equiv.inv (ZMod q)ˣ).trans (Equiv.mulRight rh)) with ξ₂
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight, Units.val_mul,
    Units.val_inv_eq_inv_val, mul_smul]

/-- Randomized BBS04 `KeyGen(n)` ([BonehBoyenShacham2004], §5, p. 7) over fixed base generators
`(g₁, g₂)`: draws random generator multiplier `α ← (ZMod q)ˣ`, manager key `(lpk, gmsk) ←
managerPKDist g₁`, issuer secret `γ ← ZMod q`, and `n` member key shifts `δ : Fin n → (ZMod q)ˣ`
setting `xᵢ = δᵢ - γ` and `Aᵢ = δᵢ⁻¹ • (α • g₁)` so `γ + xᵢ = δᵢ ≠ 0` unconditionally. -/
@[expose] noncomputable def keyGenDist (g₁ : G₁) (g₂ : G₂)
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (n : ℕ) :
    PMF (KeyBundle G₁ G₂ GT q n) := do
  let α ← PMF.uniformOfFintype (ZMod q)ˣ
  let γ ← PMF.uniformOfFintype (ZMod q)
  let lm ← managerPKDist (q := q) g₁
  let δ ← PMF.uniformOfFintype (Fin n → (ZMod q)ˣ)
  let g₁' := (α : ZMod q) • g₁
  let g₂' := (α : ZMod q) • g₂
  let gpk : GroupPublicKey G₁ G₂ GT q := ⟨g₁', g₂', lm.1.h, lm.1.u, lm.1.v, γ • g₂', pair⟩
  return ⟨gpk, lm.2, fun i => ⟨((δ i : ZMod q))⁻¹ • g₁', (δ i : ZMod q) - γ⟩⟩

/-- Every key bundle in the support of `keyGenDist` has a valid manager key, valid SDH pairs for
every member, and (when `g₁ ≠ 0`) nonzero `g₁, u, v, h`. -/
theorem mem_support_keyGenDist (g₁ : G₁) (g₂ : G₂)
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (n : ℕ)
    {kb : KeyBundle G₁ G₂ GT q n}
    (hkb : kb ∈ (keyGenDist g₁ g₂ pair n).support) :
    ValidManagerKey kb.gpk kb.gmsk ∧
      (∀ i : Fin n, IsSDHPair kb.gpk (kb.gsk i)) ∧
      (g₁ ≠ 0 → kb.gpk.g₁ ≠ 0 ∧ kb.gpk.u ≠ 0 ∧ kb.gpk.v ≠ 0 ∧ kb.gpk.h ≠ 0) := by
  supp_cases hkb [keyGenDist] with ⟨α, γ, lm, hlm, δ, rfl⟩
  supp_cases hlm [managerPKDist] with ⟨rh, ξ₁, ξ₂, rfl⟩
  refine ⟨?_, fun i => ?_, fun hg₁ => ?_⟩
  · constructor
    · change (ξ₁ : ZMod q) • ((ξ₁ : ZMod q)⁻¹ • ((rh : ZMod q) • g₁)) = (rh : ZMod q) • g₁
      rw [← mul_smul, mul_inv_cancel₀ ξ₁.ne_zero, one_smul]
    · change (ξ₂ : ZMod q) • ((ξ₂ : ZMod q)⁻¹ • ((rh : ZMod q) • g₁)) = (rh : ZMod q) • g₁
      rw [← mul_smul, mul_inv_cancel₀ ξ₂.ne_zero, one_smul]
  · have hsum : γ + ((δ i : ZMod q) - γ) = (δ i : ZMod q) := add_sub_cancel _ _
    have hmk := isSDHPair_mkMemberKey
      (⟨(α : ZMod q) • g₁, (α : ZMod q) • g₂, (rh : ZMod q) • g₁,
        (ξ₁ : ZMod q)⁻¹ • ((rh : ZMod q) • g₁), (ξ₂ : ZMod q)⁻¹ • ((rh : ZMod q) • g₁),
        γ • ((α : ZMod q) • g₂), pair⟩ : GroupPublicKey G₁ G₂ GT q)
      γ ((δ i : ZMod q) - γ) rfl (hsum.symm ▸ (δ i).ne_zero)
    simpa only [mkMemberKey, hsum] using hmk
  · have hrh : (rh : ZMod q) • g₁ ≠ 0 := by
      intro h0
      exact hg₁ ((smul_eq_zero.mp h0).resolve_left rh.ne_zero)
    refine ⟨fun h0 => hg₁ ((smul_eq_zero.mp h0).resolve_left α.ne_zero),
      fun h0 => hrh ((smul_eq_zero.mp h0).resolve_left (inv_ne_zero ξ₁.ne_zero)),
      fun h0 => hrh ((smul_eq_zero.mp h0).resolve_left (inv_ne_zero ξ₂.ne_zero)),
      hrh⟩

/-- Build the BBS04 random-oracle query `(m, linEncrypt gpk A α β, sdhLinearMap gpk ct r)` from
honest signing coins `c : SignPreCoins q`. -/
@[expose] def signHashPoint (gpk : GroupPublicKey G₁ G₂ GT q) (A : G₁) (m : Msg)
    (c : SignPreCoins q) : HashQuery G₁ GT Msg :=
  let ct := linEncrypt gpk A c.α c.β
  ⟨m, ct, sdhLinearMap gpk ct c.r⟩

/-- Commitment min-entropy bound (`1 / q ^ 4`): when `gpk.u ≠ 0` and `gpk.v ≠ 0`, uniform
honest signing coins `c : SignPreCoins q` hit any fixed `HashQuery` with probability at most
`((q : ℝ≥0∞) ^ 4)⁻¹` via the four independent uniform coordinates `(α • u, β • v, r 0 • u,
r 1 • v)`. -/
theorem map_signHashPoint_apply_le (gpk : GroupPublicKey G₁ G₂ GT q)
    (hu : gpk.u ≠ 0) (hv : gpk.v ≠ 0) (A : G₁) (m : Msg) (pt : HashQuery G₁ GT Msg) :
    ((PMF.uniformOfFintype (SignPreCoins q)).map (signHashPoint gpk A m)) pt ≤
      ((q : ℝ≥0∞) ^ 4)⁻¹ := by
  classical
  let proj : SignPreCoins q → G₁ × G₁ × G₁ × G₁ := fun c =>
    (c.α • gpk.u, c.β • gpk.v, c.r 0 • gpk.u, c.r 1 • gpk.v)
  let target : G₁ × G₁ × G₁ × G₁ :=
    (pt.ct.T₁, pt.ct.T₂, pt.commit.1 0, pt.commit.1 1)
  have hsub : {c : SignPreCoins q | signHashPoint gpk A m c = pt} ⊆
      {c : SignPreCoins q | proj c = target} := by
    intro c hc
    subst hc
    rfl
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine (show (PMF.uniformOfFintype (SignPreCoins q)).toOuterMeasure
      (signHashPoint gpk A m ⁻¹' {pt}) ≤
    (PMF.uniformOfFintype (SignPreCoins q)).toOuterMeasure {c | proj c = target} from
    (PMF.uniformOfFintype (SignPreCoins q)).toOuterMeasure.mono hsub).trans ?_
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype]
  have hcard_univ : Fintype.card (SignPreCoins q) = q ^ 7 := by
    rw [Fintype.card_congr (signPreCoinsEquiv q)]
    simp [ZMod.card, pow_succ]
    ring
  have hsmul_inj : ∀ {x : G₁}, x ≠ 0 → Function.Injective (fun a : ZMod q => a • x) :=
    fun {x} hx a b h => by
      have h0 : (a - b) • x = 0 := by rw [sub_smul, show a • x = b • x from h, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hx)
  let tailMap : SignPreCoins q → ZMod q × ZMod q × ZMod q := fun c => (c.r 2, c.r 3, c.r 4)
  have htail_inj : Set.InjOn tailMap ↑(Finset.univ.filter (fun c => proj c = target)) := by
    intro c₁ hc₁ c₂ hc₂ heq
    have hp : proj c₁ = proj c₂ := (by simpa using hc₁ : proj c₁ = target).trans
      (by simpa using hc₂ : proj c₂ = target).symm
    simp only [proj, Prod.mk.injEq] at hp
    simp only [tailMap, Prod.mk.injEq] at heq
    refine SignPreCoins.ext (hsmul_inj hu hp.1) (hsmul_inj hv hp.2.1) (funext fun i => ?_)
    fin_cases i
    · exact hsmul_inj hu hp.2.2.1
    · exact hsmul_inj hv hp.2.2.2
    · exact heq.1
    · exact heq.2.1
    · exact heq.2.2
  have hcard_filter : (Finset.univ.filter (fun c => proj c = target)).card ≤ q ^ 3 := by
    refine (Finset.card_le_card_of_injOn tailMap
      (fun _ _ => Finset.mem_univ _) htail_inj).trans_eq ?_
    simp only [Finset.card_univ, Fintype.card_prod, ZMod.card]
    ring
  rw [hcard_univ]
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hqtop : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  calc ((Finset.univ.filter (fun c => proj c = target)).card : ℝ≥0∞) * ((q ^ 7 : ℕ) : ℝ≥0∞)⁻¹
      ≤ ((q ^ 3 : ℕ) : ℝ≥0∞) * ((q ^ 7 : ℕ) : ℝ≥0∞)⁻¹ := by gcongr
    _ = ((q : ℝ≥0∞) ^ 4)⁻¹ := by
        rw [Nat.cast_pow, Nat.cast_pow,
          show (q : ℝ≥0∞) ^ 7 = (q : ℝ≥0∞) ^ 3 * (q : ℝ≥0∞) ^ 4 by ring,
          ENNReal.mul_inv (Or.inl (pow_ne_zero 3 hq0)) (Or.inl (ENNReal.pow_ne_top hqtop)),
          ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero 3 hq0) (ENNReal.pow_ne_top hqtop),
          one_mul]

end SetupAndEntropy

/-! ### 2. DLIN, Linear Encryption IND-CPA, and ROM CPA-Full-Anonymity (Theorem 5.2) -/

section Anonymity

variable {G₁ G₂ GT Msg : Type} {q n : ℕ} [Fact q.Prime]
variable [AddCommGroup G₁] [Module (ZMod q) G₁] [Fintype G₁] [Nonempty G₁] [DecidableEq G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT] [DecidableEq GT]
variable [DecidableEq Msg]

/-- Real Decision Linear (DLIN) experiment ([BonehBoyenShacham2004], §3.2, p. 3): draws
`(u, v, h) ← pkDist` and `α, β ← ZMod q`, and hands `(pk, ⟨α • u, β • v, (α + β) • h⟩)` to `D`. -/
@[expose] noncomputable def dlinRealGame (pkDist : PMF (LinEncPK G₁))
    (D : LinEncPK G₁ → LinearCiphertext G₁ → PMF Bool) : Game := do
  let pk ← pkDist
  let α ← PMF.uniformOfFintype (ZMod q)
  let β ← PMF.uniformOfFintype (ZMod q)
  D pk ⟨α • pk.u, β • pk.v, (α + β) • pk.h⟩

/-- Random Decision Linear (DLIN) experiment ([BonehBoyenShacham2004], §3.2, p. 3): replaces
`(α + β) • h` with an independent uniform element `η ← G₁`. -/
@[expose] noncomputable def dlinRandGame (pkDist : PMF (LinEncPK G₁))
    (D : LinEncPK G₁ → LinearCiphertext G₁ → PMF Bool) : Game := do
  let pk ← pkDist
  let α ← PMF.uniformOfFintype (ZMod q)
  let β ← PMF.uniformOfFintype (ZMod q)
  let η ← PMF.uniformOfFintype G₁
  D pk ⟨α • pk.u, β • pk.v, η⟩

/-- Challenge pair `(m₀, m₁)` and private state emitted by a Linear encryption IND-CPA adversary. -/
structure LinEncChoice (G₁ State : Type) where
  /-- First challenge plaintext `m₀ ∈ G₁`. -/
  m₀ : G₁
  /-- Second challenge plaintext `m₁ ∈ G₁`. -/
  m₁ : G₁
  /-- Private state carried to the guess phase. -/
  st : State

/-- Two-stage IND-CPA adversary against BBS04 Linear encryption
([BonehBoyenShacham2004], §3.2.1, p. 4). -/
structure LinEncAdversary (G₁ : Type) where
  /-- Private state type. -/
  State : Type
  /-- Phase 1: given `pk = (u, v, h)`, choose two challenge elements and state. -/
  choose : LinEncPK G₁ → PMF (LinEncChoice G₁ State)
  /-- Phase 2: given challenge ciphertext and state, output a guess bit. -/
  guess : LinearCiphertext G₁ → State → PMF Bool

/-- Two-world IND-CPA game for BBS04 Linear encryption under bit `b`
([BonehBoyenShacham2004], §3.2.1, p. 4). -/
@[expose] noncomputable def linEncGame (pkDist : PMF (LinEncPK G₁))
    (B : LinEncAdversary G₁) (b : Bool) : Game := do
  let pk ← pkDist
  let ch ← B.choose pk
  let α ← PMF.uniformOfFintype (ZMod q)
  let β ← PMF.uniformOfFintype (ZMod q)
  let msg := if b then ch.m₁ else ch.m₀
  B.guess ⟨α • pk.u, β • pk.v, msg + (α + β) • pk.h⟩ ch.st

/-- Explicit DLIN distinguisher built from a Linear encryption IND-CPA adversary `B`
([BonehBoyenShacham2004], §3.2.1, p. 4): flips a hidden bit `b`, shifts `ct.T₃` by `m_b`, and
outputs `guess == b`. -/
@[expose] noncomputable def linEncToDLIN (B : LinEncAdversary G₁)
    (pk : LinEncPK G₁) (ct : LinearCiphertext G₁) : PMF Bool := do
  let ch ← B.choose pk
  let b ← PMF.uniformOfFintype Bool
  let msg := if b then ch.m₁ else ch.m₀
  let guess ← B.guess ⟨ct.T₁, ct.T₂, msg + ct.T₃⟩ ch.st
  return (guess == b)

omit [DecidableEq G₁] in
/-- On a random DLIN challenge, `linEncToDLIN B` outputs a fair coin because `msg + η` is uniform
in `G₁` independently of the hidden bit `b`. -/
private theorem dlinRandGame_linEncToDLIN_eq_uniform (pkDist : PMF (LinEncPK G₁))
    (B : LinEncAdversary G₁) :
    dlinRandGame (q := q) pkDist (linEncToDLIN B) = PMF.uniformOfFintype Bool := by
  simp only [dlinRandGame, linEncToDLIN, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  drop_uniform with pk
  drop_uniform with α
  drop_uniform with β
  pmf_hoist (B.choose pk)
  drop_uniform with ch
  pmf_hoist (PMF.uniformOfFintype Bool)
  have hrelabel : ∀ b : Bool,
      ((PMF.uniformOfFintype G₁).bind fun η =>
        (B.guess ⟨α • pk.u, β • pk.v, (if b then ch.m₁ else ch.m₀) + η⟩ ch.st).bind
          fun guess => PMF.pure (guess == b)) =
      ((PMF.uniformOfFintype G₁).bind fun η =>
        B.guess ⟨α • pk.u, β • pk.v, η⟩ ch.st).map (· == b) := by
    intro b
    rw [PMF.map_bind]
    relabel_uniform (Equiv.addLeft (if b then ch.m₁ else ch.m₀)) with η
  simp_rw [hrelabel]
  exact Game.uniform_bool_bind_map_beq_const _

omit [DecidableEq G₁] in
/-- Fixed-group step toward Linear encryption IND-CPA from Decision Linear
([BonehBoyenShacham2004], §3.2.1, p. 4; not an asymptotic PPT headline): for any public-key
distribution `pkDist` and any adversary `B`, the two-world Linear encryption IND-CPA advantage
equals exactly `2 * Game.advantage` of `linEncToDLIN B` against `dlinRealGame` vs
`dlinRandGame`. -/
theorem advantage_linEncGame_eq_two_mul_dlin (pkDist : PMF (LinEncPK G₁))
    (B : LinEncAdversary G₁) :
    Game.advantage (linEncGame (q := q) pkDist B false) (linEncGame (q := q) pkDist B true) =
      2 * Game.advantage (dlinRealGame (q := q) pkDist (linEncToDLIN B))
        (dlinRandGame (q := q) pkDist (linEncToDLIN B)) := by
  have hreal : dlinRealGame (q := q) pkDist (linEncToDLIN B) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (linEncGame (q := q) pkDist B b).map (· == b) := by
    simp only [dlinRealGame, linEncToDLIN, linEncGame, pmf_norm]
    pmf_swap
  rw [hreal, dlinRandGame_linEncToDLIN_eq_uniform,
    Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq]

/-- Challenge request `(i₀, i₁, msg, st)` emitted by a CPA-full-anonymity adversary. -/
structure CPAAnonChoice (n : ℕ) (Msg State : Type) where
  /-- First challenge member index `i₀`. -/
  i₀ : Fin n
  /-- Second challenge member index `i₁`. -/
  i₁ : Fin n
  /-- Challenge message `M`. -/
  msg : Msg
  /-- Private state carried to the guess phase. -/
  st : State

/-- Two-phase random-oracle CPA-full-anonymity adversary against BBS04 group signatures
([BonehBoyenShacham2004], §5.1, pp. 8–9): receives `gpk` and all `n` member keys `gsk`, queries
the random oracle in Phase 1 to emit `(i₀, i₁, M, st)`, receives a challenge signature `σ*` by
member `i_b`, and queries the same random oracle in Phase 2 before outputting its guess bit. -/
structure CPAAnonAdversary (G₁ G₂ GT Msg : Type) (q n : ℕ)
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] where
  /-- Private state type carried between phases. -/
  State : Type
  /-- Phase 1: given `gpk` and all member secret keys `gsk`, choose `(i₀, i₁, M, st)`. -/
  choose : GroupPublicKey G₁ G₂ GT q → (Fin n → MemberSecretKey G₁ q) →
    OracleComp (fun _ : HashQuery G₁ GT Msg => ZMod q) (CPAAnonChoice n Msg State)
  /-- Phase 2: given challenge signature `σ*` and state, output a guess bit. -/
  guess : GroupSignature G₁ q → State →
    OracleComp (fun _ : HashQuery G₁ GT Msg => ZMod q) Bool

/-- Two-world ROM CPA-full-anonymity experiment for BBS04 group signatures under hidden bit `b`
([BonehBoyenShacham2004], §5.1, pp. 8–9). -/
@[expose] noncomputable def cpaAnonGame (g₁ : G₁) (g₂ : G₂)
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (A : CPAAnonAdversary G₁ G₂ GT Msg q n) (b : Bool) : Game := do
  let kb ← keyGenDist (q := q) g₁ g₂ pair n
  let (ch, cache₁) ← (interpret (ROMSignature.oracle (ZMod q)) (A.choose kb.gpk kb.gsk)).run []
  let sk := kb.gsk (if b then ch.i₁ else ch.i₀)
  let coins ← PMF.uniformOfFintype (SignPreCoins q)
  let ct := linEncrypt kb.gpk sk.A coins.α coins.β
  let R := sdhLinearMap kb.gpk ct coins.r
  let (c, cache₂) ← (ROMSignature.oracle (ZMod q) ⟨ch.msg, ct, R⟩).run cache₁
  let σ : GroupSignature G₁ q := ⟨ct, c, coins.r + c • proverWitness sk coins.α coins.β⟩
  let (guess, _) ← (interpret (ROMSignature.oracle (ZMod q)) (A.guess σ ch.st)).run cache₂
  return guess

/-- State carried by `cpaAnonToLinEnc` from Phase 1 to Phase 2. -/
structure CPAAnonRedState (G₁ G₂ GT Msg : Type) (q : ℕ) (St : Type)
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] where
  /-- Constructed group public key embedding the Linear encryption public key `(u, v, h)`. -/
  gpk : GroupPublicKey G₁ G₂ GT q
  /-- Challenge message chosen by `A`. -/
  msg : Msg
  /-- Phase-1 random-oracle cache. -/
  cache : List (HashQuery G₁ GT Msg × ZMod q)
  /-- Phase-1 private state of `A`. -/
  advState : St

/-- Explicit Linear encryption IND-CPA reduction `B` constructed from a ROM CPA-full-anonymity
adversary `A` ([BonehBoyenShacham2004], Theorem 5.2, p. 9): embeds `(u, v, h)` into `gpk`, runs
`A.choose`, forwards `(gsk[i₀].A, gsk[i₁].A)` to the Linear encryption challenger, simulates the
Protocol 1 transcript on the returned challenge ciphertext `ct` via `rederiveCommit`, patches the
random-oracle cache at `(M, ct, R) ↦ c`, and runs `A.guess`. -/
@[expose] noncomputable def cpaAnonToLinEnc (g₁ : G₁) (g₂ : G₂)
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (A : CPAAnonAdversary G₁ G₂ GT Msg q n) : LinEncAdversary G₁ where
  State := CPAAnonRedState G₁ G₂ GT Msg q A.State
  choose lpk := do
    let α ← PMF.uniformOfFintype (ZMod q)ˣ
    let γ ← PMF.uniformOfFintype (ZMod q)
    let δ ← PMF.uniformOfFintype (Fin n → (ZMod q)ˣ)
    let g₁' := (α : ZMod q) • g₁
    let g₂' := (α : ZMod q) • g₂
    let gpk : GroupPublicKey G₁ G₂ GT q := ⟨g₁', g₂', lpk.h, lpk.u, lpk.v, γ • g₂', pair⟩
    let gsk : Fin n → MemberSecretKey G₁ q := fun i =>
      ⟨((δ i : ZMod q))⁻¹ • g₁', (δ i : ZMod q) - γ⟩
    let (ch, cache₁) ← (interpret (ROMSignature.oracle (ZMod q)) (A.choose gpk gsk)).run []
    return ⟨(gsk ch.i₀).A, (gsk ch.i₁).A, ⟨gpk, ch.msg, cache₁, ch.st⟩⟩
  guess ct redSt := do
    let c ← PMF.uniformOfFintype (ZMod q)
    let s ← PMF.uniformOfFintype (Fin 5 → ZMod q)
    let R := rederiveCommit redSt.gpk ct c s
    let cache₂ := (⟨redSt.msg, ct, R⟩, c) :: redSt.cache
    let (b', _) ← (interpret (ROMSignature.oracle (ZMod q))
      (A.guess ⟨ct, c, s⟩ redSt.advState)).run cache₂
    return b'

/-- Explicit DLIN distinguisher built from a ROM CPA-full-anonymity adversary `A` by composing
`cpaAnonToLinEnc` with `linEncToDLIN`. -/
@[expose] noncomputable def cpaAnonToDLIN (g₁ : G₁) (g₂ : G₂)
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (A : CPAAnonAdversary G₁ G₂ GT Msg q n) :
    LinEncPK G₁ → LinearCiphertext G₁ → PMF Bool :=
  linEncToDLIN (cpaAnonToLinEnc g₁ g₂ pair A)

omit [Fintype G₁] [Nonempty G₁] in
/-- Replacing the lazy random-oracle lookup at the single challenge point by a fresh overwrite
changes any post-processed game by at most `cache.length / q ^ 4`. -/
private theorem closeTo_single_challenge_overwrite (gpk : GroupPublicKey G₁ G₂ GT q)
    (hu : gpk.u ≠ 0) (hv : gpk.v ≠ 0) (sk : MemberSecretKey G₁ q) (m : Msg)
    (cache : List (HashQuery G₁ GT Msg × ZMod q)) :
    CloseTo
      ((PMF.uniformOfFintype (SignPreCoins q)).bind fun coins =>
        let ct := linEncrypt gpk sk.A coins.α coins.β
        let R := sdhLinearMap gpk ct coins.r
        (ROMSignature.oracle (ZMod q) ⟨m, ct, R⟩ cache).map fun (c, cache') =>
          (GroupSignature.mk ct c (coins.r + c • proverWitness sk coins.α coins.β), cache'))
      ((PMF.uniformOfFintype (SignPreCoins q)).bind fun coins =>
        let ct := linEncrypt gpk sk.A coins.α coins.β
        let R := sdhLinearMap gpk ct coins.r
        (PMF.uniformOfFintype (ZMod q)).map fun c =>
          (GroupSignature.mk ct c (coins.r + c • proverWitness sk coins.α coins.β),
            (⟨m, ct, R⟩, c) :: cache))
      ((cache.length : ℝ≥0∞) * ((q : ℝ≥0∞) ^ 4)⁻¹) := by
  intro E
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  let hit : Set (SignPreCoins q) :=
    {coins | (cache.lookup (signHashPoint gpk sk.A m coins)).isSome}
  let mkSig (coins : SignPreCoins q) (c : ZMod q) : GroupSignature G₁ q :=
    ⟨linEncrypt gpk sk.A coins.α coins.β, c, coins.r + c • proverWitness sk coins.α coins.β⟩
  have hpoint : ∀ coins : SignPreCoins q,
      ((ROMSignature.oracle (ZMod q) (signHashPoint gpk sk.A m coins) cache).map
          fun p => (mkSig coins p.1, p.2)).toOuterMeasure E ≤
        ((PMF.uniformOfFintype (ZMod q)).map fun c =>
          (mkSig coins c, (signHashPoint gpk sk.A m coins, c) :: cache)).toOuterMeasure E +
          hit.indicator 1 coins := by
    intro coins
    by_cases hh : coins ∈ hit
    · rw [Set.indicator_of_mem hh, Pi.one_apply]
      exact (PMF.toOuterMeasure_le_one _ E).trans le_add_self
    · rw [Set.indicator_of_notMem hh, add_zero]
      have hnone : cache.lookup (signHashPoint gpk sk.A m coins) = none := by
        cases hl : cache.lookup (signHashPoint gpk sk.A m coins) with
        | none => rfl
        | some _ =>
          exact absurd (by
            change (cache.lookup (signHashPoint gpk sk.A m coins)).isSome = true
            rw [hl]
            rfl) hh
      rw [ROMSignature.oracle, memoize_of_none _ _ _ hnone]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
      rw [← PMF.bind_pure_comp]
      exact le_rfl
  have hhit_le : (PMF.uniformOfFintype (SignPreCoins q)).toOuterMeasure hit ≤
      (cache.length : ℝ≥0∞) * ((q : ℝ≥0∞) ^ 4)⁻¹ := by
    have hsub : hit ⊆ {coins | ∃ e ∈ cache, e.1 = signHashPoint gpk sk.A m coins} := fun _ hc => by
      obtain ⟨e, he, hbeq⟩ := List.lookup_isSome_iff.mp hc
      exact ⟨e, he, (eq_of_beq hbeq).symm⟩
    exact ((PMF.uniformOfFintype (SignPreCoins q)).toOuterMeasure.mono hsub).trans
      (RandomOracle.toOuterMeasure_exists_mem_fst_eq_le
        (map_signHashPoint_apply_le gpk hu hv sk.A m) cache)
  calc ∑' coins, (PMF.uniformOfFintype (SignPreCoins q)) coins *
        ((ROMSignature.oracle (ZMod q) (signHashPoint gpk sk.A m coins) cache).map
          fun p => (mkSig coins p.1, p.2)).toOuterMeasure E
      ≤ ∑' coins, (PMF.uniformOfFintype (SignPreCoins q)) coins *
          (((PMF.uniformOfFintype (ZMod q)).map fun c =>
            (mkSig coins c, (signHashPoint gpk sk.A m coins, c) :: cache)).toOuterMeasure E +
            hit.indicator 1 coins) :=
        tsum_le_tsum fun coins => mul_le_mul_of_nonneg_left (hpoint coins) zero_le
    _ = (∑' coins, (PMF.uniformOfFintype (SignPreCoins q)) coins *
          ((PMF.uniformOfFintype (ZMod q)).map fun c =>
            (mkSig coins c, (signHashPoint gpk sk.A m coins, c) :: cache)).toOuterMeasure E) +
        (PMF.uniformOfFintype (SignPreCoins q)).toOuterMeasure hit := by
        simp_rw [mul_add, tsum_add, PMF.toOuterMeasure_eq_tsum_mul_indicator]
    _ ≤ _ + (cache.length : ℝ≥0∞) * ((q : ℝ≥0∞) ^ 4)⁻¹ := add_le_add le_rfl hhit_le

omit [Fintype G₁] [Nonempty G₁] [DecidableEq G₁] [DecidableEq GT] [DecidableEq Msg] in
/-- Exact special-HVZK identity for a single overwritten BBS04 signing step: for any SDH pair `sk`,
drawing honest signing coins `(α, β, r)` and a fresh challenge `c` induces the exact same
`(GroupSignature, cache)` law as drawing `(α, β, c, s)` and re-deriving `R = rederiveCommit`. -/
private theorem single_overwrite_eq_simulate (gpk : GroupPublicKey G₁ G₂ GT q)
    (sk : MemberSecretKey G₁ q) (hsdh : IsSDHPair gpk sk) (m : Msg)
    (cache : List (HashQuery G₁ GT Msg × ZMod q)) :
    ((PMF.uniformOfFintype (SignPreCoins q)).bind fun coins =>
      let ct := linEncrypt gpk sk.A coins.α coins.β
      let R := sdhLinearMap gpk ct coins.r
      (PMF.uniformOfFintype (ZMod q)).map fun c =>
        (GroupSignature.mk ct c (coins.r + c • proverWitness sk coins.α coins.β),
          (⟨m, ct, R⟩, c) :: cache)) =
    ((PMF.uniformOfFintype (ZMod q)).bind fun α =>
      (PMF.uniformOfFintype (ZMod q)).bind fun β =>
        let ct := linEncrypt gpk sk.A α β
        (PMF.uniformOfFintype (ZMod q)).bind fun c =>
          (PMF.uniformOfFintype (Fin 5 → ZMod q)).map fun s =>
            (GroupSignature.mk ct c s, (⟨m, ct, rederiveCommit gpk ct c s⟩, c) :: cache)) := by
  have hsplit : (PMF.uniformOfFintype (SignPreCoins q)) =
      (PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          (PMF.uniformOfFintype (Fin 5 → ZMod q)).map fun r => SignPreCoins.mk α β r := by
    ext ⟨α₀, β₀, r₀⟩
    have hcard : (Fintype.card (SignPreCoins q) : ℝ≥0∞) =
        (Fintype.card (ZMod q) : ℝ≥0∞) *
          ((Fintype.card (ZMod q) : ℝ≥0∞) * (Fintype.card (Fin 5 → ZMod q) : ℝ≥0∞)) := by
      exact_mod_cast (Fintype.card_congr (signPreCoinsEquiv q)).trans
        (by rw [Fintype.card_prod, Fintype.card_prod])
    rw [PMF.uniformOfFintype_apply, hcard]
    simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
    rw [Finset.sum_eq_single α₀
      (fun α _ hα => by
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun β _ =>
          mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_))
        have hne : ¬ SignPreCoins.mk α₀ β₀ r₀ = SignPreCoins.mk α β r := fun h =>
          hα (congrArg SignPreCoins.α h).symm
        simp [hne])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single β₀
      (fun β _ hβ => by
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_)
        have hne : ¬ SignPreCoins.mk α₀ β₀ r₀ = SignPreCoins.mk α₀ β r := fun h =>
          hβ (congrArg SignPreCoins.β h).symm
        simp [hne])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single r₀
      (fun r _ hr => by
        have hne : ¬ SignPreCoins.mk α₀ β₀ r₀ = SignPreCoins.mk α₀ β₀ r := fun h =>
          hr (congrArg SignPreCoins.r h).symm
        simp [hne])
      (fun h => absurd (Finset.mem_univ _) h)]
    have hq0 : (Fintype.card (ZMod q) : ℝ≥0∞) ≠ 0 := by
      simp [ZMod.card, (Fact.out : q.Prime).ne_zero]
    simp only [↓reduceIte, ENNReal.mul_inv (Or.inl hq0) (Or.inl (ENNReal.natCast_ne_top _))]
  rw [hsplit]
  simp only [pmf_norm, ← PMF.bind_pure_comp, Function.comp_def]
  pmf_hoist (PMF.uniformOfFintype (ZMod q))
  relabel_uniform (Equiv.refl (ZMod q)) with α
  relabel_uniform (Equiv.refl (ZMod q)) with β
  relabel_uniform (Equiv.refl (ZMod q)) with c
  relabel_uniform (Equiv.addRight (c • proverWitness sk α β)) with r
  have hR : rederiveCommit gpk (linEncrypt gpk sk.A α β) c
      (r + c • proverWitness sk α β) = sdhLinearMap gpk (linEncrypt gpk sk.A α β) r := by
    simp only [rederiveCommit, map_add, map_smul, sdhLinearMap_proverWitness gpk sk hsdh α β,
      add_sub_cancel_right]
  simp only [Equiv.refl_apply, Equiv.coe_addRight, hR]

/-- Cache length bound for running a `q₁`-query `OracleComp` against `ROMSignature.oracle`. -/
private theorem length_cache_le_of_mem_support_oracle_run {Query Digest α : Type}
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    {prog : OracleComp (fun _ : Query => Digest) α} {q₁ : ℕ}
    (hb : IsQueryBounded prog q₁) {cache cache' : List (Query × Digest)} {a : α}
    (hm : (a, cache') ∈ ((interpret (ROMSignature.oracle Digest) prog).run cache).support) :
    cache'.length ≤ cache.length + q₁ := by
  induction hb generalizing cache with
  | pure a' n =>
    supp_cases hm [interpret_pure, StateT.run_pure]
    exact Nat.le_add_right _ _
  | liftBind q cont n _ ih =>
    change (a, cache') ∈ (((ROMSignature.oracle Digest q).run cache).bind
      fun p => (interpret (ROMSignature.oracle Digest) (cont p.1)).run p.2).support at hm
    obtain ⟨⟨d, c₁⟩, hq, hcont⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm
    have hstep := ROMSignature.length_le_of_mem_support_oracle hq
    have hrest := ih d hcont
    omega

omit [Fintype G₁] [Nonempty G₁] in
/-- Per-world closeness (`≤ q₁ / q ^ 4`) between `cpaAnonGame` and `linEncGame` under
`cpaAnonToLinEnc`. -/
private theorem advantage_cpaAnonGame_linEncGame_le (g₁ : G₁) (g₂ : G₂)
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (hg₁ : g₁ ≠ 0)
    (A : CPAAnonAdversary G₁ G₂ GT Msg q n) {q₁ : ℕ}
    (hA : ∀ gpk gsk, IsQueryBounded (A.choose gpk gsk) q₁) (b : Bool) :
    Game.advantage (cpaAnonGame g₁ g₂ pair A b)
      (linEncGame (q := q) (dlinPKDist (q := q) g₁) (cpaAnonToLinEnc g₁ g₂ pair A) b) ≤
      ((q₁ : ℝ≥0) / ((q : ℝ≥0) ^ 4)) := by
  rw [← Game.closeTo_iff_advantage_le]
  have hlin :
      linEncGame (q := q) (dlinPKDist (q := q) g₁) (cpaAnonToLinEnc g₁ g₂ pair A) b =
      (keyGenDist (q := q) g₁ g₂ pair n).bind fun kb =>
        ((interpret (ROMSignature.oracle (ZMod q)) (A.choose kb.gpk kb.gsk)).run []).bind
          fun ⟨ch, cache₁⟩ =>
            let sk := kb.gsk (if b then ch.i₁ else ch.i₀)
            ((PMF.uniformOfFintype (ZMod q)).bind fun α =>
              (PMF.uniformOfFintype (ZMod q)).bind fun β =>
                let ct := linEncrypt kb.gpk sk.A α β
                (PMF.uniformOfFintype (ZMod q)).bind fun c =>
                  (PMF.uniformOfFintype (Fin 5 → ZMod q)).map fun s =>
                    (GroupSignature.mk ct c s,
                      (⟨ch.msg, ct, rederiveCommit kb.gpk ct c s⟩, c) :: cache₁)).bind
              fun ⟨σ, cache₂⟩ =>
                ((interpret (ROMSignature.oracle (ZMod q)) (A.guess σ ch.st)).run cache₂).map
                  Prod.fst := by
    simp only [linEncGame, cpaAnonToLinEnc, keyGenDist, ← map_fst_managerPKDist_eq_dlinPKDist,
      pmf_norm]
    pmf_hoist (managerPKDist (q := q) g₁)
    pmf_swap with lm α γ δ p α' β' c s
    cases b <;> rfl
  rw [hlin]
  unfold cpaAnonGame
  simp only [pmf_norm]
  peel_binds kb p
  rcases p with ⟨ch, cache₁⟩
  obtain ⟨-, hsdh, hnz⟩ := mem_support_keyGenDist g₁ g₂ pair n kb_mem
  obtain ⟨-, hu, hv, -⟩ := hnz hg₁
  have hlen : cache₁.length ≤ q₁ := by
    simpa using length_cache_le_of_mem_support_oracle_run (hA kb.gpk kb.gsk) p_mem
  let sk := kb.gsk (if b then ch.i₁ else ch.i₀)
  have hstep := closeTo_single_challenge_overwrite kb.gpk hu hv sk ch.msg cache₁
  rw [single_overwrite_eq_simulate kb.gpk sk (hsdh _) ch.msg cache₁] at hstep
  have hle_eps : (cache₁.length : ℝ≥0∞) * ((q : ℝ≥0∞) ^ 4)⁻¹ ≤
      (((q₁ : ℝ≥0) / (q : ℝ≥0) ^ 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (pow_ne_zero 4 (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)),
      ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_natCast, div_eq_mul_inv]
    gcongr
  have hpost := (hstep.mono hle_eps).bind_left fun ⟨σ, cache₂⟩ =>
    ((interpret (ROMSignature.oracle (ZMod q)) (A.guess σ ch.st)).run cache₂).map Prod.fst
  simpa only [StateT.run, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def, sk] using hpost

omit [Fintype G₁] [Nonempty G₁] in
/-- Fixed-group typed ROM step toward CPA-full-anonymity from Linear encryption
([BonehBoyenShacham2004], Theorem 5.2, p. 9; not an asymptotic PPT headline): for any two-phase
adversary `A` making at most `q₁` pre-challenge random-oracle queries, `cpaAnonGame` differs from
`linEncGame (dlinPKDist g₁) (cpaAnonToLinEnc g₁ g₂ pair A)` by at most `q₁ / q ^ 4` per world,
yielding a two-world advantage bound with additive error `2 * q₁ / q ^ 4`. -/
theorem advantage_cpaAnonGame_le_linEnc (g₁ : G₁) (g₂ : G₂)
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (hg₁ : g₁ ≠ 0)
    (A : CPAAnonAdversary G₁ G₂ GT Msg q n) {q₁ : ℕ}
    (hA : ∀ gpk gsk, IsQueryBounded (A.choose gpk gsk) q₁) :
    (Game.advantage (cpaAnonGame g₁ g₂ pair A false) (cpaAnonGame g₁ g₂ pair A true) : ℝ) ≤
      (Game.advantage (linEncGame (q := q) (dlinPKDist (q := q) g₁)
          (cpaAnonToLinEnc g₁ g₂ pair A) false)
        (linEncGame (q := q) (dlinPKDist (q := q) g₁)
          (cpaAnonToLinEnc g₁ g₂ pair A) true) : ℝ) +
        2 * (q₁ : ℝ) / (q : ℝ) ^ 4 := by
  have hf := advantage_cpaAnonGame_linEncGame_le g₁ g₂ pair hg₁ A hA false
  have ht := advantage_cpaAnonGame_linEncGame_le g₁ g₂ pair hg₁ A hA true
  have hmid : Game.advantage
      (linEncGame (q := q) (dlinPKDist (q := q) g₁) (cpaAnonToLinEnc g₁ g₂ pair A) false)
      (linEncGame (q := q) (dlinPKDist (q := q) g₁) (cpaAnonToLinEnc g₁ g₂ pair A) true) ≤
      Game.advantage
        (linEncGame (q := q) (dlinPKDist (q := q) g₁) (cpaAnonToLinEnc g₁ g₂ pair A) false)
        (linEncGame (q := q) (dlinPKDist (q := q) g₁) (cpaAnonToLinEnc g₁ g₂ pair A) true) :=
    le_rfl
  have hnn : Game.advantage (cpaAnonGame g₁ g₂ pair A false) (cpaAnonGame g₁ g₂ pair A true) ≤
      Game.advantage
        (linEncGame (q := q) (dlinPKDist (q := q) g₁) (cpaAnonToLinEnc g₁ g₂ pair A) false)
        (linEncGame (q := q) (dlinPKDist (q := q) g₁) (cpaAnonToLinEnc g₁ g₂ pair A) true) +
      ((q₁ : ℝ≥0) / (q : ℝ≥0) ^ 4 + (q₁ : ℝ≥0) / (q : ℝ≥0) ^ 4) := by
    game_trans using [hf, hmid, ht]
  have hreal : (Game.advantage (cpaAnonGame g₁ g₂ pair A false)
        (cpaAnonGame g₁ g₂ pair A true) : ℝ) ≤
      (Game.advantage
        (linEncGame (q := q) (dlinPKDist (q := q) g₁) (cpaAnonToLinEnc g₁ g₂ pair A) false)
        (linEncGame (q := q) (dlinPKDist (q := q) g₁) (cpaAnonToLinEnc g₁ g₂ pair A) true) : ℝ) +
      ((q₁ : ℝ) / (q : ℝ) ^ 4 + (q₁ : ℝ) / (q : ℝ) ^ 4) := by
    exact_mod_cast hnn
  have htwo : (q₁ : ℝ) / (q : ℝ) ^ 4 + (q₁ : ℝ) / (q : ℝ) ^ 4 = 2 * (q₁ : ℝ) / (q : ℝ) ^ 4 := by
    ring
  linarith

/-- Fixed-group typed ROM step toward CPA-full-anonymity from Decision Linear (DLIN)
([BonehBoyenShacham2004], Theorem 5.2 and §3.2.1, pp. 3–4, 8–9; not an asymptotic PPT headline):
composes `advantage_cpaAnonGame_le_linEnc` with `advantage_linEncGame_eq_two_mul_dlin`. -/
theorem advantage_cpaAnonGame_le_dlin (g₁ : G₁) (g₂ : G₂)
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (hg₁ : g₁ ≠ 0)
    (A : CPAAnonAdversary G₁ G₂ GT Msg q n) {q₁ : ℕ}
    (hA : ∀ gpk gsk, IsQueryBounded (A.choose gpk gsk) q₁) :
    (Game.advantage (cpaAnonGame g₁ g₂ pair A false) (cpaAnonGame g₁ g₂ pair A true) : ℝ) ≤
      2 * (Game.advantage
        (dlinRealGame (q := q) (dlinPKDist (q := q) g₁) (cpaAnonToDLIN g₁ g₂ pair A))
        (dlinRandGame (q := q) (dlinPKDist (q := q) g₁) (cpaAnonToDLIN g₁ g₂ pair A)) : ℝ) +
        2 * (q₁ : ℝ) / (q : ℝ) ^ 4 := by
  have h := advantage_cpaAnonGame_le_linEnc g₁ g₂ pair hg₁ A hA
  rw [advantage_linEncGame_eq_two_mul_dlin] at h
  push_cast at h
  exact h

end Anonymity

/-! ### 3. Fixed-Group `k`-SDH Game and Polynomial Embedding/Extraction -/

section QSDHAlgebra

variable {G₁ G₂ GT : Type} {q n : ℕ} [Fact q.Prime]
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- `k`-SDH power table `(g₂, γ • g₂, γ² • g₂, …, γ^k • g₂)`
([BonehBoyenShacham2004], §3.1, p. 3). -/
@[expose] def sdhPowers (g₂ : G₂) (k : ℕ) (γ : ZMod q) : Fin (k + 1) → G₂ :=
  fun j => γ ^ j.val • g₂

/-- Fixed-group `k`-SDH experiment ([BonehBoyenShacham2004], §3.1, p. 3): draws uniform
`γ ← ZMod q`, hands `sdhPowers g₂ k γ` to `B`, and accepts `(A, x)` when `γ + x ≠ 0` and
`A = (γ + x)⁻¹ • g₁`. -/
@[expose] noncomputable def sdhGame [DecidableEq G₁] (g₁ : G₁) (g₂ : G₂) (k : ℕ)
    (B : (Fin (k + 1) → G₂) → PMF (MemberSecretKey G₁ q)) : Game := do
  let γ ← PMF.uniformOfFintype (ZMod q)
  let sol ← B (sdhPowers g₂ k γ)
  return decide (γ + sol.x ≠ 0 ∧ sol.A = (γ + sol.x)⁻¹ • g₁)

/-- Lift any `k`-SDH adversary `B` to a `(k + 1)`-SDH adversary by ignoring the `(k + 1)`-th
power. -/
@[expose] def sdhLiftDeg {k : ℕ} (B : (Fin (k + 1) → G₂) → PMF (MemberSecretKey G₁ q)) :
    (Fin (k + 2) → G₂) → PMF (MemberSecretKey G₁ q) :=
  fun powers => B (fun j => powers j.castSucc)

/-- `sdhLiftDeg` preserves the exact `sdhGame` law. -/
theorem sdhGame_sdhLiftDeg_eq [DecidableEq G₁] (g₁ : G₁) (g₂ : G₂) (k : ℕ)
    (B : (Fin (k + 1) → G₂) → PMF (MemberSecretKey G₁ q)) :
    sdhGame g₁ g₂ (k + 1) (sdhLiftDeg B) = sdhGame g₁ g₂ k B := rfl

/-- Evaluate a degree-`≤ k` polynomial `p ∈ (ZMod q)[X]` in the exponent of a `k`-SDH power
table. -/
@[expose] def evalPowers {k : ℕ} (p : Polynomial (ZMod q)) (powers : Fin (k + 1) → G₂) : G₂ :=
  ∑ j : Fin (k + 1), p.coeff j.val • powers j

/-- On `sdhPowers g₂ k γ`, evaluating a polynomial `p` of degree `≤ k` yields `p.eval γ • g₂`. -/
theorem evalPowers_sdhPowers {k : ℕ} (g₂ : G₂) (γ : ZMod q) (p : Polynomial (ZMod q))
    (hdeg : p.natDegree ≤ k) :
    evalPowers p (sdhPowers g₂ k γ) = p.eval γ • g₂ := by
  have heval : p.eval γ = ∑ j : Fin (k + 1), p.coeff j.val * γ ^ j.val := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), ← Fin.sum_univ_eq_sum_range]
  rw [evalPowers, heval, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sdhPowers, mul_smul]

/-- Blinded linear product `f(X) = β * ∏_{i ∈ S} (X + xs i)` for the `k`-SDH polynomial
embedding ([BonehBoyenShacham2004], §5.1, p. 11). -/
@[expose] noncomputable def bbPoly (β : (ZMod q)ˣ) (S : Finset (Fin n)) (xs : Fin n → ZMod q) :
    Polynomial (ZMod q) :=
  Polynomial.C (β : ZMod q) * ∏ i ∈ S, (Polynomial.X + Polynomial.C (xs i))

/-- Degree bound `(bbPoly β S xs).natDegree ≤ S.card`. -/
theorem natDegree_bbPoly_le (β : (ZMod q)ˣ) (S : Finset (Fin n)) (xs : Fin n → ZMod q) :
    (bbPoly β S xs).natDegree ≤ S.card := by
  nat_degree [bbPoly]

/-- Degree bound `(X * bbPoly β S xs).natDegree ≤ S.card + 1`. -/
theorem natDegree_X_mul_bbPoly_le (β : (ZMod q)ˣ) (S : Finset (Fin n)) (xs : Fin n → ZMod q) :
    (Polynomial.X * bbPoly β S xs).natDegree ≤ S.card + 1 := by
  have hbb := natDegree_bbPoly_le β S xs
  nat_degree

/-- Evaluation of `bbPoly β S xs` at `γ`. -/
theorem eval_bbPoly (β : (ZMod q)ˣ) (S : Finset (Fin n)) (xs : Fin n → ZMod q) (γ : ZMod q) :
    (bbPoly β S xs).eval γ = (β : ZMod q) * ∏ i ∈ S, (γ + xs i) := by
  simp [bbPoly, Polynomial.eval_prod]

/-- Output of the `k`-SDH polynomial setup ([BonehBoyenShacham2004], §5.1, p. 11): re-randomized
generators `(g₁', g₂', w')` and member keys `keys` (valid SDH pairs for every `i ∈ S`). -/
structure BBSetupData (G₁ G₂ : Type) (q n : ℕ) where
  /-- Re-randomized base generator `g₁' = f(γ) • g₁`. -/
  g₁' : G₁
  /-- Re-randomized base generator `g₂' = f(γ) • g₂`. -/
  g₂' : G₂
  /-- Issuer public key `w' = γ • g₂'`. -/
  w' : G₂
  /-- Member SDH keys (valid for every `i ∈ S`). -/
  keys : Fin n → MemberSecretKey G₁ q

/-- Construct `(g₁', g₂', w')` and SDH pairs `{(Aᵢ, xs i)}_{i ∈ S}` from a `k`-SDH power table
`powers` using `bbPoly` ([BonehBoyenShacham2004], §5.1, p. 11). -/
@[expose] noncomputable def bbSetup {k : ℕ} (ψ : G₂ →ₗ[ZMod q] G₁)
    (powers : Fin (k + 1) → G₂) (β : (ZMod q)ˣ) (S : Finset (Fin n)) (xs : Fin n → ZMod q) :
    BBSetupData G₁ G₂ q n :=
  let f := bbPoly β S xs
  let g₂' := evalPowers f powers
  { g₁' := ψ g₂'
    g₂' := g₂'
    w' := evalPowers (Polynomial.X * f) powers
    keys := fun i => ⟨ψ (evalPowers (bbPoly β (S.erase i) xs) powers), xs i⟩ }

/-- Correctness of `bbSetup` on `sdhPowers g₂ k γ`: when `S.card + 1 ≤ k` and `∀ i ∈ S,
γ + xs i ≠ 0`, setting `α := (bbPoly β S xs).eval γ ≠ 0`, we obtain `g₁' = α • g₁`, `g₂' = α • g₂`,
`w' = γ • g₂'`, and `keys i = mkMemberKey g₁' γ (xs i)` for every `i ∈ S`. -/
theorem bbSetup_sdhPowers {k : ℕ} (g₁ : G₁) (g₂ : G₂) (ψ : G₂ →ₗ[ZMod q] G₁) (hψ : ψ g₂ = g₁)
    (γ : ZMod q) (β : (ZMod q)ˣ) (S : Finset (Fin n)) (xs : Fin n → ZMod q)
    (hk : S.card + 1 ≤ k) (hγ : ∀ i ∈ S, γ + xs i ≠ 0) :
    let data := bbSetup ψ (sdhPowers g₂ k γ) β S xs
    let α : ZMod q := (bbPoly β S xs).eval γ
    α ≠ 0 ∧ data.g₁' = α • g₁ ∧ data.g₂' = α • g₂ ∧ data.w' = γ • data.g₂' ∧
      ∀ i ∈ S, data.keys i = mkMemberKey data.g₁' γ (xs i) := by
  intro data α
  have hα : α ≠ 0 := by
    change (bbPoly β S xs).eval γ ≠ 0
    rw [eval_bbPoly]
    exact mul_ne_zero β.ne_zero (Finset.prod_ne_zero_iff.mpr hγ)
  have hg₂ : data.g₂' = α • g₂ :=
    evalPowers_sdhPowers g₂ γ (bbPoly β S xs) ((natDegree_bbPoly_le β S xs).trans (by omega))
  have hg₁ : data.g₁' = α • g₁ := by
    change ψ data.g₂' = α • g₁
    rw [hg₂, map_smul, hψ]
  have hw : data.w' = γ • data.g₂' := by
    change evalPowers (Polynomial.X * bbPoly β S xs) (sdhPowers g₂ k γ) = γ • data.g₂'
    rw [evalPowers_sdhPowers g₂ γ _ ((natDegree_X_mul_bbPoly_le β S xs).trans hk),
      Polynomial.eval_mul, Polynomial.eval_X, mul_smul, hg₂]
  refine ⟨hα, hg₁, hg₂, hw, fun i hi => ?_⟩
  ext
  · change ψ (evalPowers (bbPoly β (S.erase i) xs) (sdhPowers g₂ k γ)) =
      (γ + xs i)⁻¹ • data.g₁'
    have hdeg_i : (bbPoly β (S.erase i) xs).natDegree ≤ k :=
      (natDegree_bbPoly_le β (S.erase i) xs).trans
        ((Finset.card_erase_le).trans (by omega))
    rw [evalPowers_sdhPowers g₂ γ _ hdeg_i, map_smul, hψ, hg₁, smul_smul]
    congr 1
    have hmul : (γ + xs i) * (bbPoly β (S.erase i) xs).eval γ = α := by
      rw [eval_bbPoly]
      change (γ + xs i) * ((β : ZMod q) * ∏ j ∈ S.erase i, (γ + xs j)) = (bbPoly β S xs).eval γ
      rw [eval_bbPoly, ← mul_left_comm, Finset.mul_prod_erase S (fun j => γ + xs j) hi]
    rw [← hmul, ← mul_assoc, inv_mul_cancel₀ (hγ i hi), one_mul]
  · rfl

/-- `k`-SDH polynomial extraction: given a fresh SDH pair `sk = (A, x)` for the embedded key
`bbSetup`, divide `bbPoly β S xs` by `X + C x` to obtain `((γ + x)⁻¹ • g₁, x)`
([BonehBoyenShacham2004], §5.1, pp. 11–12). -/
@[expose] noncomputable def bbExtractSDH {k : ℕ} (ψ : G₂ →ₗ[ZMod q] G₁)
    (powers : Fin (k + 1) → G₂) (β : (ZMod q)ˣ) (S : Finset (Fin n)) (xs : Fin n → ZMod q)
    (sk : MemberSecretKey G₁ q) : MemberSecretKey G₁ q :=
  let f := bbPoly β S xs
  let qPoly := f /ₘ (Polynomial.X + Polynomial.C sk.x)
  let r := f.eval (-sk.x)
  ⟨r⁻¹ • (sk.A - ψ (evalPowers qPoly powers)), sk.x⟩

/-- Soundness of `bbExtractSDH` ([BonehBoyenShacham2004], §5.1, pp. 11–12): if `S.card + 1 ≤ k`,
`∀ i ∈ S, γ + xs i ≠ 0`, `pair` is left non-degenerate at `g₂`, `g₁ ≠ 0`, and `sk` is an SDH pair
for the embedded `gpk` with `∀ i ∈ S, sk.x ≠ xs i`, then `bbExtractSDH` outputs a valid `k`-SDH
solution `(γ + sk.x)⁻¹ • g₁` with `γ + sk.x ≠ 0`. -/
theorem bbExtractSDH_sound {k : ℕ} (g₁ : G₁) (g₂ : G₂)
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (ψ : G₂ →ₗ[ZMod q] G₁) (hψ : ψ g₂ = g₁)
    (hg₁ : g₁ ≠ 0) (hnd : ∀ a : G₁, pair a g₂ = 0 → a = 0)
    (γ : ZMod q) (β : (ZMod q)ˣ) (S : Finset (Fin n)) (xs : Fin n → ZMod q)
    (hk : S.card + 1 ≤ k) (hγ : ∀ i ∈ S, γ + xs i ≠ 0)
    (h u v : G₁) (sk : MemberSecretKey G₁ q)
    (hsdh : IsSDHPair ⟨(bbSetup ψ (sdhPowers g₂ k γ) β S xs).g₁',
      (bbSetup ψ (sdhPowers g₂ k γ) β S xs).g₂', h, u, v,
      (bbSetup ψ (sdhPowers g₂ k γ) β S xs).w', pair⟩ sk)
    (hfresh : ∀ i ∈ S, sk.x ≠ xs i) :
    let sol := bbExtractSDH ψ (sdhPowers g₂ k γ) β S xs sk
    γ + sol.x ≠ 0 ∧ sol.A = (γ + sol.x)⁻¹ • g₁ := by
  obtain ⟨hα, hg₁', hg₂', hw', -⟩ :=
    bbSetup_sdhPowers g₁ g₂ ψ hψ γ β S xs hk hγ
  let data := bbSetup ψ (sdhPowers g₂ k γ) β S xs
  let gpk : GroupPublicKey G₁ G₂ GT q := ⟨data.g₁', data.g₂', h, u, v, data.w', pair⟩
  have hnd' : ∀ a : G₁, gpk.pair a gpk.g₂ = 0 → a = 0 := by
    intro a ha
    have hsmul : (bbPoly β S xs).eval γ • pair a g₂ = 0 := by
      change pair a data.g₂' = 0 at ha
      rw [hg₂', map_smul] at ha
      exact ha
    exact hnd a ((smul_eq_zero.mp hsmul).resolve_left hα)
  have hpair_ne : gpk.pair gpk.g₁ gpk.g₂ ≠ 0 := fun h0 =>
    hg₁ ((smul_eq_zero.mp (hg₁' ▸ hnd' gpk.g₁ h0)).resolve_left hα)
  have hγx : γ + sk.x ≠ 0 := fun h0 =>
    not_isSDHPair_of_add_eq_zero gpk γ hw' hpair_ne sk h0 hsdh
  have hskA : sk.A = ((γ + sk.x)⁻¹ * (bbPoly β S xs).eval γ) • g₁ := by
    have heq := congrArg MemberSecretKey.A
      (eq_mkMemberKey_of_isSDHPair gpk γ hw' hnd' sk hγx hsdh)
    change sk.A = (γ + sk.x)⁻¹ • data.g₁' at heq
    rw [hg₁', smul_smul] at heq
    exact heq
  let f := bbPoly β S xs
  have hmonic : (Polynomial.X + Polynomial.C sk.x).Monic := Polynomial.monic_X_add_C sk.x
  have hdiv := Polynomial.modByMonic_add_div f (Polynomial.X + Polynomial.C sk.x)
  have hmod : f %ₘ (Polynomial.X + Polynomial.C sk.x) = Polynomial.C (f.eval (-sk.x)) := by
    have hx : Polynomial.X + Polynomial.C sk.x = Polynomial.X - Polynomial.C (-sk.x) := by
      rw [map_neg, sub_neg_eq_add]
    rw [hx, Polynomial.modByMonic_X_sub_C_eq_C_eval]
  have hr_ne : f.eval (-sk.x) ≠ 0 := by
    rw [eval_bbPoly]
    refine mul_ne_zero β.ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi h0 => ?_)
    exact hfresh i hi (neg_add_eq_zero.mp h0)
  have hqdeg : (f /ₘ (Polynomial.X + Polynomial.C sk.x)).natDegree ≤ k := by
    rw [Polynomial.natDegree_divByMonic f hmonic]
    exact (Nat.sub_le _ _).trans ((natDegree_bbPoly_le β S xs).trans (by omega))
  have hfeval : f.eval γ = f.eval (-sk.x) + (γ + sk.x) *
      (f /ₘ (Polynomial.X + Polynomial.C sk.x)).eval γ := by
    have h := congrArg (Polynomial.eval γ) hdiv
    rw [hmod, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C] at h
    exact h.symm
  refine ⟨hγx, ?_⟩
  change (f.eval (-sk.x))⁻¹ •
      (sk.A - ψ (evalPowers (f /ₘ (Polynomial.X + Polynomial.C sk.x)) (sdhPowers g₂ k γ))) =
    (γ + sk.x)⁻¹ • g₁
  rw [evalPowers_sdhPowers g₂ γ _ hqdeg, map_smul, hψ, hskA, ← sub_smul, smul_smul]
  congr 1
  rw [hfeval]
  field_simp [hγx, hr_ne]
  ring

end QSDHAlgebra

/-! ### 4. Concrete Non-Vacuity Witnesses -/

/-- Concrete `q = 7, n = 2` non-vacuity witness exercising:
1. A non-trivial `CPAAnonAdversary` that queries the random oracle in Phase 1 (within query bound
   `q₁ = 1`) and inspects the challenge signature in Phase 2, together with a non-trivial
   collision error bound `2 * 1 / 7 ^ 4 < 1`.
2. The `k`-SDH polynomial embedding/extraction (`bbSetup_sdhPowers` and `bbExtractSDH_sound`) on a
   concrete `3`-SDH instance over `ZMod 7` with `γ = 2, β = 3, xs = ![1, 4]` and a fresh SDH pair
   at `x = 3`, recovering the exact `3`-SDH solution `(2 + 3)⁻¹ • 1 = 3` in `ZMod 7`. -/
private example :
    Nat.Prime 7 ∧
    (∃ A : CPAAnonAdversary (ZMod 7) (ZMod 7) (ZMod 7) Bool 7 2,
      (∀ gpk gsk, IsQueryBounded (A.choose gpk gsk) 1) ∧
      (2 * (1 : ℝ) / (7 : ℝ) ^ 4 < 1)) ∧
    (∀ [Fact (Nat.Prime 7)],
      let ψ : ZMod 7 →ₗ[ZMod 7] ZMod 7 := LinearMap.id
      let β : (ZMod 7)ˣ := Units.mk 3 5 rfl rfl
      let xs : Fin 2 → ZMod 7 := ![1, 4]
      let data := bbSetup (q := 7) ψ (sdhPowers (1 : ZMod 7) 3 (2 : ZMod 7)) β Finset.univ xs
      let skFresh : MemberSecretKey (ZMod 7) 7 := mkMemberKey data.g₁' 2 3
      let sol := bbExtractSDH (q := 7) ψ (sdhPowers (1 : ZMod 7) 3 (2 : ZMod 7)) β Finset.univ xs
        skFresh
      sol = ⟨3, 3⟩) := by
  refine ⟨by decide, ?_, ?_⟩
  · let A : CPAAnonAdversary (ZMod 7) (ZMod 7) (ZMod 7) Bool 7 2 :=
      { State := ZMod 7
        choose := fun gpk _ => do
          let ct : LinearCiphertext (ZMod 7) := ⟨0, 0, gpk.g₁⟩
          let c ← OracleComp.query (spec := fun _ : HashQuery (ZMod 7) (ZMod 7) Bool => ZMod 7)
            ⟨true, ct, (fun _ => 0, 0)⟩
          return ⟨0, 1, true, c⟩
        guess := fun σ st => pure (decide (σ.c = st)) }
    refine ⟨A, fun gpk _ => ?_, by norm_num⟩
    exact IsCostBounded.liftBind _ _ 0 fun _ => IsCostBounded.pure _ 0
  · have h21 : (2 : ZMod 7) + 1 ≠ 0 := by decide
    have h24 : (2 : ZMod 7) + 4 ≠ 0 := by decide
    have h23 : (2 : ZMod 7) + 3 ≠ 0 := by decide
    have h31 : (3 : ZMod 7) ≠ 1 := by decide
    have h34 : (3 : ZMod 7) ≠ 4 := by decide
    have h10 : (1 : ZMod 7) ≠ 0 := by decide
    intro h7
    dsimp only
    let pair : ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7 := LinearMap.mul (ZMod 7) (ZMod 7)
    let ψ : ZMod 7 →ₗ[ZMod 7] ZMod 7 := LinearMap.id
    let β : (ZMod 7)ˣ := Units.mk 3 5 rfl rfl
    let xs : Fin 2 → ZMod 7 := ![1, 4]
    have hγ : ∀ i ∈ (Finset.univ : Finset (Fin 2)), (2 : ZMod 7) + xs i ≠ 0 := by
      intro i _
      fin_cases i
      · exact h21
      · exact h24
    have hcard : (Finset.univ : Finset (Fin 2)).card + 1 ≤ 3 := by decide
    have hsetup := bbSetup_sdhPowers (q := 7) (k := 3) (1 : ZMod 7) (1 : ZMod 7) ψ rfl 2 β
      Finset.univ xs hcard hγ
    have hsdh : IsSDHPair
        (⟨(bbSetup (q := 7) ψ (sdhPowers (1 : ZMod 7) 3 (2 : ZMod 7)) β Finset.univ xs).g₁',
          (bbSetup (q := 7) ψ (sdhPowers (1 : ZMod 7) 3 (2 : ZMod 7)) β Finset.univ xs).g₂',
          1, 1, 1,
          (bbSetup (q := 7) ψ (sdhPowers (1 : ZMod 7) 3 (2 : ZMod 7)) β Finset.univ xs).w',
          pair⟩ :
          GroupPublicKey (ZMod 7) (ZMod 7) (ZMod 7) 7)
        (mkMemberKey
          (bbSetup (q := 7) ψ (sdhPowers (1 : ZMod 7) 3 (2 : ZMod 7)) β Finset.univ xs).g₁' 2 3) :=
      isSDHPair_mkMemberKey _ 2 3 hsetup.2.2.2.1 h23
    have hfresh : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        (mkMemberKey
          (bbSetup (q := 7) ψ (sdhPowers (1 : ZMod 7) 3 (2 : ZMod 7)) β Finset.univ xs).g₁'
          2 3).x ≠ xs i := by
      intro i _
      fin_cases i
      · exact h31
      · exact h34
    have hnd : ∀ a : ZMod 7, pair a 1 = 0 → a = 0 := fun a ha => by simpa [pair] using ha
    have hsol := bbExtractSDH_sound (q := 7) (k := 3) (1 : ZMod 7) (1 : ZMod 7) pair ψ rfl
      h10 hnd 2 β Finset.univ xs hcard hγ 1 1 1 _ hsdh hfresh
    ext
    · rw [hsol.2]
      simp only [bbExtractSDH, mkMemberKey, smul_eq_mul, mul_one]
      exact inv_eq_of_mul_eq_one_right rfl
    · rfl

end Cslib.Crypto.Protocols.BBS04GroupSig
