/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Feldman
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
import CslibFrontier.Crypto.Protocols.ThresholdPRF

/-!
# Salted Random-Oracle `t`-out-of-`n` Threshold OPRF: Scheme, Correctness, and Share Soundness

Domain-separated salted random-oracle interface, threshold OPRF protocol algorithms, exact
evaluation correctness, unconditional Feldman share soundness, single-share corruption sensitivity,
and Chaum-Pedersen DLEQ share-verification integration over a finite field `F`, Shamir parameters
`params : Shamir.Params F Party` (quorum size `t = params.threshold + 1`), and `F`-module group
`G`.

Protocol summary under public salt `a : Salt` and domain-separated salted random oracle
`H : Salt x OPRFORequest X G -> OPRFOReply G Out` (`H_in(a, x)` in `G`, `H_out(a, (x, N))` in
`Out`):
1. Client blinds `x : X` with `rho : F*` as `M = rho * H_in(a, x)`.
2. Each participating server `i` in an authorized coalition `S` (`t <= S.card`) returns partial
   evaluation `Z_i = share_i * M` (optionally with Chaum-Pedersen DLEQ verification against its
   Feldman public verification key `Feldman.evalCommit C (params.point i)`).
3. Client verifies share validity, Lagrange-interpolates `Z = threshOPRFCombine params S partials`,
   unblinds `N = rho^(-1) * Z`, and outputs `H_out(a, (x, N))`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.OPRFORequest`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.OPRFOReply`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.SaltedThreshOPRFDomain`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.hashIn`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.hashOut`: domain-separated salted RO interface.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFBlind`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFPartialEval`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFCombine`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFUnblind`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFFinalize`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFEval`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFClientEval`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.ShareValid`: threshold OPRF protocol and DLEQ
  share-validity relation.

## Main results

* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFUnblind_combine_partialEval`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFClientEval_partialEval`: exact threshold
  evaluation correctness, independent of blinding factor `rho` and authorized coalition `S`.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.shareValid_partialEval`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFCombine_of_shareValid`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFClientEval_of_shareValid_commit`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFClientEval_eq_of_shareValid_two`:
  unconditional Feldman share soundness and cross-coalition/cross-blinding uniqueness.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFCombine_update_ne`: any single nonzero
  unverified share deviation strictly alters the combined group element.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.chaumPedersen_partialEval_complete`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.shareValid_of_chaumPedersen_fork`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.threshOPRFClientEval_of_chaumPedersen_forks`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.chaumPedersen_partialEval_hvzk`: Chaum-Pedersen DLEQ
  completeness, special-soundness share verification, and honest-verifier zero knowledge.
-/

namespace Cslib.Crypto.AIROM.SaltedThresholdOPRF

open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.ThresholdPRF

/-! ### Domain-Separated Salted Random Oracle Interface -/

/-- Domain-separated query payload for the salted threshold OPRF random oracle: `.hashIn x` hashes
an input `x` into `G`, and `.hashOut x elem` finalizes `(x, elem)` into `Out`. -/
public inductive OPRFORequest (X G : Type) where
  /-- Input-to-group hash query `H_in(a, x)`. -/
  | hashIn (x : X)
  /-- Output-finalization hash query `H_out(a, (x, elem))`. -/
  | hashOut (x : X) (elem : G)
  deriving DecidableEq

/-- Equivalence between `OPRFORequest X G` and `X + (X x G)`. -/
@[expose] public def OPRFORequest.equivSum (X G : Type) : OPRFORequest X G ≃ X ⊕ (X × G) where
  toFun
    | .hashIn x => .inl x
    | .hashOut x elem => .inr (x, elem)
  invFun
    | .inl x => .hashIn x
    | .inr (x, elem) => .hashOut x elem
  left_inv r := by cases r <;> rfl
  right_inv s := by rcases s with _ | ⟨_, _⟩ <;> rfl

public instance instFintypeOPRFORequest {X G : Type} [Fintype X] [Fintype G] :
    Fintype (OPRFORequest X G) :=
  Fintype.ofEquiv (X ⊕ (X × G)) (OPRFORequest.equivSum X G).symm

/-- Codomain record for the domain-separated salted threshold OPRF random oracle, carrying a group
element `groupElem : G` (used by `.hashIn`) and an output `output : Out` (used by `.hashOut`). -/
public structure OPRFOReply (G Out : Type) where
  /-- Group element component used by `.hashIn` queries. -/
  groupElem : G
  /-- Final output component used by `.hashOut` queries. -/
  output : Out
  deriving DecidableEq

/-- Equivalence between `OPRFOReply G Out` and `G x Out`. -/
@[expose] public def OPRFOReply.equivProd (G Out : Type) : OPRFOReply G Out ≃ G × Out where
  toFun r := (r.groupElem, r.output)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

public instance instFintypeOPRFOReply {G Out : Type} [Fintype G] [Fintype Out] :
    Fintype (OPRFOReply G Out) :=
  Fintype.ofEquiv (G × Out) (OPRFOReply.equivProd G Out).symm

public instance instNonemptyOPRFOReply {G Out : Type} [Nonempty G] [Nonempty Out] :
    Nonempty (OPRFOReply G Out) :=
  ⟨⟨Classical.arbitrary G, Classical.arbitrary Out⟩⟩

/-- Domain `Salt x OPRFORequest X G` of the salted threshold OPRF random oracle. -/
public abbrev SaltedThreshOPRFDomain (Salt X G : Type) : Type :=
  Salt × OPRFORequest X G

/-- Input-to-group hash `H_in(a, x) : G` extracted from a salted threshold OPRF oracle `H`. -/
@[expose] public def hashIn {Salt X G Out : Type}
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (a : Salt) (x : X) : G :=
  (H (a, .hashIn x)).groupElem

/-- Output-finalization hash `H_out(a, (x, elem)) : Out` extracted from a salted threshold OPRF
oracle `H`. -/
@[expose] public def hashOut {Salt X G Out : Type}
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (a : Salt) (x : X)
    (elem : G) : Out :=
  (H (a, .hashOut x elem)).output

/-! ### Protocol Algorithms, Exact Correctness, and Share Soundness -/

section Scheme

variable {F Party G Salt X Out : Type}
  [Field F] [Fintype Party] [AddCommGroup G] [Module F G]

/-- Client blinding step: `M = rho * H_in(a, x)` for invertible blinding scalar `rho : F*`. -/
@[expose] public def threshOPRFBlind
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (a : Salt) (x : X) (ρ : Fˣ) : G :=
  (ρ : F) • hashIn H a x

/-- Server partial evaluation on a blinded element `M : G` using secret share `share : F`. -/
@[expose] public def threshOPRFPartialEval (share : F) (M : G) : G :=
  share • M

/-- Client Lagrange aggregation of participating coalition `S`'s partial evaluations
`partials : S -> G` at `0` via `Shamir.combine`. -/
@[expose] public noncomputable def threshOPRFCombine (params : Shamir.Params F Party)
    (S : Finset Party) (partials : S → G) : G :=
  open scoped Classical in
  Shamir.combine params S fun i => if hi : i ∈ S then partials ⟨i, hi⟩ else 0

/-- Client unblinding step: `N = rho^(-1) * Z`. -/
@[expose] public def threshOPRFUnblind (ρ : Fˣ) (Z : G) : G :=
  (ρ : F)⁻¹ • Z

/-- Client finalization step: `H_out(a, (x, N))`. -/
@[expose] public def threshOPRFFinalize
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (a : Salt) (x : X) (N : G) : Out :=
  hashOut H a x N

/-- Reference centralized OPRF evaluation `H_out(a, (x, sk * H_in(a, x)))`. -/
@[expose] public def threshOPRFEval
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (a : Salt) (sk : F) (x : X) : Out :=
  hashOut H a x (sk • hashIn H a x)

/-- End-to-end client evaluation from authorized coalition `S`'s partial evaluations `partials`:
Lagrange-combine, unblind with `rho^(-1)`, and finalize with `H_out(a, (x, N))`. -/
@[expose] public noncomputable def threshOPRFClientEval (params : Shamir.Params F Party)
    (S : Finset Party) (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out)
    (a : Salt) (x : X) (ρ : Fˣ) (partials : S → G) : Out :=
  threshOPRFFinalize H a x (threshOPRFUnblind ρ (threshOPRFCombine params S partials))

/-- Algebraic discrete-log equality (DLEQ) share-validity predicate over scalar field `F` for
partial evaluation `Z` on blinded query `M` against generator `g` and per-server verification key
`vk`. -/
@[expose] public def ShareValid (F : Type) {G : Type} [SMul F G] (g vk M Z : G) : Prop :=
  ∃ s : F, s • g = vk ∧ s • M = Z

private theorem threshOPRFCombine_eq_combine (params : Shamir.Params F Party) (S : Finset Party)
    (f : Party → G) :
    threshOPRFCombine params S (fun i : S => f i.val) = Shamir.combine params S f := by
  classical
  simp only [threshOPRFCombine, Shamir.combine]
  exact Finset.sum_congr rfl fun i _ => by simp [i.property]

/-- **Exact Unblinded Group-Element Correctness.** For any authorized coalition `S`
(`params.threshold + 1 <= S.card`) and any blinding factor `rho : F*`, combining honest partial
evaluations on `threshOPRFBlind H a x rho` and unblinding yields `sk * H_in(a, x)`, independent of
`rho` and `S`. -/
public theorem threshOPRFUnblind_combine_partialEval (params : Shamir.Params F Party)
    (r : Shamir.Randomness params) (sk : F) {S : Finset Party} (hS : Shamir.authorized params S)
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (a : Salt) (x : X) (ρ : Fˣ) :
    threshOPRFUnblind ρ
        (threshOPRFCombine params S fun i =>
          threshOPRFPartialEval (Shamir.share params r sk i.val) (threshOPRFBlind H a x ρ)) =
      sk • hashIn H a x := by
  rw [threshOPRFCombine_eq_combine params S
    (fun i => threshOPRFPartialEval (Shamir.share params r sk i) (threshOPRFBlind H a x ρ))]
  simp only [threshOPRFPartialEval, threshOPRFUnblind, threshOPRFBlind, Shamir.combine,
    Shamir.sum_lagrangeWeightAtZero_smul_share_smul params r sk hS]
  rw [smul_comm (ρ : F)⁻¹ sk, ← mul_smul (ρ : F)⁻¹ (ρ : F), inv_mul_cancel₀ ρ.ne_zero, one_smul]

/-- **Exact Threshold OPRF Evaluation Correctness.** Any authorized coalition `S` of honest servers
reproduces `threshOPRFEval H a sk x = H_out(a, (x, sk * H_in(a, x)))`, independent of blinding
factor `rho` and coalition `S`. -/
public theorem threshOPRFClientEval_partialEval (params : Shamir.Params F Party)
    (r : Shamir.Randomness params) (sk : F) {S : Finset Party} (hS : Shamir.authorized params S)
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (a : Salt) (x : X) (ρ : Fˣ) :
    threshOPRFClientEval params S H a x ρ
        (fun i =>
          threshOPRFPartialEval (Shamir.share params r sk i.val) (threshOPRFBlind H a x ρ)) =
      threshOPRFEval H a sk x := by
  rw [threshOPRFClientEval, threshOPRFUnblind_combine_partialEval params r sk hS H a x ρ]
  rfl

/-- Completeness of `ShareValid`: every honest server's partial evaluation satisfies `ShareValid`
against its Feldman public verification key `Feldman.evalCommit (Feldman.commit params g r sk)
(params.point i)`. -/
public theorem shareValid_partialEval (params : Shamir.Params F Party) (g : G)
    (r : Shamir.Randomness params) (sk : F) (i : Party) (M : G) :
    ShareValid F g
      (Shamir.Feldman.evalCommit (Shamir.Feldman.commit params g r sk) (params.point i)) M
      (threshOPRFPartialEval (Shamir.share params r sk i) M) :=
  ⟨Shamir.share params r sk i, Shamir.Feldman.verifyShare_commit params g r sk i, rfl⟩

/-- **Unconditional Algebraic Share Soundness (Arbitrary Commitment Vector).** Given any
commitment vector `C : Fin (params.threshold + 1) -> G` (even from a potentially malicious dealer)
and any authorized coalition `S` whose partial evaluations satisfy `ShareValid` against `C`, there
exists a scalar `sk : F` with `sk * g = C 0` (uniquely determined whenever `g != 0`) such that
`threshOPRFCombine params S partials = sk * M`. -/
public theorem threshOPRFCombine_of_shareValid (params : Shamir.Params F Party) (g : G)
    (C : Fin (params.threshold + 1) → G) {S : Finset Party}
    (hS : Shamir.authorized params S) (M : G) (partials : S → G)
    (hver : ∀ i : S,
      ShareValid F g (Shamir.Feldman.evalCommit C (params.point i.val)) M (partials i)) :
    ∃ sk : F, sk • g = C 0 ∧ threshOPRFCombine params S partials = sk • M := by
  classical
  let σ : S → F := fun i => Classical.choose (hver i)
  have hσ_vk (i : S) : Shamir.Feldman.verifyShare params g C i.val (σ i) :=
    (Classical.choose_spec (hver i)).1
  have hσ_M (i : S) : σ i • M = partials i := (Classical.choose_spec (hver i)).2
  refine ⟨Shamir.reconstruct params S σ,
    Shamir.Feldman.reconstruct_smul_eq_commit_zero_of_verified params g C hS σ hσ_vk, ?_⟩
  rw [Shamir.reconstruct, Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero,
    Finset.sum_smul, threshOPRFCombine, Shamir.combine]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [i.property, ↓reduceDIte, Subtype.eta]
    rw [← hσ_M i, mul_smul, smul_comm]

/-- **Share Soundness Against Honest Feldman Commitments.** Whenever `g != 0`, any authorized
coalition `S` whose partial evaluations on `M = threshOPRFBlind H a x rho` satisfy `ShareValid`
against `Feldman.commit params g r sk` reproduces `threshOPRFEval H a sk x`, independent of `rho`
and `S`. -/
public theorem threshOPRFClientEval_of_shareValid_commit (params : Shamir.Params F Party) {g : G}
    (hg : g ≠ 0) (r : Shamir.Randomness params) (sk : F) {S : Finset Party}
    (hS : Shamir.authorized params S) (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out)
    (a : Salt) (x : X) (ρ : Fˣ) (partials : S → G)
    (hver : ∀ i : S, ShareValid F g
      (Shamir.Feldman.evalCommit (Shamir.Feldman.commit params g r sk) (params.point i.val))
      (threshOPRFBlind H a x ρ) (partials i)) :
    threshOPRFClientEval params S H a x ρ partials = threshOPRFEval H a sk x := by
  obtain ⟨sk', hsk'g, hcomb⟩ :=
    threshOPRFCombine_of_shareValid params g (Shamir.Feldman.commit params g r sk) hS
      (threshOPRFBlind H a x ρ) partials hver
  rw [Shamir.Feldman.commit_zero] at hsk'g
  have hsk : sk' = sk := smul_left_injective F hg hsk'g
  rw [threshOPRFClientEval, hcomb, hsk, threshOPRFUnblind, threshOPRFBlind,
    smul_comm (ρ : F)⁻¹ sk, ← mul_smul (ρ : F)⁻¹ (ρ : F), inv_mul_cancel₀ ρ.ne_zero, one_smul]
  rfl

/-- **Cross-Coalition and Cross-Blinding Output Uniqueness.** For any commitment vector `C` (even
without an honest dealing), whenever `g != 0`, any two authorized coalitions `S1, S2` and any two
blinding factors `rho1, rho2 : F*` with verified partial evaluations against `C` produce the exact
same final threshold OPRF output. -/
public theorem threshOPRFClientEval_eq_of_shareValid_two (params : Shamir.Params F Party) {g : G}
    (hg : g ≠ 0) (C : Fin (params.threshold + 1) → G) {S₁ S₂ : Finset Party}
    (hS₁ : Shamir.authorized params S₁) (hS₂ : Shamir.authorized params S₂)
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (a : Salt) (x : X)
    (ρ₁ ρ₂ : Fˣ) (partials₁ : S₁ → G) (partials₂ : S₂ → G)
    (hver₁ : ∀ i : S₁, ShareValid F g (Shamir.Feldman.evalCommit C (params.point i.val))
      (threshOPRFBlind H a x ρ₁) (partials₁ i))
    (hver₂ : ∀ i : S₂, ShareValid F g (Shamir.Feldman.evalCommit C (params.point i.val))
      (threshOPRFBlind H a x ρ₂) (partials₂ i)) :
    threshOPRFClientEval params S₁ H a x ρ₁ partials₁ =
      threshOPRFClientEval params S₂ H a x ρ₂ partials₂ := by
  obtain ⟨sk₁, hsk₁, hcomb₁⟩ := threshOPRFCombine_of_shareValid params g C hS₁ _ partials₁ hver₁
  obtain ⟨sk₂, hsk₂, hcomb₂⟩ := threshOPRFCombine_of_shareValid params g C hS₂ _ partials₂ hver₂
  have hsk : sk₁ = sk₂ := smul_left_injective F hg (hsk₁.trans hsk₂.symm)
  simp only [threshOPRFClientEval, hcomb₁, hcomb₂, hsk, threshOPRFUnblind, threshOPRFBlind]
  rw [smul_comm (ρ₁ : F)⁻¹ sk₂, ← mul_smul (ρ₁ : F)⁻¹ (ρ₁ : F), inv_mul_cancel₀ ρ₁.ne_zero,
    one_smul, smul_comm (ρ₂ : F)⁻¹ sk₂, ← mul_smul (ρ₂ : F)⁻¹ (ρ₂ : F), inv_mul_cancel₀ ρ₂.ne_zero,
    one_smul]

/-- **Single-Share Corruption Sensitivity.** Without share verification, modifying any single
participating server `j`'s partial evaluation by a nonzero deviation `delta != 0` strictly alters
`threshOPRFCombine params S partials`. -/
public theorem threshOPRFCombine_update_ne [DecidableEq Party] (params : Shamir.Params F Party)
    (S : Finset Party) (partials : S → G) (j : S) {δ : G} (hδ : δ ≠ 0) :
    threshOPRFCombine params S (Function.update partials j (partials j + δ)) ≠
      threshOPRFCombine params S partials := by
  let total : Party → G := fun i => if hi : i ∈ S then partials ⟨i, hi⟩ else 0
  have horig : threshOPRFCombine params S partials = Shamir.combine params S total := by
    simp only [threshOPRFCombine, Shamir.combine]
    exact Finset.sum_congr rfl fun i _ => by simp [total, i.property]
  have hupd : threshOPRFCombine params S (Function.update partials j (partials j + δ)) =
      Shamir.combine params S (Function.update total j.val (total j.val + δ)) := by
    simp only [threshOPRFCombine, Shamir.combine]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · subst hij
      simp [total, i.property]
    · have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      simp [total, i.property, Function.update_of_ne hij, Function.update_of_ne hne]
  rw [hupd, horig]
  exact Shamir.combine_update_ne params S total j.property hδ

end Scheme

/-! ### Chaum-Pedersen DLEQ Share-Verification Integration -/

section ChaumPedersen

variable {q : ℕ} {Party G C Salt X Out : Type}
  [Fact q.Prime] [Fintype Party] [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

/-- Chaum-Pedersen DLEQ completeness for honest partial evaluations. -/
public theorem chaumPedersen_partialEval_complete (ι : C ↪ ZMod q)
    (params : Shamir.Params (ZMod q) Party) (g : G) (r : Shamir.Randomness params)
    (sk : ZMod q) (i : Party) (M : G) (c : C) {tz : (G × G) × ZMod q}
    (htz : tz ∈ ((SigmaProtocol.chaumPedersen ι g).transcript (Shamir.share params r sk i)
      (M, Shamir.Feldman.evalCommit (Shamir.Feldman.commit params g r sk) (params.point i),
        threshOPRFPartialEval (Shamir.share params r sk i) M) c).support) :
    (SigmaProtocol.chaumPedersen ι g).Accepts
      (M, Shamir.Feldman.evalCommit (Shamir.Feldman.commit params g r sk) (params.point i),
        threshOPRFPartialEval (Shamir.share params r sk i) M) tz.1 c tz.2 :=
  SigmaProtocol.chaumPedersen_complete (ι := ι) (g := g) (Shamir.share params r sk i)
    (M, Shamir.Feldman.evalCommit (Shamir.Feldman.commit params g r sk) (params.point i),
      threshOPRFPartialEval (Shamir.share params r sk i) M)
    ⟨Shamir.Feldman.verifyShare_commit params g r sk i, rfl⟩ c tz htz

/-- Chaum-Pedersen special soundness implies algebraic `ShareValid` share validity. -/
public theorem shareValid_of_chaumPedersen_fork (ι : C ↪ ZMod q) {g vk M Z : G}
    {t : G × G} {c₁ c₂ : C} {z₁ z₂ : ZMod q} (hc : c₁ ≠ c₂)
    (hacc₁ : (SigmaProtocol.chaumPedersen ι g).Accepts (M, vk, Z) t c₁ z₁)
    (hacc₂ : (SigmaProtocol.chaumPedersen ι g).Accepts (M, vk, Z) t c₂ z₂) :
    ShareValid (ZMod q) g vk M Z :=
  ⟨SigmaProtocol.linearExtract ι (M, vk, Z) t c₁ z₁ c₂ z₂,
    SigmaProtocol.chaumPedersen_specialSoundness (ι := ι) (g := g) (M, vk, Z)
      t c₁ z₁ c₂ z₂ hc hacc₁ hacc₂⟩

/-- **Chaum-Pedersen Threshold OPRF Soundness.** Given `g != 0` and accepting distinct-challenge
Chaum-Pedersen forks for every server `i in S` of an authorized coalition `S` against the honest
Feldman commitment `Feldman.commit params g r sk`, client evaluation reproduces `threshOPRFEval H a
sk x`, independent of blinding factor `rho` and coalition `S`. -/
public theorem threshOPRFClientEval_of_chaumPedersen_forks (ι : C ↪ ZMod q)
    (params : Shamir.Params (ZMod q) Party) (r : Shamir.Randomness params) (sk : ZMod q)
    {g : G} (hg : g ≠ 0) {S : Finset Party} (hS : Shamir.authorized params S)
    (H : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (a : Salt) (x : X)
    (ρ : (ZMod q)ˣ) (partials : S → G)
    (hforks : ∀ i : S, ∃ (t : G × G) (c₁ c₂ : C) (z₁ z₂ : ZMod q), c₁ ≠ c₂ ∧
      (SigmaProtocol.chaumPedersen ι g).Accepts
        (threshOPRFBlind H a x ρ,
          Shamir.Feldman.evalCommit (Shamir.Feldman.commit params g r sk) (params.point i.val),
          partials i) t c₁ z₁ ∧
      (SigmaProtocol.chaumPedersen ι g).Accepts
        (threshOPRFBlind H a x ρ,
          Shamir.Feldman.evalCommit (Shamir.Feldman.commit params g r sk) (params.point i.val),
          partials i) t c₂ z₂) :
    threshOPRFClientEval params S H a x ρ partials = threshOPRFEval H a sk x := by
  classical
  let total : Party → G := fun i => if hi : i ∈ S then partials ⟨i, hi⟩ else 0
  have hcomb : threshOPRFCombine params S partials = sk • threshOPRFBlind H a x ρ := by
    refine combine_eq_eval_of_verified_forks ι params r sk hg (threshOPRFBlind H a x ρ) hS
      total fun i hi => ?_
    obtain ⟨t, c₁, c₂, z₁, z₂, hc, h1, h2⟩ := hforks ⟨i, hi⟩
    rw [Shamir.Feldman.evalCommit_commit] at h1 h2
    exact ⟨t, c₁, c₂, z₁, z₂, hc, by simpa [total, hi] using h1, by simpa [total, hi] using h2⟩
  rw [threshOPRFClientEval, hcomb, threshOPRFUnblind, threshOPRFBlind,
    smul_comm (ρ : ZMod q)⁻¹ sk, ← mul_smul (ρ : ZMod q)⁻¹ (ρ : ZMod q),
    inv_mul_cancel₀ ρ.ne_zero, one_smul]
  rfl

/-- Chaum-Pedersen special honest-verifier zero knowledge for honest partial evaluations. -/
public theorem chaumPedersen_partialEval_hvzk (ι : C ↪ ZMod q)
    (params : Shamir.Params (ZMod q) Party) (g : G) (r : Shamir.Randomness params)
    (sk : ZMod q) (i : Party) (M : G) (c : C) :
    (SigmaProtocol.chaumPedersen ι g).transcript (Shamir.share params r sk i)
        (M, Shamir.Feldman.evalCommit (Shamir.Feldman.commit params g r sk) (params.point i),
          threshOPRFPartialEval (Shamir.share params r sk i) M) c =
      SigmaProtocol.linearSimulate
        (fun s : G × G × G => (LinearMap.toSpanSingleton (ZMod q) G g).prod
          (LinearMap.toSpanSingleton (ZMod q) G s.1)) Prod.snd ι
        (M, Shamir.Feldman.evalCommit (Shamir.Feldman.commit params g r sk) (params.point i),
          threshOPRFPartialEval (Shamir.share params r sk i) M) c :=
  ((SigmaProtocol.chaumPedersen_specialHVZK (ι := ι) (g := g)).transcript_eq
    (Shamir.share params r sk i)
    (M, Shamir.Feldman.evalCommit (Shamir.Feldman.commit params g r sk) (params.point i),
      threshOPRFPartialEval (Shamir.share params r sk i) M)
    ⟨Shamir.Feldman.verifyShare_commit params g r sk i, rfl⟩ c).symm

end ChaumPedersen

end Cslib.Crypto.AIROM.SaltedThresholdOPRF
