/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Game.ROBitString
public import CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.Protocol
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# WPA3 SAE Passive Key Indistinguishability, Offline Dictionary Resistance, and Confirm Forgery

Concrete single-session classical lazy-ROM security reductions for WPA3 SAE / Dragonfly
(`CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.{Dragonfly, Protocol}`) built directly over the
canonical `Cslib.Crypto.ddhRealExperiment` / `ddhRandomExperiment` / `ddhAdvantage` games
(`CslibFrontier/Crypto/Computational/DiffieHellman/Finite.lean`) and `Cslib.Crypto.ROBitString`
(`CslibFrontier/Crypto/Game/ROBitString.lean`).

## Security model and scope

* **Exact DDH embedding (`saeDdhDistinguisher`, `sae_passive_keyInd_le_ddh`):** Given a DDH
  challenge `(U, V, Z) = (a • pwe, b • pwe, Z)` in a prime-order group `G` (`Fact q.Prime`,
  `Fintype.card G = q`, `pwe ≠ 0`), sampling fresh scalars `scaA, scaB ← U(ZMod q)` and setting
  `eleA = U - scaA • pwe`, `eleB = V - scaB • pwe` reproduces the exact unconstrained Dragonfly
  commit distribution (`commitFullLaw`) with shared secret `Z`, giving exact `PMF` equality in the
  real DDH world and yielding `Adv ≤ ddhAdvantage + qMax / q` in the lazy ROM (with fixed-parameter
  strict-PPT certificates `isPPTOn_saeDdhDistinguisher` and
  `isPPTOn_saeTranscriptDdhDistinguisher`). Unit-sampled commits (`(ZMod q)ˣ`) lie
  within statistical distance `4 / q` of `passiveCommitFullLaw` by
  `closeTo_passiveCommitUnitLaw_passiveCommitFullLaw`.
* **Passive offline dictionary-attack resistance (`sae_passive_transcript_adv_le`,
  `sae_passive_offline_dict_pwInd_le`, `sae_passive_offline_dict_recovery_le`):** Over any finite
  password dictionary `Dict` with nonzero derived PWEs, a `qMax`-query offline ROM adversary
  observing a full passive SAE transcript `(msgA, msgB, confirmA, confirmB)` distinguishes any two
  passwords with advantage `≤ ddhAdv₁ + ddhAdv₂ + 2 * qMax / q + 2 * qMax / 2 ^ bKck` and recovers
  a uniform password with probability `≤ 1 / |Dict| + B_ddh + qMax / q + qMax / 2 ^ bKck` — the
  `1 / |Dict|` term never multiplies by `qMax` (RFC 7664 §1.2.2).
* **Active confirm-tag forgery and single-guess online dictionary bound
  (`sae_active_confirm_forge_le`, `sae_online_single_guess_dict_le`):** Under an uncompromised
  uniform `KCK` and distinct peer confirm input (`inPeer ≠ inOwn`, guaranteed unconditionally in
  `.saev2`/`.saev3` and whenever `msgPeer ≠ msgOwn` in `.sae`), forging a valid peer confirm tag in
  `qMax` RO queries succeeds with probability `≤ qMax / 2 ^ bKck + 1 / 2 ^ bConfirm`. In a single
  online interaction against a uniform dictionary `Dict`, guessing a password and passing confirm
  verification succeeds with probability `≤ 1 / |Dict| + qMax / 2 ^ bKck + 1 / 2 ^ bConfirm`
  (RFC 7664 §4).
* **Scope:** Covers single-session passive key indistinguishability, passive offline dictionary
  resistance, and active single-session confirm forgery over the domain-separated lazy ROM. SAE-PK
  evil-twin unforgeability, the SAE-PK offline dictionary vulnerability and `SAE-PK+` fix, and
  cross-network client privacy / unlinkability are formalized in Layer B (Slice 2).

## Main definitions

* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.SAEKdfQuery`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.SAEConfirmQuery`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.SAEPassiveView`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.SAEPassiveTranscriptView`: domain-separated lazy-ROM query
  and passive-view records with framed `enc_structure` encodings.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saeDdhDistinguisher`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saePassiveKeyRealGame`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saePassiveKeyIdealGame`: passive session-key
  indistinguishability games and explicit DDH reduction.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saeTranscriptDdhDistinguisher`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saePassiveTranscriptRealGame`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saePassiveTranscriptIdealGame`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saeOfflineDictRecoveryGame`: passive transcript simulation
  and offline dictionary recovery games.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saeConfirmForgeGame`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saeOnlineSingleGuessGame`: active confirm-tag forgery and
  single-guess online dictionary experiments.

## Main results

* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.isPPTOn_saeDdhDistinguisher`: fixed-parameter strict-PPT
  certificate for `saeDdhDistinguisher`.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.sae_passive_keyInd_le_ddh`: passive session-key
  indistinguishability bound `≤ ddhAdvantage + qMax / q`.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.sae_passive_transcript_adv_le`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.sae_passive_offline_dict_pwInd_le`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.sae_passive_offline_dict_recovery_le`: passive transcript
  password hiding and offline dictionary-attack resistance.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.sae_active_confirm_forge_le`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.sae_online_single_guess_dict_le`: active confirm forgery
  and single-guess online dictionary bounds.

## References

* `[Harkins2015]` D. Harkins, *Dragonfly Key Exchange*, IRTF RFC 7664 (November 2015), Sections
  1.2.2, 3.3–3.4, and 4.
* `[ChenPanSanina2026]` S. Chen, K. Pan, and O. Sanina, *Provable Security and Privacy Analysis of
  WPA3's SAE and SAE-PK Protocols*, EUROCRYPT 2026 / IACR ePrint 2026/348 (abstract verified;
  internal PDF locators not verified).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.PAKE.WPA3SAE

open Cslib Cslib.Crypto Cslib.Crypto.ROBitString Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: Domain-separated lazy-ROM query and passive-view framing -/

/-- Domain-separation tag for SAE KDF queries `H_kdf(K, kdfCtx)` (`"SAE KCK and PMK"`). -/
def tagSaeKdf : List Bool := [false]

/-- Domain-separation tag for SAE Confirm MAC queries `H_cn(KCK, confirmInput)`. -/
def tagSaeConfirm : List Bool := [true]

/-- Input tuple `(shared, kdfCtx)` for a lazy-ROM SAE KDF query. -/
structure SAEKdfQuery (G : Type) where
  /-- Derived Dragonfly shared group element `K`. -/
  shared : G
  /-- Bit-encoded KDF context bytes (`saeKdfContext`). -/
  kdfCtx : List Bool
  deriving DecidableEq

/-- Input tuple `(kck, confirmInput)` for a lazy-ROM SAE Confirm query. -/
structure SAEConfirmQuery (bKck : ℕ) where
  /-- Key Confirmation Key `KCK`. -/
  kck : BitString bKck
  /-- Bit-encoded Confirm input bytes (`saeConfirmInput`). -/
  confirmInput : List Bool
  deriving DecidableEq

/-- Passive eavesdropper view plus candidate `PMK`: `(staCommit, apCommit, staConfirm, apConfirm,
pmk)`. -/
structure SAEPassiveView (q bConfirm bPmk : ℕ) (G : Type) where
  /-- STA commit message. -/
  staCommit : CommitMsg q G
  /-- AP commit message. -/
  apCommit : CommitMsg q G
  /-- STA confirm tag. -/
  staConfirm : BitString bConfirm
  /-- AP confirm tag. -/
  apConfirm : BitString bConfirm
  /-- Candidate session key `PMK` (real or uniform). -/
  pmk : BitString bPmk
  deriving DecidableEq

/-- Passive eavesdropper transcript view without `PMK`: `(staCommit, apCommit, staConfirm,
apConfirm)`. -/
structure SAEPassiveTranscriptView (q bConfirm : ℕ) (G : Type) where
  /-- STA commit message. -/
  staCommit : CommitMsg q G
  /-- AP commit message. -/
  apCommit : CommitMsg q G
  /-- STA confirm tag. -/
  staConfirm : BitString bConfirm
  /-- AP confirm tag. -/
  apConfirm : BitString bConfirm
  deriving DecidableEq

section Encodings

variable {q bKck bConfirm bPmk : ℕ} {G : Type}

/-- Framed tuple encoding of `CommitMsg q G`. -/
enc_structure encCommitMsg (encZ : ZMod q ↪ List Bool) (encG : G ↪ List Bool) :
    CommitMsg q G where
  scalar : encZ, element : encG

/-- Framed tuple encoding of `SAEKdfQuery G`. -/
enc_structure encSAEKdfQuery (encG : G ↪ List Bool) : SAEKdfQuery G where
  shared : encG, kdfCtx : encBits

/-- Framed tuple encoding of `SAEConfirmQuery bKck`. -/
enc_structure encSAEConfirmQuery : SAEConfirmQuery bKck where
  kck : (encBitString bKck), confirmInput : encBits

/-- Framed tuple encoding of `SAEPassiveView q bConfirm bPmk G`. -/
enc_structure encSAEPassiveView (encZ : ZMod q ↪ List Bool) (encG : G ↪ List Bool) :
    SAEPassiveView q bConfirm bPmk G where
  staCommit : (encCommitMsg encZ encG), apCommit : (encCommitMsg encZ encG),
  staConfirm : (encBitString bConfirm), apConfirm : (encBitString bConfirm),
  pmk : (encBitString bPmk)

/-- Framed tuple encoding of `SAEPassiveTranscriptView q bConfirm G`. -/
enc_structure encSAEPassiveTranscriptView (encZ : ZMod q ↪ List Bool) (encG : G ↪ List Bool) :
    SAEPassiveTranscriptView q bConfirm G where
  staCommit : (encCommitMsg encZ encG), apCommit : (encCommitMsg encZ encG),
  staConfirm : (encBitString bConfirm), apConfirm : (encBitString bConfirm)

/-- Domain-tagged lazy-ROM key for `H_kdf(K, kdfCtx)`. -/
def saeKdfQueryKey (encG : G ↪ List Bool) (kElem : G) (kdfCtx : List Bool) : List Bool :=
  tagSaeKdf ++ encSAEKdfQuery encG ⟨kElem, kdfCtx⟩

/-- Domain-tagged lazy-ROM key for `H_cn(KCK, confirmInput)`. -/
def saeConfirmQueryKey (kck : BitString bKck) (confirmInput : List Bool) : List Bool :=
  tagSaeConfirm ++ encSAEConfirmQuery ⟨kck, confirmInput⟩

/-- `saeKdfQueryKey` is injective in the shared group element `kElem`. -/
theorem saeKdfQueryKey_inj_shared (encG : G ↪ List Bool) {k₁ k₂ : G} {c₁ c₂ : List Bool}
    (h : saeKdfQueryKey encG k₁ c₁ = saeKdfQueryKey encG k₂ c₂) : k₁ = k₂ :=
  congrArg SAEKdfQuery.shared ((encSAEKdfQuery encG).injective (List.append_cancel_left h))

/-- `saeConfirmQueryKey` is injective in `kck` and `confirmInput`. -/
theorem saeConfirmQueryKey_inj {k₁ k₂ : BitString bKck} {i₁ i₂ : List Bool}
    (h : saeConfirmQueryKey k₁ i₁ = saeConfirmQueryKey k₂ i₂) : k₁ = k₂ ∧ i₁ = i₂ := by
  have heq := encSAEConfirmQuery.injective (List.append_cancel_left h)
  exact ⟨congrArg SAEConfirmQuery.kck heq, congrArg SAEConfirmQuery.confirmInput heq⟩

/-- `H_kdf` keys and `H_cn` keys are unconditionally disjoint by their 1-bit domain tag. -/
theorem saeKdf_ne_saeConfirm (encG : G ↪ List Bool) (kElem : G) (kdfCtx : List Bool)
    (kck : BitString bKck) (confirmInput : List Bool) :
    saeKdfQueryKey encG kElem kdfCtx ≠ saeConfirmQueryKey kck confirmInput := fun h => by
  have ht := congrArg (List.take 1) h
  simp [saeKdfQueryKey, saeConfirmQueryKey, tagSaeKdf, tagSaeConfirm] at ht

end Encodings

/-! ### Helper: consistent confirm-tag cache construction -/

/-- Build the consistent 1- or 2-entry `H_cn` lazy-RO cache for the two passive confirm inputs
`(inA, inB)` and raw digests `(rawCA, rawCB)`: if `inB = inA`, both parties share `rawCA` and only
one entry is inserted; otherwise both `(inB, rawCB)` and `(inA, rawCA)` are inserted. -/
def saeConfirmCache {bKck : ℕ} (kck : BitString bKck) (inA inB : List Bool)
    (rawCA rawCB : List Bool) : List (List Bool × List Bool) :=
  if inB = inA then
    [(saeConfirmQueryKey kck inA, rawCA)]
  else
    [(saeConfirmQueryKey kck inB, rawCB), (saeConfirmQueryKey kck inA, rawCA)]

/-- Extract the pair of passive confirm tags `(cA, cB)` consistent with `saeConfirmCache`. -/
def saeConfirmTags (bConfirm : ℕ) (inA inB : List Bool) (rawCA rawCB : List Bool) :
    BitString bConfirm × BitString bConfirm :=
  (BitString.ofList bConfirm rawCA,
    BitString.ofList bConfirm (if inB = inA then rawCA else rawCB))

/-- Each RO query key belongs to at most one `kck : BitString bKck` in `saeConfirmCache`. -/
theorem saeConfirmCache_subsingleton {bKck : ℕ} (inA inB rawCA rawCB : List Bool)
    (key : List Bool) :
    {kck : BitString bKck | ∃ e ∈ saeConfirmCache kck inA inB rawCA rawCB, e.1 = key}.Subsingleton
    := by
  intro k₁ ⟨e₁, hm₁, he₁⟩ k₂ ⟨e₂, hm₂, he₂⟩
  have h12 := he₁.trans he₂.symm
  dsimp only [saeConfirmCache] at hm₁ hm₂
  split_ifs at hm₁ hm₂
  · simp only [List.mem_singleton] at hm₁ hm₂
    subst hm₁; subst hm₂
    exact (saeConfirmQueryKey_inj h12).1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₁ hm₂
    rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl <;>
      exact (saeConfirmQueryKey_inj h12).1

/-! ### Section 2: Passive Session-Key Indistinguishability from DDH in the Lazy ROM -/

section PassiveKeyInd

variable {q bKck bPmk bConfirm w : ℕ} [NeZero q]
variable {G : Type} [AddCommGroup G] [Module (ZMod q) G]
variable (p : DragonflyParams q G) (encG : G ↪ List Bool)
variable (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ)

/-- Explicit DDH distinguisher for passive WPA3 SAE session-key indistinguishability: given a DDH
triple `(u, v, z)` over base `pwe`, draws fresh `scaA, scaB ← U(ZMod q)`, embeds
`msgA = ⟨scaA, u - scaA • pwe⟩`, `msgB = ⟨scaB, v - scaB • pwe⟩`, programs `H_kdf(z, kdfCtx)` and
`H_cn`, and runs the ROM adversary `A`. -/
noncomputable def saeDdhDistinguisher (pwe : G)
    (A : SAEPassiveView q bConfirm bPmk G → FunctionOracleComp Unit Bool)
    (u v z : G) : Experiment := do
  let scaA ← ProbComp.uniform (ZMod q)
  let scaB ← ProbComp.uniform (ZMod q)
  let rawKdf ← BitString.sampleList w
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let msgA : CommitMsg q G := ⟨scaA, u - scaA • pwe⟩
  let msgB : CommitMsg q G := ⟨scaB, v - scaB • pwe⟩
  let kck := BitString.ofList bKck rawKdf
  let pmk := BitString.ofList bPmk (rawKdf.drop bKck)
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let initCache := (saeKdfQueryKey encG z kdfCtx, rawKdf) ::
    saeConfirmCache kck inA inB rawCA rawCB
  let out ← ((A ⟨msgA, msgB, tags.1, tags.2, pmk⟩).runState (roHandler w)).run initCache
  return out.1

/-- Real passive WPA3 SAE key-indistinguishability experiment in the lazy ROM: runs honest
unconstrained Dragonfly commits (`commitFull`), derives `K = deriveSharedGroup pwe rA msgB`,
programs `H_kdf(K, kdfCtx)` and `H_cn(KCK, ...)`, and gives `(msgA, msgB, cA, cB, pmk)` to `A`. -/
noncomputable def saePassiveKeyRealGame (pwe : G)
    (A : SAEPassiveView q bConfirm bPmk G → FunctionOracleComp Unit Bool) : Experiment := do
  let rA ← ProbComp.uniform (ZMod q)
  let mA ← ProbComp.uniform (ZMod q)
  let rB ← ProbComp.uniform (ZMod q)
  let mB ← ProbComp.uniform (ZMod q)
  let rawKdf ← BitString.sampleList w
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let msgA := commitFull pwe rA mA
  let msgB := commitFull pwe rB mB
  let kElem := deriveSharedGroup pwe rA msgB
  let kck := BitString.ofList bKck rawKdf
  let pmk := BitString.ofList bPmk (rawKdf.drop bKck)
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let initCache := (saeKdfQueryKey encG kElem kdfCtx, rawKdf) ::
    saeConfirmCache kck inA inB rawCA rawCB
  let out ← ((A ⟨msgA, msgB, tags.1, tags.2, pmk⟩).runState (roHandler w)).run initCache
  return out.1

/-- Ideal passive WPA3 SAE key-indistinguishability experiment: keeps the real commit transcript
and `H_cn`-consistent confirm tags under an independent uniform `kck`, omits `H_kdf` from the
initial RO cache, and hands `A` an independent uniform session key `pmk ← sampleBits bPmk`. -/
noncomputable def saePassiveKeyIdealGame (pwe : G)
    (A : SAEPassiveView q bConfirm bPmk G → FunctionOracleComp Unit Bool) : Experiment := do
  let rA ← ProbComp.uniform (ZMod q)
  let mA ← ProbComp.uniform (ZMod q)
  let rB ← ProbComp.uniform (ZMod q)
  let mB ← ProbComp.uniform (ZMod q)
  let kck ← sampleBits bKck
  let pmk ← sampleBits bPmk
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let msgA := commitFull pwe rA mA
  let msgB := commitFull pwe rB mB
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let initCache := saeConfirmCache kck inA inB rawCA rawCB
  let out ← ((A ⟨msgA, msgB, tags.1, tags.2, pmk⟩).runState (roHandler w)).run initCache
  return out.1

/-- Reparameterize `(rA, mA, rB, mB) ← U(ZMod q)^4` with `commitFull pwe rA mA` into public
scalars `(rA, rB, scaA, scaB) ← U(ZMod q)^4` with `⟨scaA, rA • pwe - scaA • pwe⟩`. -/
theorem bind_commitFull_eq_bind_publicShare {q : ℕ} [NeZero q] {G α : Type}
    [AddCommGroup G] [Module (ZMod q) G] (pwe : G)
    (f : ZMod q → CommitMsg q G → ZMod q → CommitMsg q G → PMF α) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun rA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun mA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
      (PMF.uniformOfFintype (ZMod q)).bind fun mB =>
        f rA (commitFull pwe rA mA) rB (commitFull pwe rB mB)) =
      (PMF.uniformOfFintype (ZMod q)).bind fun rA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
      (PMF.uniformOfFintype (ZMod q)).bind fun scaA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun scaB =>
        f rA ⟨scaA, rA • pwe - scaA • pwe⟩ rB ⟨scaB, rB • pwe - scaB • pwe⟩ := by
  simp only [commitFull_eq_of_publicShare]
  trans ((PMF.uniformOfFintype (ZMod q)).bind fun rA =>
    (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
    (PMF.uniformOfFintype (ZMod q)).bind fun mA =>
    (PMF.uniformOfFintype (ZMod q)).bind fun mB =>
      f rA ⟨rA + mA, rA • pwe - (rA + mA) • pwe⟩ rB ⟨rB + mB, rB • pwe - (rB + mB) • pwe⟩)
  · pmf_swap
  refine congrArg _ (funext fun rA => congrArg _ (funext fun rB => ?_))
  relabel_uniform (Equiv.addLeft rA) with scaA
  relabel_uniform (Equiv.addLeft rB) with scaB

/-- Exact `PMF` equality: in the real DDH world, `saeDdhDistinguisher` simulates
`saePassiveKeyRealGame` with zero statistical error. -/
theorem eval_ddhReal_saeDdhDistinguisher (pwe : G)
    (A : SAEPassiveView q bConfirm bPmk G → FunctionOracleComp Unit Bool) :
    ProbComp.eval (ddhRealExperiment q pwe
        (saeDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe A)) =
      ProbComp.eval (saePassiveKeyRealGame (bKck := bKck) (w := w) p encG variant ctxSTA
        scA scB pwe A) := by
  simp only [ddhRealExperiment, saeDdhDistinguisher, saePassiveKeyRealGame,
    deriveSharedGroup_commitFull, ProbComp.eval_uniform, pmf_norm]
  exact (bind_commitFull_eq_bind_publicShare pwe fun rA msgA rB msgB =>
    (BitString.sampleList w).eval.bind fun rawKdf =>
    (BitString.sampleList w).eval.bind fun rawCA =>
    (BitString.sampleList w).eval.bind fun rawCB =>
    let kck := BitString.ofList bKck rawKdf
    let pmk := BitString.ofList bPmk (rawKdf.drop bKck)
    let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
    let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
    let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
    let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
    (((A ⟨msgA, msgB, tags.1, tags.2, pmk⟩).runState (roHandler w)).run
      ((saeKdfQueryKey encG ((rA * rB) • pwe) kdfCtx, rawKdf) ::
        saeConfirmCache kck inA inB rawCA rawCB)).eval.bind fun out => PMF.pure out.1).symm

private theorem eval_saePassiveKeyIdealGame_raw (pwe : G) (hbKdf : bKck + bPmk ≤ w)
    (A : SAEPassiveView q bConfirm bPmk G → FunctionOracleComp Unit Bool) :
    ProbComp.eval (saePassiveKeyIdealGame (bKck := bKck) (w := w) p variant ctxSTA
        scA scB pwe A) =
      (PMF.uniformOfFintype (ZMod q)).bind fun rA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
      (PMF.uniformOfFintype (ZMod q)).bind fun scaA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun scaB =>
      (BitString.uniformList w).bind fun rawKdf =>
      (BitString.uniformList w).bind fun rawCA =>
      (BitString.uniformList w).bind fun rawCB =>
      let msgA : CommitMsg q G := ⟨scaA, rA • pwe - scaA • pwe⟩
      let msgB : CommitMsg q G := ⟨scaB, rB • pwe - scaB • pwe⟩
      let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
      let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
      let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
      (ProbOracleComp.runWith (roDistHandler w)
        (A ⟨msgA, msgB, tags.1, tags.2, BitString.ofList bPmk (rawKdf.drop bKck)⟩)
        (saeConfirmCache (BitString.ofList bKck rawKdf) inA inB rawCA rawCB)).map Prod.fst := by
  simp only [saePassiveKeyIdealGame, ProbOracleComp.eval_runState, eval_roHandler, eval_sampleBits,
    BitString.eval_sampleList, ProbComp.eval_uniform, pmf_norm]
  refine (bind_commitFull_eq_bind_publicShare pwe fun _ msgA _ msgB =>
    (PMF.uniformOfFintype (BitString bKck)).bind fun kck =>
    (PMF.uniformOfFintype (BitString bPmk)).bind fun pmk =>
    (BitString.uniformList w).bind fun rawCA =>
    (BitString.uniformList w).bind fun rawCB =>
    let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
    let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
    let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
    (ProbOracleComp.runWith (roDistHandler w) (A ⟨msgA, msgB, tags.1, tags.2, pmk⟩)
      (saeConfirmCache kck inA inB rawCA rawCB)).bind fun x => PMF.pure x.1).trans ?_
  refine congrArg _ (funext fun rA => congrArg _ (funext fun rB =>
    congrArg _ (funext fun scaA => congrArg _ (funext fun scaB => ?_))))
  let msgA : CommitMsg q G := ⟨scaA, rA • pwe - scaA • pwe⟩
  let msgB : CommitMsg q G := ⟨scaB, rB • pwe - scaB • pwe⟩
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  have hsp := congrArg (fun μ => μ.bind fun kp : BitString bKck × BitString bPmk =>
    (BitString.uniformList w).bind fun rawCA => (BitString.uniformList w).bind fun rawCB =>
      (ProbOracleComp.runWith (roDistHandler w)
        (A ⟨msgA, msgB, (saeConfirmTags bConfirm inA inB rawCA rawCB).1,
          (saeConfirmTags bConfirm inA inB rawCA rawCB).2, kp.2⟩)
        (saeConfirmCache kp.1 inA inB rawCA rawCB)).map Prod.fst)
    (map_splitBits_uniformList hbKdf)
  simpa only [pmf_norm, PMF.map, Function.comp_def] using hsp.symm

private theorem saeDdhRandom_drop_kdf [Fact q.Prime] [Fintype G]
    (encG : G ↪ List Bool) (hcard : Fintype.card G = q) {pwe : G} (hpwe : pwe ≠ 0)
    (mkComp : CommitMsg q G → CommitMsg q G → BitString bConfirm × BitString bConfirm →
      List Bool → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ mA mB tags rawKdf, (mkComp mA mB tags rawKdf).IsQueryBounded qMax) :
    Game.advantage
      (ProbComp.eval (ddhRandomExperiment q pwe fun u v z => do
        let scaA ← ProbComp.uniform (ZMod q)
        let scaB ← ProbComp.uniform (ZMod q)
        let msgA : CommitMsg q G := ⟨scaA, u - scaA • pwe⟩
        let msgB : CommitMsg q G := ⟨scaB, v - scaB • pwe⟩
        let rawKdf ← BitString.sampleList w
        let rawCA ← BitString.sampleList w
        let rawCB ← BitString.sampleList w
        let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
        let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
        let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
        let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
        let kck : BitString bKck := BitString.ofList bKck rawKdf
        let initCache : List (List Bool × List Bool) :=
          (saeKdfQueryKey encG z kdfCtx, rawKdf) :: saeConfirmCache kck inA inB rawCA rawCB
        let out ← ((mkComp msgA msgB tags rawKdf).runState (roHandler w)).run initCache
        return out.1))
      ((PMF.uniformOfFintype (ZMod q)).bind fun rA =>
       (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
       (PMF.uniformOfFintype (ZMod q)).bind fun scaA =>
       (PMF.uniformOfFintype (ZMod q)).bind fun scaB =>
       (BitString.uniformList w).bind fun rawKdf =>
       (BitString.uniformList w).bind fun rawCA =>
       (BitString.uniformList w).bind fun rawCB =>
       let msgA : CommitMsg q G := ⟨scaA, rA • pwe - scaA • pwe⟩
       let msgB : CommitMsg q G := ⟨scaB, rB • pwe - scaB • pwe⟩
       let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
       let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
       let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
       (ProbOracleComp.runWith (roDistHandler w) (mkComp msgA msgB tags rawKdf)
         (saeConfirmCache (BitString.ofList bKck rawKdf) inA inB rawCA rawCB)).map Prod.fst) ≤
      (qMax : ℝ≥0) / (q : ℝ≥0) := by
  have hlhs :
      ProbComp.eval (ddhRandomExperiment q pwe fun u v z => do
        let scaA ← ProbComp.uniform (ZMod q)
        let scaB ← ProbComp.uniform (ZMod q)
        let msgA : CommitMsg q G := ⟨scaA, u - scaA • pwe⟩
        let msgB : CommitMsg q G := ⟨scaB, v - scaB • pwe⟩
        let rawKdf ← BitString.sampleList w
        let rawCA ← BitString.sampleList w
        let rawCB ← BitString.sampleList w
        let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
        let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
        let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
        let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
        let kck : BitString bKck := BitString.ofList bKck rawKdf
        let initCache : List (List Bool × List Bool) :=
          (saeKdfQueryKey encG z kdfCtx, rawKdf) :: saeConfirmCache kck inA inB rawCA rawCB
        let out ← ((mkComp msgA msgB tags rawKdf).runState (roHandler w)).run initCache
        return out.1) =
      (PMF.uniformOfFintype (ZMod q)).bind fun rA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
      (PMF.uniformOfFintype (ZMod q)).bind fun scaA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun scaB =>
      (BitString.uniformList w).bind fun rawKdf =>
      (BitString.uniformList w).bind fun rawCA =>
      (BitString.uniformList w).bind fun rawCB =>
      (PMF.uniformOfFintype (ZMod q)).bind fun c =>
      let msgA : CommitMsg q G := ⟨scaA, rA • pwe - scaA • pwe⟩
      let msgB : CommitMsg q G := ⟨scaB, rB • pwe - scaB • pwe⟩
      let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
      let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
      let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
      let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
      (ProbOracleComp.runWith (roDistHandler w) (mkComp msgA msgB tags rawKdf)
        ((saeKdfQueryKey encG (c • pwe) kdfCtx, rawKdf) ::
          saeConfirmCache (BitString.ofList bKck rawKdf) inA inB rawCA rawCB)).map Prod.fst := by
    simp only [ddhRandomExperiment, ProbOracleComp.eval_runState, eval_roHandler,
      BitString.eval_sampleList, ProbComp.eval_uniform, pmf_norm, PMF.map, Function.comp_def]
    refine congrArg _ (funext fun rA => congrArg _ (funext fun rB => ?_))
    pmf_swap
  rw [hlhs, ← Game.closeTo_iff_advantage_le, coe_nat_div_eq_mul_inv (NeZero.ne q)]
  peel_binds rA rB scaA scaB rawKdf rawCA rawCB
  have hinj : Function.Injective (fun c : ZMod q =>
      saeKdfQueryKey encG (c • pwe)
        (bytesToBitsBE (saeKdfContext p variant ctxSTA
          ⟨scaA, rA • pwe - scaA • pwe⟩ ⟨scaB, rB • pwe - scaB • pwe⟩))) := fun _ _ h =>
    (ZMod.smul_left_bijective_of_card_eq hcard hpwe).injective (saeKdfQueryKey_inj_shared encG h)
  simpa only [ZMod.card] using closeTo_drop_cache_entry w _ hinj rawKdf _ _ (hQ _ _ _ _)

/-- **Passive Session-Key Indistinguishability of WPA3 SAE from DDH in the Lazy ROM:**
in a prime-order group `G` (`Fact q.Prime`, `Fintype.card G = q`, `pwe ≠ 0`), any `qMax`-query
passive ROM distinguisher `A` separates real `PMK` from uniform `PMK` with advantage at most
`ddhAdvantage q pwe (saeDdhDistinguisher ...) + qMax / q`. -/
theorem sae_passive_keyInd_le_ddh [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) {pwe : G} (hpwe : pwe ≠ 0) (hbKdf : bKck + bPmk ≤ w)
    (A : SAEPassiveView q bConfirm bPmk G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (saePassiveKeyRealGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe A)
        (saePassiveKeyIdealGame (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe A) ≤
      ddhAdvantage q pwe
        (saeDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe A) +
        (qMax : ℝ≥0) / (q : ℝ≥0) := by
  let D := saeDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe A
  have hhop : Game.advantage (ProbComp.eval (ddhRandomExperiment q pwe D))
      (ProbComp.eval (saePassiveKeyIdealGame (bKck := bKck) (w := w) p variant ctxSTA scA scB
        pwe A)) ≤ (qMax : ℝ≥0) / (q : ℝ≥0) := by
    rw [eval_saePassiveKeyIdealGame_raw p variant ctxSTA scA scB pwe hbKdf A]
    exact saeDdhRandom_drop_kdf (bKck := bKck) (bConfirm := bConfirm) (w := w) p variant ctxSTA
      scA scB encG hcard hpwe
      (fun msgA msgB tags rawKdf =>
        A ⟨msgA, msgB, tags.1, tags.2, BitString.ofList bPmk (rawKdf.drop bKck)⟩)
      (fun _ _ _ _ => hQ _)
  simp only [Experiment.advantage, ddhAdvantage,
    ← eval_ddhReal_saeDdhDistinguisher p encG variant ctxSTA scA scB pwe A]
  game_trans [ProbComp.eval (ddhRandomExperiment q pwe D)] using [le_rfl, hhop]

/-- Fixed-parameter strict-PPT (`IsPPTOn`) certificate for `saeDdhDistinguisher` on encoded DDH
triples `(u, v, z) : G × G × G` (assuming PPT scalar sampling, group operations, and framing). -/
theorem isPPTOn_saeDdhDistinguisher (encZ : ZMod q ↪ List Bool) (pwe : G)
    (hsampleZ : IsPPTOn (encProd encG (encProd encG encG)) encZ
      (fun _ => ProbComp.uniform (ZMod q)))
    (hsubSmul : ComputableInPolyTime (fun x : G × ZMod q => x.1 - x.2 • pwe)
      (encProd encG encZ) encG)
    (hkdfCtx : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeKdfContext p variant ctxSTA m.1 m.2))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    (hinA : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeConfirmInput p variant ctxSTA scA m.1 m.2))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    (hinB : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB m.2 m.1))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    {A : SAEPassiveView q bConfirm bPmk G → FunctionOracleComp Unit Bool}
    (hA : IsOraclePPTOn (encSAEPassiveView encZ encG) encBool A) :
    IsPPTOn (encProd encG (encProd encG encG)) encBool
      (fun t => saeDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe A
        t.1 t.2.1 t.2.2) := by
  let encT := encProd encG (encProd encG encG)
  let encTZ := encProd encT encZ
  let encTZZ := encProd encTZ encZ
  let encRand := encProd encTZZ (encProd encBits (encProd encBits encBits))
  have hrun : IsPPTOn
      (encProd (encSAEPassiveView encZ encG) (encMemoCache encBits encBits)) encBool
      (fun x => Prod.fst <$> ((A x.1).runState (roHandler w)).run x.2) :=
    (isPPTOn_runState_roHandler w hA (by fun_prop) (by fun_prop)).map (by fun_prop)
  have hsample : IsPPTOn encT encRand (fun t => do
      let scaA ← ProbComp.uniform (ZMod q)
      let scaB ← ProbComp.uniform (ZMod q)
      let rawKdf ← BitString.sampleList w
      let rawCA ← BitString.sampleList w
      let rawCB ← BitString.sampleList w
      return (((t, scaA), scaB), (rawKdf, rawCA, rawCB))) := by
    have h1 := hsampleZ.keep_input
    have h2 := (hsampleZ.preprocess (ComputableInPolyTime.fst encT encZ)).keep_input
    have h3 : IsPPTOn encTZZ encRand (fun y => do
        let rawKdf ← BitString.sampleList w
        let rawCA ← BitString.sampleList w
        let rawCB ← BitString.sampleList w
        return (y, (rawKdf, rawCA, rawCB))) := by realize_ppt
    exact ((h1.bind h2).bind h3).congr fun t => by simp only [pmf_norm, PMF.map, Function.comp_def]
  let α := (((G × G × G) × ZMod q) × ZMod q) × List Bool × List Bool × List Bool
  let fA : α → CommitMsg q G := fun x => ⟨x.1.1.2, x.1.1.1.1 - x.1.1.2 • pwe⟩
  let fB : α → CommitMsg q G := fun x => ⟨x.1.2, x.1.1.1.2.1 - x.1.2 • pwe⟩
  let fInA : α → List Bool := fun x =>
    bytesToBitsBE (saeConfirmInput p variant ctxSTA scA (fA x) (fB x))
  let fInB : α → List Bool := fun x =>
    bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB (fB x) (fA x))
  let mkState : α → SAEPassiveView q bConfirm bPmk G × List (List Bool × List Bool) := fun x =>
    let kck := BitString.ofList bKck x.2.1
    let tags := saeConfirmTags bConfirm (fInA x) (fInB x) x.2.2.1 x.2.2.2
    (⟨fA x, fB x, tags.1, tags.2, BitString.ofList bPmk (x.2.1.drop bKck)⟩,
      (saeKdfQueryKey encG x.1.1.1.2.2
        (bytesToBitsBE (saeKdfContext p variant ctxSTA (fA x) (fB x))), x.2.1) ::
        saeConfirmCache kck (fInA x) (fInB x) x.2.2.1 x.2.2.2)
  have hmk : ComputableInPolyTime mkState encRand
      (encProd (encSAEPassiveView encZ encG) (encMemoCache encBits encBits)) := by
    have hsubA := hsubSmul.comp (by fun_prop :
      ComputableInPolyTime (fun x : α => (x.1.1.1.1, x.1.1.2)) encRand (encProd encG encZ))
    have hsubB := hsubSmul.comp (by fun_prop :
      ComputableInPolyTime (fun x : α => (x.1.1.1.2.1, x.1.2)) encRand (encProd encG encZ))
    have hmsgA : ComputableInPolyTime fA encRand (encCommitMsg encZ encG) := by
      dsimp only [fA]; fun_prop
    have hmsgB : ComputableInPolyTime fB encRand (encCommitMsg encZ encG) := by
      dsimp only [fB]; fun_prop
    have hkdf := hkdfCtx.comp (hmsgA.prod hmsgB)
    have hA' : ComputableInPolyTime fInA encRand encBits := hinA.comp (hmsgA.prod hmsgB)
    have hB' : ComputableInPolyTime fInB encRand encBits := hinB.comp (hmsgA.prod hmsgB)
    have hcond := ComputableInPolyTime.beq hB' hA'
    have hc1 : ComputableInPolyTime
        (fun x : α => saeConfirmCache (BitString.ofList bKck x.2.1) (fInA x) (fInB x)
          x.2.2.1 x.2.2.2) encRand (encMemoCache encBits encBits) := by
      simpa only [saeConfirmCache, beq_iff_eq] using ComputableInPolyTime.ite' hcond
        (by unfold saeConfirmQueryKey tagSaeConfirm; fun_prop :
          ComputableInPolyTime (fun x : α =>
            [(saeConfirmQueryKey (BitString.ofList bKck x.2.1) (fInA x), x.2.2.1)])
            encRand (encMemoCache encBits encBits))
        (by unfold saeConfirmQueryKey tagSaeConfirm; fun_prop :
          ComputableInPolyTime (fun x : α =>
            [(saeConfirmQueryKey (BitString.ofList bKck x.2.1) (fInB x), x.2.2.2),
             (saeConfirmQueryKey (BitString.ofList bKck x.2.1) (fInA x), x.2.2.1)])
            encRand (encMemoCache encBits encBits))
    have hsel : ComputableInPolyTime
        (fun x : α => if fInB x = fInA x then x.2.2.1 else x.2.2.2) encRand encBits := by
      simpa only [beq_iff_eq] using ComputableInPolyTime.ite' hcond
        (by fun_prop : ComputableInPolyTime (fun x : α => x.2.2.1) encRand encBits)
        (by fun_prop : ComputableInPolyTime (fun x : α => x.2.2.2) encRand encBits)
    dsimp only [mkState]
    unfold saeKdfQueryKey tagSaeKdf saeConfirmTags
    fun_prop
  exact ((hsample.map hmk).bind hrun).congr fun t => by
    simp only [saeDdhDistinguisher, mkState, fA, fB, fInA, fInB, pmf_norm, PMF.map,
      Function.comp_def]

end PassiveKeyInd

/-! ### Section 3: Passive Transcript Password Hiding & Offline Dictionary Resistance -/

section OfflineDictionary

variable {q bKck bConfirm w : ℕ} [NeZero q]
variable {G : Type} [AddCommGroup G] [Module (ZMod q) G]
variable (p : DragonflyParams q G) (encG : G ↪ List Bool)
variable (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ)

/-- Explicit DDH distinguisher for passive transcript simulation (without `PMK`). -/
noncomputable def saeTranscriptDdhDistinguisher (pwe : G)
    (A : SAEPassiveTranscriptView q bConfirm G → FunctionOracleComp Unit Bool)
    (u v z : G) : Experiment := do
  let scaA ← ProbComp.uniform (ZMod q)
  let scaB ← ProbComp.uniform (ZMod q)
  let rawKdf ← BitString.sampleList w
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let msgA : CommitMsg q G := ⟨scaA, u - scaA • pwe⟩
  let msgB : CommitMsg q G := ⟨scaB, v - scaB • pwe⟩
  let kck := BitString.ofList bKck rawKdf
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let initCache := (saeKdfQueryKey encG z kdfCtx, rawKdf) ::
    saeConfirmCache kck inA inB rawCA rawCB
  let out ← ((A ⟨msgA, msgB, tags.1, tags.2⟩).runState (roHandler w)).run initCache
  return out.1

/-- Real passive WPA3 SAE transcript experiment (no `PMK`) for fixed `pwe`. -/
noncomputable def saePassiveTranscriptRealGame (pwe : G)
    (A : SAEPassiveTranscriptView q bConfirm G → FunctionOracleComp Unit Bool) : Experiment := do
  let rA ← ProbComp.uniform (ZMod q)
  let mA ← ProbComp.uniform (ZMod q)
  let rB ← ProbComp.uniform (ZMod q)
  let mB ← ProbComp.uniform (ZMod q)
  let rawKdf ← BitString.sampleList w
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let msgA := commitFull pwe rA mA
  let msgB := commitFull pwe rB mB
  let kElem := deriveSharedGroup pwe rA msgB
  let kck := BitString.ofList bKck rawKdf
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let initCache := (saeKdfQueryKey encG kElem kdfCtx, rawKdf) ::
    saeConfirmCache kck inA inB rawCA rawCB
  let out ← ((A ⟨msgA, msgB, tags.1, tags.2⟩).runState (roHandler w)).run initCache
  return out.1

/-- Password-independent ideal passive WPA3 SAE transcript experiment: draws uniform commits
`msgA, msgB ← U(CommitMsg q G)` and uniform confirm digests with an empty initial RO cache.
Notice `saePassiveTranscriptIdealGame` does **not** take `pwe` or `pw` as an argument. -/
noncomputable def saePassiveTranscriptIdealGame [Fintype G]
    (A : SAEPassiveTranscriptView q bConfirm G → FunctionOracleComp Unit Bool) : Experiment := do
  let msgA ← ProbComp.uniform (CommitMsg q G)
  let msgB ← ProbComp.uniform (CommitMsg q G)
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let out ← ((A ⟨msgA, msgB, tags.1, tags.2⟩).runState (roHandler w)).run []
  return out.1

private theorem eval_ddhReal_saeTranscriptDdhDistinguisher (pwe : G)
    (A : SAEPassiveTranscriptView q bConfirm G → FunctionOracleComp Unit Bool) :
    ProbComp.eval (ddhRealExperiment q pwe
        (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
          pwe A)) =
      ProbComp.eval (saePassiveTranscriptRealGame (bKck := bKck) (w := w) p encG variant ctxSTA
        scA scB pwe A) := by
  simp only [ddhRealExperiment, saeTranscriptDdhDistinguisher, saePassiveTranscriptRealGame,
    deriveSharedGroup_commitFull, ProbComp.eval_uniform, pmf_norm]
  exact (bind_commitFull_eq_bind_publicShare pwe fun rA msgA rB msgB =>
    (BitString.sampleList w).eval.bind fun rawKdf =>
    (BitString.sampleList w).eval.bind fun rawCA =>
    (BitString.sampleList w).eval.bind fun rawCB =>
    let kck := BitString.ofList bKck rawKdf
    let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
    let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
    let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
    let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
    (((A ⟨msgA, msgB, tags.1, tags.2⟩).runState (roHandler w)).run
      ((saeKdfQueryKey encG ((rA * rB) • pwe) kdfCtx, rawKdf) ::
        saeConfirmCache kck inA inB rawCA rawCB)).eval.bind fun out => PMF.pure out.1).symm

private noncomputable def saeTranscriptMidGame (pwe : G)
    (A : SAEPassiveTranscriptView q bConfirm G → FunctionOracleComp Unit Bool) : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind fun rA =>
  (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
  (PMF.uniformOfFintype (ZMod q)).bind fun scaA =>
  (PMF.uniformOfFintype (ZMod q)).bind fun scaB =>
  (BitString.uniformList w).bind fun rawKdf =>
  (BitString.uniformList w).bind fun rawCA =>
  (BitString.uniformList w).bind fun rawCB =>
  let msgA : CommitMsg q G := ⟨scaA, rA • pwe - scaA • pwe⟩
  let msgB : CommitMsg q G := ⟨scaB, rB • pwe - scaB • pwe⟩
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  (ProbOracleComp.runWith (roDistHandler w) (A ⟨msgA, msgB, tags.1, tags.2⟩)
    (saeConfirmCache (BitString.ofList bKck rawKdf) inA inB rawCA rawCB)).map Prod.fst

private def mkTranscriptView (msgA msgB : CommitMsg q G) (rawCA rawCB : List Bool) :
    SAEPassiveTranscriptView q bConfirm G :=
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  ⟨msgA, msgB, tags.1, tags.2⟩

private theorem eval_saeTranscriptIdeal_as_commits [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) {pwe : G} (hpwe : pwe ≠ 0)
    (A : SAEPassiveTranscriptView q bConfirm G → FunctionOracleComp Unit Bool) :
    ProbComp.eval (saePassiveTranscriptIdealGame (w := w) p variant ctxSTA scA scB A) =
      (PMF.uniformOfFintype (ZMod q)).bind fun rA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
      (PMF.uniformOfFintype (ZMod q)).bind fun scaA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun scaB =>
      (BitString.uniformList w).bind fun rawCA =>
      (BitString.uniformList w).bind fun rawCB =>
      let msgA : CommitMsg q G := ⟨scaA, rA • pwe - scaA • pwe⟩
      let msgB : CommitMsg q G := ⟨scaB, rB • pwe - scaB • pwe⟩
      (ProbOracleComp.runWith (roDistHandler w)
        (A (mkTranscriptView p variant ctxSTA scA scB msgA msgB rawCA rawCB)) []).map Prod.fst := by
  simp only [saePassiveTranscriptIdealGame, mkTranscriptView, ProbOracleComp.eval_runState,
    eval_roHandler, BitString.eval_sampleList, ProbComp.eval_uniform, pmf_norm, PMF.map,
    Function.comp_def, ← commitFullLaw_uniform q hcard hpwe, commitFullLaw]
  exact bind_commitFull_eq_bind_publicShare pwe fun _ msgA _ msgB =>
    (BitString.uniformList w).bind fun rawCA =>
    (BitString.uniformList w).bind fun rawCB =>
    (ProbOracleComp.runWith (roDistHandler w)
      (A (mkTranscriptView p variant ctxSTA scA scB msgA msgB rawCA rawCB)) []).bind
      fun x => PMF.pure x.1

private theorem sae_transcript_hop_drop_confirm [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) {pwe : G} (hpwe : pwe ≠ 0) (hbKck : bKck ≤ w)
    (A : SAEPassiveTranscriptView q bConfirm G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Game.advantage (saeTranscriptMidGame (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe A)
        (ProbComp.eval (saePassiveTranscriptIdealGame (w := w) p variant ctxSTA scA scB A)) ≤
      (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) := by
  have hmid : saeTranscriptMidGame (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe A =
      (PMF.uniformOfFintype (ZMod q)).bind fun rA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
      (PMF.uniformOfFintype (ZMod q)).bind fun scaA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun scaB =>
      (BitString.uniformList w).bind fun rawCA =>
      (BitString.uniformList w).bind fun rawCB =>
      (PMF.uniformOfFintype (BitString bKck)).bind fun kck =>
      let msgA : CommitMsg q G := ⟨scaA, rA • pwe - scaA • pwe⟩
      let msgB : CommitMsg q G := ⟨scaB, rB • pwe - scaB • pwe⟩
      (ProbOracleComp.runWith (roDistHandler w)
        (A (mkTranscriptView p variant ctxSTA scA scB msgA msgB rawCA rawCB))
        (saeConfirmCache kck (bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB))
          (bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)) rawCA rawCB)).map
        Prod.fst := by
    simp only [saeTranscriptMidGame, mkTranscriptView]
    refine congrArg _ (funext fun rA => congrArg _ (funext fun rB =>
      congrArg _ (funext fun scaA => congrArg _ (funext fun scaB => ?_))))
    rw [← map_ofList_uniformList hbKck]
    simp only [pmf_norm]
    pmf_swap
  rw [hmid, eval_saeTranscriptIdeal_as_commits p variant ctxSTA scA scB hcard hpwe A,
    ← Game.closeTo_iff_advantage_le, coe_nat_div_pow_eq_mul_inv]
  peel_binds rA rB scaA scaB rawCA rawCB
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, List.append_nil] using
    closeTo_drop_cache_entries (α := BitString bKck) w
      (fun kck => saeConfirmCache kck _ _ rawCA rawCB)
      (saeConfirmCache_subsingleton _ _ rawCA rawCB) [] _ (hQ _)

/-- **Passive WPA3 SAE Transcript Simulation Bound (Lazy ROM):** for any nonzero `pwe ≠ 0`, a
`qMax`-query passive ROM adversary distinguishes the real SAE transcript from the completely
password-independent ideal transcript `saePassiveTranscriptIdealGame` with advantage at most
`ddhAdvantage + qMax / q + qMax / 2 ^ bKck`. -/
theorem sae_passive_transcript_adv_le [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) {pwe : G} (hpwe : pwe ≠ 0) (hbKck : bKck ≤ w)
    (A : SAEPassiveTranscriptView q bConfirm G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (saePassiveTranscriptRealGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe A)
        (saePassiveTranscriptIdealGame (w := w) p variant ctxSTA scA scB A) ≤
      ddhAdvantage q pwe
        (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
          pwe A) +
        (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) := by
  let D := saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
    pwe A
  have hhop1 : Game.advantage (ProbComp.eval (ddhRandomExperiment q pwe D))
      (saeTranscriptMidGame (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe A) ≤
      (qMax : ℝ≥0) / (q : ℝ≥0) :=
    saeDdhRandom_drop_kdf (bKck := bKck) (bConfirm := bConfirm) (w := w) p variant ctxSTA scA scB
      encG hcard hpwe (fun msgA msgB tags _ => A ⟨msgA, msgB, tags.1, tags.2⟩)
      (fun _ _ _ _ => hQ _)
  have hhop2 := sae_transcript_hop_drop_confirm p variant ctxSTA scA scB hcard hpwe hbKck A hQ
  simp only [Experiment.advantage, ddhAdvantage,
    ← eval_ddhReal_saeTranscriptDdhDistinguisher p encG variant ctxSTA scA scB pwe A]
  game_trans [ProbComp.eval (ddhRandomExperiment q pwe D),
    saeTranscriptMidGame (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe A]
    using [le_rfl, hhop1, hhop2]

/-- **Passive Password Indistinguishability of WPA3 SAE (Offline Dictionary Resistance):**
for any two nonzero PWEs `pwe₁, pwe₂` (in particular, any two distinct passwords from a dictionary),
distinguishing their passive SAE transcripts in `qMax` ROM queries has advantage at most the sum of
their DDH advantages plus `2 * qMax / q + 2 * qMax / 2 ^ bKck`. -/
theorem sae_passive_offline_dict_pwInd_le [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) {pwe₁ pwe₂ : G} (h₁ : pwe₁ ≠ 0) (h₂ : pwe₂ ≠ 0)
    (hbKck : bKck ≤ w)
    (A : SAEPassiveTranscriptView q bConfirm G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (saePassiveTranscriptRealGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
          pwe₁ A)
        (saePassiveTranscriptRealGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
          pwe₂ A) ≤
      ddhAdvantage q pwe₁
          (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
            pwe₁ A) +
        ddhAdvantage q pwe₂
          (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
            pwe₂ A) +
        2 * ((qMax : ℝ≥0) / (q : ℝ≥0)) + 2 * ((qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0)) := by
  have hb₁ := sae_passive_transcript_adv_le p encG variant ctxSTA scA scB hcard h₁ hbKck A hQ
  have hb₂ := sae_passive_transcript_adv_le p encG variant ctxSTA scA scB hcard h₂ hbKck A hQ
  simp only [Experiment.advantage] at hb₁ hb₂ ⊢
  game_trans [ProbComp.eval (saePassiveTranscriptIdealGame (w := w) p variant ctxSTA scA scB A)]
    using [hb₁, hb₂]

/-- Passive offline dictionary recovery game (RFC 7664 §1.2.2): draws a uniform password `pw` from a
finite dictionary `Dict`, runs an honest passive SAE session with `pweOf pw`, gives the transcript
and lazy RO to offline attacker `F`, and accepts iff `F` outputs `pw`. -/
noncomputable def saeOfflineDictRecoveryGame {Dict : Type} [Fintype Dict] [Nonempty Dict]
    [DecidableEq Dict] (pweOf : Dict → G)
    (F : SAEPassiveTranscriptView q bConfirm G → FunctionOracleComp Unit Dict) : Experiment := do
  let pw ← ProbComp.uniform Dict
  saePassiveTranscriptRealGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB (pweOf pw)
    (fun v => F v >>= fun guess => pure (decide (guess = pw)))

/-- **Offline Dictionary-Attack Resistance of WPA3 SAE (RFC 7664 §1.2.2):** against any finite
dictionary `Dict` with nonzero derived PWEs, a `qMax`-query offline ROM attacker `F` observing a
passive SAE transcript recovers a uniform password with probability at most
`1 / |Dict| + ddhBound + qMax / q + qMax / 2 ^ bKck` — the `1 / |Dict|` term is NOT amplified by
the number of offline hash queries `qMax`. -/
theorem sae_passive_offline_dict_recovery_le [Fact q.Prime] [Fintype G]
    {Dict : Type} [Fintype Dict] [Nonempty Dict] [DecidableEq Dict]
    (hcard : Fintype.card G = q) (pweOf : Dict → G) (hpwe : ∀ pw : Dict, pweOf pw ≠ 0)
    (hbKck : bKck ≤ w)
    (F : SAEPassiveTranscriptView q bConfirm G → FunctionOracleComp Unit Dict)
    {qMax : ℕ} (hQ : ∀ v, (F v).IsQueryBounded qMax)
    {ddhBound : ℝ≥0}
    (hDdh : ∀ pw : Dict,
      ddhAdvantage q (pweOf pw)
        (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
          (pweOf pw) (fun v => F v >>= fun guess => pure (decide (guess = pw)))) ≤ ddhBound) :
    Experiment.succProbability
        (saeOfflineDictRecoveryGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pweOf F) ≤
      (Fintype.card Dict : ℝ≥0)⁻¹ + ddhBound +
        (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) := by
  let test (pw : Dict) (v : SAEPassiveTranscriptView q bConfirm G) : FunctionOracleComp Unit Bool :=
    F v >>= fun guess => pure (decide (guess = pw))
  have hQt (pw : Dict) (v : SAEPassiveTranscriptView q bConfirm G) :
      (test pw v).IsQueryBounded qMax := by
    simpa only [test, add_zero] using (hQ v).bind fun _ => .pure _ 0
  let idealDict : Game := (PMF.uniformOfFintype Dict).bind fun pw =>
    ProbComp.eval (saePassiveTranscriptIdealGame (w := w) p variant ctxSTA scA scB (test pw))
  have hclose : CloseTo
      (ProbComp.eval (saeOfflineDictRecoveryGame (bKck := bKck) (w := w) p encG variant ctxSTA
        scA scB pweOf F))
      idealDict
      ((ddhBound + (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    simp only [saeOfflineDictRecoveryGame, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine CloseTo.bind_right (PMF.uniformOfFintype Dict) fun pw _ => ?_
    refine Game.closeTo_iff_advantage_le.mpr ?_
    have hadv := sae_passive_transcript_adv_le p encG variant ctxSTA scA scB hcard (hpwe pw) hbKck
      (test pw) (hQt pw)
    exact hadv.trans (add_le_add (add_le_add (hDdh pw) le_rfl) le_rfl)
  have hideal : Game.succProbability idealDict = (Fintype.card Dict : ℝ≥0)⁻¹ := by
    let guessDist : PMF Dict :=
      (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgA =>
      (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgB =>
      (BitString.uniformList w).bind fun rawCA =>
      (BitString.uniformList w).bind fun rawCB =>
      (ProbOracleComp.runWith (roDistHandler w)
        (F (mkTranscriptView p variant ctxSTA scA scB msgA msgB rawCA rawCB)) []).map Prod.fst
    have heq : idealDict =
        guessDist.bind fun guess =>
          (PMF.uniformOfFintype Dict).bind fun pw =>
            (PMF.pure guess).map fun s' => decide (s' = pw) := by
      simp only [idealDict, guessDist, saePassiveTranscriptIdealGame, mkTranscriptView, test,
        ProbOracleComp.eval_runState, eval_roHandler, BitString.eval_sampleList,
        ProbComp.eval_uniform, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, pmf_norm]
      pmf_swap
    rw [heq]
    exact Game.succProbability_bind_uniformOfFintype_decide_eq guessDist PMF.pure
  have hstep :=
    Game.succProbability_le_add_of_advantage_le (Game.closeTo_iff_advantage_le.mp hclose)
  rw [hideal] at hstep
  simpa only [add_assoc] using hstep

/-- Fixed-parameter strict-PPT (`IsPPTOn`) certificate for `saeTranscriptDdhDistinguisher` on
encoded DDH triples `(u, v, z) : G × G × G`, obtained by projecting `SAEPassiveView` to
`SAEPassiveTranscriptView` and applying `isPPTOn_saeDdhDistinguisher`. -/
theorem isPPTOn_saeTranscriptDdhDistinguisher (encZ : ZMod q ↪ List Bool) (pwe : G)
    (hsampleZ : IsPPTOn (encProd encG (encProd encG encG)) encZ
      (fun _ => ProbComp.uniform (ZMod q)))
    (hsubSmul : ComputableInPolyTime (fun x : G × ZMod q => x.1 - x.2 • pwe)
      (encProd encG encZ) encG)
    (hkdfCtx : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeKdfContext p variant ctxSTA m.1 m.2))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    (hinA : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeConfirmInput p variant ctxSTA scA m.1 m.2))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    (hinB : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB m.2 m.1))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    {A : SAEPassiveTranscriptView q bConfirm G → FunctionOracleComp Unit Bool}
    (hA : IsOraclePPTOn (encSAEPassiveTranscriptView encZ encG) encBool A) :
    IsPPTOn (encProd encG (encProd encG encG)) encBool
      (fun t => saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA
        scA scB pwe A t.1 t.2.1 t.2.2) := by
  have hproj : ComputableInPolyTime
      (fun v : SAEPassiveView q bConfirm 0 G =>
        (⟨v.staCommit, v.apCommit, v.staConfirm, v.apConfirm⟩ :
          SAEPassiveTranscriptView q bConfirm G))
      (encSAEPassiveView encZ encG) (encSAEPassiveTranscriptView encZ encG) := by
    unfold encSAEPassiveView encSAEPassiveTranscriptView
    fun_prop
  exact (isPPTOn_saeDdhDistinguisher (bKck := bKck) (bPmk := 0) (w := w) p encG variant ctxSTA
    scA scB encZ pwe hsampleZ hsubSmul hkdfCtx hinA hinB (hA.preprocess hproj)).congr
    fun _ => rfl

end OfflineDictionary

/-! ### Section 4: Active Confirm-Tag Forgery and Online Single-Guess Bound -/

section ActiveConfirmForgery

variable {bKck bConfirm w : ℕ}

/-- Active SAE confirm-tag forgery experiment under an uncompromised uniform `KCK`: the honest
party's own confirm tag `cOwn = H_cn(KCK, inOwn)` is cached in the lazy RO and handed to active
forger `F`, who wins by outputting a valid peer confirm tag for a distinct confirm input
`inPeer ≠ inOwn` (guaranteed unconditionally for `.saev2`/`.saev3` and whenever `msgPeer ≠ msgOwn`
for `.sae`). -/
noncomputable def saeConfirmForgeGame (inOwn inPeer : List Bool)
    (F : BitString bConfirm → FunctionOracleComp Unit (BitString bConfirm)) : Game :=
  (BitString.uniformList w).bind fun rawOwn =>
  (PMF.uniformOfFintype (BitString bKck)).bind fun kck =>
  (ProbOracleComp.runWith (roDistHandler w) (F (BitString.ofList bConfirm rawOwn))
    [(saeConfirmQueryKey kck inOwn, rawOwn)]).bind fun (tag, cache) =>
  (roDistHandler w ((), saeConfirmQueryKey kck inPeer) cache).map fun (rawPeer, _) =>
    decide (tag = BitString.ofList bConfirm rawPeer)

/-- **Active SAE Confirm-Tag Forgery Bound:** whenever `inPeer ≠ inOwn` and `bConfirm ≤ w`, any
`qMax`-query active ROM forger observing the honest peer's confirm tag forges a valid peer confirm
tag with probability at most `qMax / 2 ^ bKck + 1 / 2 ^ bConfirm`. -/
theorem sae_active_confirm_forge_le (inOwn inPeer : List Bool) (hne : inPeer ≠ inOwn)
    (hbConf : bConfirm ≤ w)
    (F : BitString bConfirm → FunctionOracleComp Unit (BitString bConfirm))
    {qMax : ℕ} (hQ : ∀ c, (F c).IsQueryBounded qMax) :
    Game.succProbability (saeConfirmForgeGame (bKck := bKck) (w := w) inOwn inPeer F) ≤
      (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) + (2 ^ bConfirm : ℝ≥0)⁻¹ := by
  refine ENNReal.coe_le_coe.mp ?_
  rw [Game.coe_succProbability_ennreal, ENNReal.coe_add, coe_nat_div_pow_eq_mul_inv,
    ENNReal.coe_inv (pow_ne_zero bConfirm two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat]
  dsimp only [saeConfirmForgeGame]
  refine PMF.bind_apply_le_on_support _ fun rawOwn _ => ?_
  let pred (key : List Bool) (kck : BitString bKck) : Prop :=
    ∃ inp : List Bool, key = saeConfirmQueryKey kck inp
  have hsub : ∀ key, {kck : BitString bKck | pred key kck}.Subsingleton := by
    intro key k₁ ⟨i₁, h₁⟩ k₂ ⟨i₂, h₂⟩
    exact (saeConfirmQueryKey_inj (h₁.symm.trans h₂)).1
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
    ro_bind_check_le_with_init (α := BitString bKck) w
      (fun kck => [(saeConfirmQueryKey kck inOwn, rawOwn)])
      (fun kck tag cache =>
        (roDistHandler w ((), saeConfirmQueryKey kck inPeer) cache).map fun (rawPeer, _) =>
          decide (tag = BitString.ofList bConfirm rawPeer))
      pred hsub
      (fun kck e he => by
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨inOwn, rfl⟩)
      (fun kck tag pre hpre => by
        have hlk : (pre ++ [(saeConfirmQueryKey kck inOwn, rawOwn)]).lookup
            (saeConfirmQueryKey kck inPeer) = none :=
          List.lookup_eq_none_iff.2 fun e he => bne_iff_ne.2 fun hq => by
            rcases List.mem_append.mp he with hp | hi
            · exact hpre e hp ⟨inPeer, hq.symm⟩
            · simp only [List.mem_singleton] at hi
              subst hi
              exact hne (saeConfirmQueryKey_inj hq).2
        dsimp only [roDistHandler]
        rw [Cslib.memoize_of_none _ _ _ hlk]
        simp only [pmf_norm, eq_comm (a := tag)]
        change ((BitString.uniformList w).map
          ((fun x => decide (x = tag)) ∘ BitString.ofList bConfirm)) true ≤ _
        simp only [← PMF.map_comp, map_ofList_uniformList hbConf, PMF.map_decide_eq_apply_true,
          PMF.uniformOfFintype_apply, BitString.card, Nat.cast_pow, Nat.cast_ofNat, le_rfl])
      (F (BitString.ofList bConfirm rawOwn)) (hQ _)

/-- Single-guess online dictionary game (RFC 7664 §4): a uniform password `pw ← U(Dict)` is chosen;
an active adversary commits to a single candidate password `guess : Dict` before observing the
session's confirm response. If `guess = pw`, the adversary trivially succeeds; if `guess ≠ pw`, it
must forge the peer's confirm tag against an independent `KCK` via `saeConfirmForgeGame`. -/
noncomputable def saeOnlineSingleGuessGame {Dict : Type} [Fintype Dict] [Nonempty Dict]
    [DecidableEq Dict] (inOwn inPeer : List Bool) (guess : Dict)
    (F : BitString bConfirm → FunctionOracleComp Unit (BitString bConfirm)) : Game :=
  (PMF.uniformOfFintype Dict).bind fun pw =>
    if guess = pw then PMF.pure true
    else saeConfirmForgeGame (bKck := bKck) (w := w) inOwn inPeer F

/-- **Single-Guess Online Dictionary Bound (RFC 7664 §4):** in one active online handshake against
a uniform dictionary `Dict`, committing to any guess `guess : Dict` and running a `qMax`-query ROM
forger `F` succeeds with probability at most `1 / |Dict| + qMax / 2 ^ bKck + 1 / 2 ^ bConfirm`. -/
theorem sae_online_single_guess_dict_le {Dict : Type} [Fintype Dict] [Nonempty Dict]
    [DecidableEq Dict] (inOwn inPeer : List Bool) (hne : inPeer ≠ inOwn) (hbConf : bConfirm ≤ w)
    (guess : Dict)
    (F : BitString bConfirm → FunctionOracleComp Unit (BitString bConfirm))
    {qMax : ℕ} (hQ : ∀ c, (F c).IsQueryBounded qMax) :
    Game.succProbability
        (saeOnlineSingleGuessGame (bKck := bKck) (w := w) inOwn inPeer guess F) ≤
      (Fintype.card Dict : ℝ≥0)⁻¹ +
        (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) + (2 ^ bConfirm : ℝ≥0)⁻¹ := by
  have hforge := sae_active_confirm_forge_le (bKck := bKck) (w := w) inOwn inPeer hne hbConf F hQ
  refine ENNReal.coe_le_coe.mp ?_
  rw [Game.coe_succProbability_ennreal]
  simp only [saeOnlineSingleGuessGame, PMF.bind_apply, tsum_fintype]
  have hbound : ∑ pw : Dict, PMF.uniformOfFintype Dict pw *
      (if guess = pw then PMF.pure true else saeConfirmForgeGame (bKck := bKck) (w := w)
        inOwn inPeer F) true ≤
      ∑ pw : Dict, (PMF.uniformOfFintype Dict pw * (if guess = pw then (1 : ℝ≥0∞) else 0) +
        PMF.uniformOfFintype Dict pw *
          (saeConfirmForgeGame (bKck := bKck) (w := w) inOwn inPeer F true)) := by
    refine Finset.sum_le_sum fun pw _ => ?_
    by_cases h : guess = pw
    · simp only [h, ↓reduceIte, PMF.pure_apply_self, mul_one, le_self_add]
    · simp only [h, ↓reduceIte, mul_zero, zero_add, le_rfl]
  refine hbound.trans ?_
  have hsum1 : ∑ pw : Dict, PMF.uniformOfFintype Dict pw = 1 := by
    simp only [PMF.uniformOfFintype_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
  have hguess : ∑ pw : Dict, PMF.uniformOfFintype Dict pw *
      (if guess = pw then (1 : ℝ≥0∞) else 0) = (Fintype.card Dict : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_eq_single guess]
    · simp [PMF.uniformOfFintype_apply]
    · intro pw _ hne'
      simp [hne'.symm]
    · intro hg; exact absurd (Finset.mem_univ guess) hg
  rw [hguess, ← Game.coe_succProbability_ennreal, add_assoc, ENNReal.coe_add,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
  exact add_le_add le_rfl (ENNReal.coe_le_coe.mpr hforge)

end ActiveConfirmForgery

/-! ### Section 5: Concrete Non-Vacuity Witnesses (`ZMod 7`, `Fin 4`) -/

section Witnesses

open Cslib.Crypto.Protocols.PAKE.CPace

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def encodeZ7 (x : ZMod 7) : List Byte :=
  [⟨x.val, by have := x.val_lt; omega⟩]

private def decodeZ7 : List Byte → Option (ZMod 7)
  | [b] => if b.val < 7 then some (b.val : ZMod 7) else none
  | _ => none

private theorem decodeZ7_encodeZ7 (x : ZMod 7) : decodeZ7 (encodeZ7 x) = some x := by
  simp [encodeZ7, decodeZ7, x.val_lt]

private def mapNonzeroZ7 (bs : List Byte) : ZMod 7 :=
  ((bs.foldl (fun acc b => (acc * 3 + b.val) % 6) 0 + 1 : ℕ) : ZMod 7)

private def macScalarZ7 (p : List Byte × List Byte) : (ZMod 7)ˣ :=
  Units.mk0 (mapNonzeroZ7 (p.1 ++ p.2)) (by
    dsimp only [mapNonzeroZ7]
    intro h
    have hlt : (p.1 ++ p.2).foldl (fun acc b => (acc * 3 + b.val) % 6) 0 < 6 := by
      have hmod : ∀ (xs : List Byte) (a : ℕ), a < 6 →
          xs.foldl (fun acc b => (acc * 3 + b.val) % 6) a < 6 := by
        intro xs
        induction xs with
        | nil => intro a ha; exact ha
        | cons _ tl ih => intro a _; exact ih _ (Nat.mod_lt _ (by decide))
      exact hmod (p.1 ++ p.2) 0 (by decide)
    have hval := congrArg ZMod.val h
    simp only [ZMod.val_natCast, ZMod.val_zero] at hval
    omega)

private def paramsZ7 : DragonflyParams 7 (ZMod 7) where
  encode := encodeZ7
  encodeShared := encodeZ7
  decode := decodeZ7
  decode_encode := decodeZ7_encodeZ7
  hashPWE pair pw := mapNonzeroZ7 (pair.1 ++ pair.2 ++ pw)
  hashToPT ssid pw pwId := mapNonzeroZ7 (ssid ++ pw ++ pwId)
  deriveMacScalar := macScalarZ7

private def encZ7Bits : ZMod 7 ↪ List Bool where
  toFun x := bytesToBitsBE (encodeZ7 x)
  inj' x y h := by
    have h1 := congrArg bitsToBytesBE? h
    simp only [bitsToBytesBE?_bytesToBitsBE, Option.some.injEq] at h1
    exact Option.some.inj (by rw [← decodeZ7_encodeZ7 x, ← decodeZ7_encodeZ7 y, h1])

private def testKeySchedule : SAEKeySchedule 4 4 4 4 where
  kdfSAE shared ctx :=
    let b := bytesToBitsBE (shared ++ ctx)
    (BitString.ofList 4 b, BitString.ofList 4 (b.drop 4))
  kdfSAEPK shared ctx :=
    let b := bytesToBitsBE (shared ++ ctx)
    (BitString.ofList 4 b, BitString.ofList 4 (b.drop 4), BitString.ofList 4 (b.drop 8))
  confirmMac kck inp :=
    BitString.ofList 4 (List.ofFn kck ++ bytesToBitsBE inp)

private def macSta : List Byte := [0x01, 0x02, 0x03, 0x04, 0x05, 0x06]
private def macAp : List Byte := [0x10, 0x20, 0x30, 0x40, 0x50, 0x60]

private def ctxSta : SAESessionCtx :=
  ⟨asciiBytes "CafeWiFi", asciiBytes "wifi-pass", [], macSta, macAp, .sta⟩

private def secA : CommitSecrets 7 :=
  ⟨⟨2, 4, by decide, by decide⟩, ⟨3, 5, by decide, by decide⟩⟩

private def secB : CommitSecrets 7 :=
  ⟨⟨5, 3, by decide, by decide⟩, ⟨4, 2, by decide, by decide⟩⟩

private def trivialWordSig : WordSignatureScheme where
  keyGen _ := pure (bytesToBitsBE [0xaa], [true])
  sign _ msg := pure msg
  verify _ msg sig := sig == msg
  keyGen_ppt := (ComputableInPolyTime.const (bytesToBitsBE [0xaa], [true])).isPPTOn
  sign_ppt := (ComputableInPolyTime.snd encBits encBits).isPPTOn
  verify_polyTime := by fun_prop
  verify_sign _ _ _ _ msg sig hsig := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    simp [hsig]

private def trivialModWrap : SAEPKWrap 4 (List Byte) where
  wrap _ m := m
  unwrap _ c := some c
  unwrap_wrap _ _ := rfl

private def encodeBoolBytes (bs : List Bool) : List Byte :=
  bs.map fun b => if b then 1 else 0

private def decodeBoolBytes (bs : List Bool) : List Bool :=
  bs.map fun b => b != 0

private theorem decodeBoolBytes_encodeBoolBytes (bs : List Bool) :
    decodeBoolBytes (encodeBoolBytes bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    cases b
    · change (false :: decodeBoolBytes (encodeBoolBytes tl)) = false :: tl
      exact congrArg (false :: ·) ih
    · change (true :: decodeBoolBytes (encodeBoolBytes tl)) = true :: tl
      exact congrArg (true :: ·) ih

private def trivialBundleWrap : SAEPKWrap 4 SAEPKBundle where
  wrap _ b := lvCat [b.modifier, b.kAp, encodeBoolBytes b.keyAuth]
  unwrap _ c := do
    let (m, r1) ← parsePrependLen c
    let (k, r2) ← parsePrependLen r1
    let (sigB, _) ← parsePrependLen r2
    some ⟨m, k, decodeBoolBytes sigB⟩
  unwrap_wrap _ b := by
    have hlast : parsePrependLen (prependLen (encodeBoolBytes b.keyAuth)) =
        some (encodeBoolBytes b.keyAuth, []) := by
      simpa only [List.append_nil] using parsePrependLen_append (encodeBoolBytes b.keyAuth) []
    simp only [lvCat_cons, lvCat_nil, List.append_nil, Option.bind_eq_bind,
      parsePrependLen_append, Option.bind_some, hlast, decodeBoolBytes_encodeBoolBytes]

private def testSaePkConfig : SAEPKConfig 4 where
  sec := 1
  fpBits := 8
  fpHash _ := List.replicate 16 false
  sigScheme := trivialWordSig
  modWrap := trivialModWrap
  bundleWrap := trivialBundleWrap

private theorem pwe_hnp_ne_zero :
    derivePWE paramsZ7 .huntingAndPecking ctxSta.ssid ctxSta.password ctxSta.passwordId
      ctxSta.ownMac ctxSta.peerMac ≠ 0 := by
  decide

private theorem pwe_h2e_ne_zero :
    derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password ctxSta.passwordId
      ctxSta.ownMac ctxSta.peerMac ≠ 0 := by
  decide

private example :
    derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password [] macSta macAp =
      derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password [] macAp macSta ∧
    processCommitGroup (1 : ZMod 7) secA (commit (1 : ZMod 7) secA) = none ∧
    deriveSharedGroup (1 : ZMod 7) secA.rand
      ⟨(commit (1 : ZMod 7) secB).scalar + 3,
        (commit (1 : ZMod 7) secB).element - (3 : ZMod 7) • (1 : ZMod 7)⟩ =
      deriveSharedGroup (1 : ZMod 7) secA.rand (commit (1 : ZMod 7) secB) ∧
    passiveCommitFullLaw 7 (1 : ZMod 7) = passiveCommitFullLaw 7 (2 : ZMod 7) ∧
    CloseTo (passiveCommitUnitLaw 7 (1 : ZMod 7)) (passiveCommitUnitLaw 7 (2 : ZMod 7))
      (8 * (7 : ℝ≥0∞)⁻¹) :=
  ⟨derivePWE_comm paramsZ7 .hashToElement _ _ _ _ _,
    processCommitGroup_reflection_none (1 : ZMod 7) secA,
    commit_reblind_invariant (1 : ZMod 7) secA.rand 3 (commit (1 : ZMod 7) secB),
    passiveCommitFullLaw_eq_of_ne_zero 7 (ZMod.card 7) (by decide) (by decide),
    closeTo_passiveCommitUnitLaw_of_ne_zero 7 (ZMod.card 7) (by decide) (by decide)⟩

private example (v : SAEVariant) :
    let pwe := derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password ctxSta.passwordId
      ctxSta.ownMac ctxSta.peerMac
    let msgA := commit pwe secA
    let msgB := commit pwe secB
    ∃ kElem : ZMod 7,
      processCommitGroup pwe secA msgB = some kElem ∧
      processCommitGroup pwe secB msgA = some kElem ∧
      saeDeriveKeys paramsZ7 testKeySchedule v false ctxSta msgA msgB kElem =
        saeDeriveKeys paramsZ7 testKeySchedule v false ctxSta.peerCtx msgB msgA kElem := by
  have hne : commit (derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password
      ctxSta.passwordId ctxSta.ownMac ctxSta.peerMac) secB ≠
    commit (derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password
      ctxSta.passwordId ctxSta.ownMac ctxSta.peerMac) secA := by decide
  have hsA : (commit (derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password
      ctxSta.passwordId ctxSta.ownMac ctxSta.peerMac) secA).scalar ≠ 0 := by decide
  have hsB : (commit (derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password
      ctxSta.passwordId ctxSta.ownMac ctxSta.peerMac) secB).scalar ≠ 0 := by decide
  obtain ⟨k, h1, h2, h3, _, _⟩ :=
    sae_honest_key_agreement paramsZ7 testKeySchedule v .hashToElement false ctxSta secA secB
      1 1 pwe_h2e_ne_zero hne hsA hsB
  have hcomm : derivePWE paramsZ7 .hashToElement ctxSta.peerCtx.ssid ctxSta.peerCtx.password
      ctxSta.peerCtx.passwordId ctxSta.peerCtx.ownMac ctxSta.peerCtx.peerMac =
      derivePWE paramsZ7 .hashToElement ctxSta.ssid ctxSta.password ctxSta.passwordId
        ctxSta.ownMac ctxSta.peerMac :=
    derivePWE_comm paramsZ7 .hashToElement ctxSta.ssid ctxSta.password ctxSta.passwordId
      ctxSta.peerMac ctxSta.ownMac
  rw [hcomm] at h1 h2 h3
  exact ⟨k, h1, h2, h3⟩

private example :
    let ctxSta2 : SAESessionCtx := { ctxSta with ownMac := macAp, peerMac := macSta, role := .sta }
    let ctxOtherSsid : SAESessionCtx := { ctxSta.peerCtx with ssid := asciiBytes "EvilWiFi" }
    let pwe := derivePWE paramsZ7 .huntingAndPecking ctxSta.ssid ctxSta.password ctxSta.passwordId
      ctxSta.ownMac ctxSta.peerMac
    let msg1 := commit pwe secA
    let msg2 := commit pwe secB
    (∃ kElem : ZMod 7,
      processCommitGroup pwe secA msg2 = some kElem ∧
      saeVerifyConfirm paramsZ7 testKeySchedule .sae ctxSta
        (saeDeriveKeys paramsZ7 testKeySchedule .sae false ctxSta msg1 msg2 kElem).kck 1 msg1 msg2
        (saeMakeConfirm paramsZ7 testKeySchedule .sae ctxSta2
          (saeDeriveKeys paramsZ7 testKeySchedule .sae false ctxSta2 msg2 msg1 kElem).kck
          1 msg2 msg1) = true) ∧
    saeConfirmInput paramsZ7 .saev2 ctxSta2 1 msg2 msg1 ≠
      saeConfirmInput paramsZ7 .saev2 ctxSta.peerCtx 1 msg2 msg1 ∧
    saeConfirmInput paramsZ7 .saev3 ctxOtherSsid 1 msg2 msg1 ≠
      saeConfirmInput paramsZ7 .saev3 ctxSta.peerCtx 1 msg2 msg1 := by
  intro ctxSta2 ctxOtherSsid pwe msg1 msg2
  have hne : commit pwe secB ≠ commit pwe secA := by decide
  have hsA : (commit pwe secA).scalar ≠ 0 := by decide
  have hsB : (commit pwe secB).scalar ≠ 0 := by decide
  obtain ⟨k, h1, _, _, hv1, _⟩ :=
    standardSAE_sameRole_relay_attack paramsZ7 testKeySchedule .huntingAndPecking false
      ctxSta ctxSta2 secA secB 1 1 rfl rfl rfl rfl rfl pwe_hnp_ne_zero hne hsA hsB
  have hcomm : derivePWE paramsZ7 .huntingAndPecking ctxSta2.ssid ctxSta2.password
      ctxSta2.passwordId ctxSta2.ownMac ctxSta2.peerMac = pwe :=
    derivePWE_comm paramsZ7 .huntingAndPecking ctxSta.ssid ctxSta.password ctxSta.passwordId
      macAp macSta
  rw [hcomm] at h1 hv1
  refine ⟨⟨k, h1, hv1⟩,
    saev2_blocks_sameRole_relay paramsZ7 ctxSta ctxSta2 rfl 1 msg1 msg2,
    saev3_blocks_crossSsid_relay paramsZ7 ctxSta ctxOtherSsid (by decide) 1 msg1 msg2⟩

private example :
    (wpa3SaeStagePAKE paramsZ7 testKeySchedule .saev3 .hashToElement
      ctxSta.ssid [] macSta macAp).Correct ∧
    let msgA := commit (1 : ZMod 7) secA
    let msgB := commit (1 : ZMod 7) secB
    let kck : BitString 4 := fun _ => false
    let kek : BitString 4 := fun _ => true
    let fp : List Bool := List.replicate 8 false
    (∀ payload ∈ (ProbComp.eval (saePkApConfirm paramsZ7 testKeySchedule testSaePkConfig .saev3
        ctxSta.peerCtx kck kek 1 msgB msgA [0x42] [0xaa] [true])).support,
      saePkStaVerify paramsZ7 testKeySchedule testSaePkConfig .saev3 ctxSta kck kek 1
        msgA msgB fp payload = true) ∧
    (∀ payload ∈ (ProbComp.eval (saePkPlusApConfirm paramsZ7 testKeySchedule testSaePkConfig .saev3
        ctxSta.peerCtx kck kek 1 msgB msgA [0x42] [0xaa] [true])).support,
      saePkPlusStaVerify paramsZ7 testKeySchedule testSaePkConfig .saev3 ctxSta kck kek 1
        msgA msgB fp payload = true) := by
  have hkey : (bytesToBitsBE [0xaa], [true]) ∈
      (ProbComp.eval (testSaePkConfig.sigScheme.keyGen 1)).support := by
    simp [testSaePkConfig, trivialWordSig]
  have hfp : saePkCheckFingerprint testSaePkConfig.fpHash testSaePkConfig.sec
      testSaePkConfig.fpBits ctxSta.ssid [0x42] [0xaa] (List.replicate 8 false) = true := by
    decide
  exact ⟨wpa3SaeStagePAKE_correct paramsZ7 testKeySchedule .saev3 .hashToElement
      ctxSta.ssid [] macSta macAp,
    fun p hp => saePk_honest_complete paramsZ7 testKeySchedule testSaePkConfig .saev3 ctxSta
      (fun _ => false) (fun _ => true) 1 _ _ 1 [0x42] [0xaa] [true] _ hkey hfp p hp,
    fun p hp => saePkPlus_honest_complete paramsZ7 testKeySchedule testSaePkConfig .saev3 ctxSta
      (fun _ => false) (fun _ => true) 1 _ _ 1 [0x42] [0xaa] [true] _ hkey hfp p hp⟩

private example :
    let A : SAEPassiveView 7 4 4 (ZMod 7) → FunctionOracleComp Unit Bool := fun _ => pure false
    let AT : SAEPassiveTranscriptView 7 4 (ZMod 7) → FunctionOracleComp Unit Bool :=
      fun _ => pure false
    let FDict : SAEPassiveTranscriptView 7 4 (ZMod 7) → FunctionOracleComp Unit (Fin 4) :=
      fun _ => pure 0
    let FConf : BitString 4 → FunctionOracleComp Unit (BitString 4) :=
      fun _ => pure (fun _ => false)
    let pweOf : Fin 4 → ZMod 7 := fun i => ((i.val + 1 : ℕ) : ZMod 7)
    Experiment.advantage
        (saePassiveKeyRealGame (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1 1 A)
        (saePassiveKeyIdealGame (bKck := 4) (w := 8) paramsZ7 .saev3 ctxSta 1 1 1 A) ≤
      ddhAdvantage 7 (1 : ZMod 7)
        (saeDdhDistinguisher (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1 1 A) +
        ((0 : ℕ) : ℝ≥0) / ((7 : ℕ) : ℝ≥0) ∧
    Experiment.advantage
        (saePassiveTranscriptRealGame (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
          1 AT)
        (saePassiveTranscriptRealGame (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
          2 AT) ≤
      ddhAdvantage 7 (1 : ZMod 7)
          (saeTranscriptDdhDistinguisher (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
            1 AT) +
        ddhAdvantage 7 (2 : ZMod 7)
          (saeTranscriptDdhDistinguisher (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
            2 AT) +
        2 * (((0 : ℕ) : ℝ≥0) / ((7 : ℕ) : ℝ≥0)) + 2 * (((0 : ℕ) : ℝ≥0) / (2 ^ 4 : ℝ≥0)) ∧
    Experiment.succProbability
        (saeOfflineDictRecoveryGame (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
          pweOf FDict) ≤
      (Fintype.card (Fin 4) : ℝ≥0)⁻¹ + 1 + ((0 : ℕ) : ℝ≥0) / ((7 : ℕ) : ℝ≥0) +
        ((0 : ℕ) : ℝ≥0) / (2 ^ 4 : ℝ≥0) ∧
    Game.succProbability
        (saeOnlineSingleGuessGame (bKck := 4) (w := 8) [false] [true] (0 : Fin 4) FConf) ≤
      (Fintype.card (Fin 4) : ℝ≥0)⁻¹ + ((0 : ℕ) : ℝ≥0) / (2 ^ 4 : ℝ≥0) + (2 ^ 4 : ℝ≥0)⁻¹ := by
  intro A AT FDict FConf pweOf
  have hpwe : ∀ i : Fin 4, pweOf i ≠ 0 := by intro i; fin_cases i <;> decide
  refine ⟨
    sae_passive_keyInd_le_ddh (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
      (ZMod.card 7) (pwe := (1 : ZMod 7)) (by decide) (by decide) A (qMax := 0)
      (fun _ => .pure _ 0),
    sae_passive_offline_dict_pwInd_le (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
      (ZMod.card 7) (pwe₁ := (1 : ZMod 7)) (pwe₂ := (2 : ZMod 7)) (by decide) (by decide)
      (by decide) AT (qMax := 0) (fun _ => .pure _ 0),
    sae_passive_offline_dict_recovery_le (bKck := 4) (w := 8) paramsZ7 encZ7Bits .saev3 ctxSta 1 1
      (ZMod.card 7) pweOf hpwe (by decide) FDict (qMax := 0) (fun _ => .pure _ 0)
      (ddhBound := 1) (fun _ => Game.advantage_le_one _ _),
    sae_online_single_guess_dict_le (bKck := 4) (w := 8) [false] [true] (by decide) (by decide)
      (0 : Fin 4) FConf (qMax := 0) (fun _ => .pure _ 0)⟩

end Witnesses

end Cslib.Crypto.Protocols.PAKE.WPA3SAE
