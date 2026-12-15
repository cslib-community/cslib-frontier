/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.Scheme
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleMoleCommon

/-!
# Concrete Degree-32 `VOLE-IHAT` Scheme, Circuit Equivalences, and Correctness

Concrete instantiation of Issuer-Hiding Anonymous Tokens (`VOLE-IHAT`, [VOLEIHAT2026],
[VoleMole2026]) over `Keccak-p[800, 12]` (`KP800`, [NISTFIPS202]) and degree-`32` binary-selector
QuickSilver circuits with `u16` show cap (`maxShows ≤ 65535`) and Anchor-Set cap
(`anchors.length ≤ 2^30`).

## Scope

* **Fixed-permutation instantiation (`#4987`).** Every scheme definition, circuit equivalence, and
  correctness theorem here holds for any fixed permutation `π : Equiv.Perm (FixedBytes 100)` (in
  particular `keccakP800Perm rc`). Protocol-level security reductions (OMUF, challenge binding, and
  unlinkability) and standalone bidirectional `KP800` ideal-permutation bounds are separate
  follow-up layers and are not proved in this module.
* **Bounded-wire correctness.** Because `maxShows` is encoded as a `u16` (`≤ 65535`) and the
  binary anchor selector supports `≤ 2^30` Anchors, `voleIhatScheme` satisfies bounded-wire
  redemption correctness (`voleIhatScheme_redeemCorrect_withinCaps`) and explicitly does not
  satisfy unbounded `IHAT.Scheme.RedeemCorrect` (`voleIhatScheme_not_unbounded_redeemCorrect`).
* Concrete FAEST-EM-128f wire sizes (`voleIhat_wireSizes`) are also verified as an auxiliary check.

## Main definitions

* `kp800IhatCom`, `voleIhatCarriers`, `voleIhatBlindCom`, `voleIhatConfig`, `voleIhatScheme`:
  concrete `VOLE-IHAT` primitive bundle and `IHAT.Scheme` instantiation.
* `VoleIhatIssueStmt`, `VoleIhatIssueWit`, `VoleIhatRedeemStmt`, `VoleIhatRedeemWit`: concrete
  issuance and redemption statement/witness aliases.
* `VoleIhatIssueCircuit`, `VoleIhatRedeemAux`, `VoleIhatRedeemCircuit`: degree-`32`
  meet-in-the-middle `KP800` + `rangeCheck16` + binary-selector circuit relations.

## Main results

* `voleIhatIssueCircuit_iff`, `voleIhatRedeemCircuit_iff`: exact equivalences between the
  degree-`32` `KP800` circuits and `IhatIssueRel` / `IhatRedeemRel`.
* `voleIhat_mux_uov_degree_le_32`: binary-muxed degree-`2` UOV verification stays within degree
  `32` for every Anchor Set of size `n ≤ 2^30`.
* `voleIhatScheme_issueCorrect`, `voleIhatScheme_redeemCorrect_withinCaps`,
  `voleIhatScheme_not_unbounded_redeemCorrect`, `voleIhatScheme_nullifierDeterministic`:
  issuance correctness, bounded-wire redemption correctness, `u16` cap-boundary witness, and
  unconditional nullifier determinism.

## References

* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST].
* [NIST, *SHA-3 Standard*, FIPS PUB 202][NISTFIPS202], Section 3.1.2.
* [W. Beullens et al., *UOV*, v3.0, Appendix A][UOV2026].
* [T. Zhang and C. Patton, *VOLE-IHAT*][VOLEIHAT2026].
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026].
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleIhatD32

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.MintPresent
open Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.AnonymousToken.Circuits
open Cslib.Crypto.AnonymousToken.Circuits.Keccak800Mitm
open Cslib.Crypto.AnonymousToken.Circuits.SparseCarryAndRange

/-! ### Concrete `VOLE-IHAT` scheme and primitive bundle -/

/-- Concrete `VOLE-IHAT` commitment evaluation on `MintPresent.IhatComMsg`, mapping
`(m, r) ↦ KP800(ihatComState ⟨m.nfKey, m.ctxIss, r⟩)[..45]`. -/
@[expose] def kp800IhatCom (π : Equiv.Perm (FixedBytes 100))
    (m : MintPresent.IhatComMsg (FixedBytes 16) (FixedBytes 16)) (r : FixedBytes 16) :
    FixedBytes 45 :=
  kp800IhatComOfInput π { nfKey := m.nfKey, ctxIss := m.ctxIss, r := r }

/-- Concrete `IhatCarriers` for degree-`32` `VOLE-IHAT` (`Com = Target = FixedBytes 45`,
`NfKey = Opening = Context = FixedBytes 16`, `Nullifier = FixedBytes 24`,
`Challenge = FixedBytes 32`). -/
abbrev voleIhatCarriers (PK SK Sig IssueProof RedeemProof : Type) : IhatCarriers where
  PK := PK
  SK := SK
  Context := FixedBytes 16
  Challenge := FixedBytes 32
  NfKey := FixedBytes 16
  Nullifier := FixedBytes 24
  Com := FixedBytes 45
  Opening := FixedBytes 16
  Target := FixedBytes 45
  Sig := Sig
  IssueProof := IssueProof
  RedeemProof := RedeemProof

/-- Concrete `VOLE-IHAT` `BlindCom` using uniform `16`-byte opening `r` and `kp800IhatCom π`. -/
@[expose] noncomputable def voleIhatBlindCom (π : Equiv.Perm (FixedBytes 100)) :
    BlindCom (MintPresent.IhatComMsg (FixedBytes 16) (FixedBytes 16))
      (FixedBytes 45) (FixedBytes 16) where
  openSample := ProbComp.uniform (FixedBytes 16)
  eval := kp800IhatCom π

/-- Public issuance statement `(ctxIss, c)` for concrete `VOLE-IHAT`. -/
abbrev VoleIhatIssueStmt : Type := IhatIssueStmt (FixedBytes 16) (FixedBytes 45)

/-- Private issuance witness `(nfKey, r)` for concrete `VOLE-IHAT`. -/
abbrev VoleIhatIssueWit : Type := IhatIssueWit (FixedBytes 16) (FixedBytes 16)

/-- Public redemption statement `(anchors, ctxIss, ctxRed, chal, maxShows, nf)` for `VOLE-IHAT`. -/
abbrev VoleIhatRedeemStmt (PK : Type) : Type :=
  IhatRedeemStmt PK (FixedBytes 16) (FixedBytes 32) (FixedBytes 24)

/-- Private redemption witness `(anchorIdx, nfKey, r, showIndex, sig)` for `VOLE-IHAT`. -/
abbrev VoleIhatRedeemWit (Sig : Type) : Type :=
  IhatRedeemWit (FixedBytes 16) (FixedBytes 16) Sig

/-- Concrete `VOLE-IHAT` `IhatConfig` (`proofFreeIssue = false`, `tag c _ = c`,
`maxShowsCap = some 65535`, `maxAnchorsCap = some (2 ^ 30)`). -/
@[expose] noncomputable def voleIhatConfig {PK SK Sig IssueProof RedeemProof : Type}
    [DecidableEq PK]
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hIssRel : ∀ stmt wit, issueSys.rel stmt wit ↔
      IhatIssueRel (C := voleIhatCarriers PK SK Sig IssueProof RedeemProof)
        false (voleIhatBlindCom π) stmt wit)
    (hRedRel : ∀ stmt wit, redeemSys.rel stmt wit ↔
      IhatRedeemRel (C := voleIhatCarriers PK SK Sig IssueProof RedeemProof)
        (some ihatMaxShows) (some ihatMaxAnchors) (kp800IhatDerive π)
        (voleIhatBlindCom π) (fun c _ => c) sig stmt wit) :
    IhatConfig (voleIhatCarriers PK SK Sig IssueProof RedeemProof) where
  nfKeyGen := ProbComp.uniform (FixedBytes 16)
  deriveNf := kp800IhatDerive π
  proofFreeIssue := false
  maxShowsCap := some ihatMaxShows
  maxAnchorsCap := some ihatMaxAnchors
  mint :=
    { com := voleIhatBlindCom π
      tag := fun c _ => c
      sig := sig
      issueProof := issueSys }
  redeemSys := redeemSys
  issueRel_iff := hIssRel
  redeemRel_iff := hRedRel

/-- Concrete degree-`32` `VOLE-IHAT` `IHAT.Scheme`. -/
@[expose] noncomputable def voleIhatScheme {PK SK Sig IssueProof RedeemProof : Type}
    [DecidableEq PK]
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hIssRel : ∀ stmt wit, issueSys.rel stmt wit ↔
      IhatIssueRel (C := voleIhatCarriers PK SK Sig IssueProof RedeemProof)
        false (voleIhatBlindCom π) stmt wit)
    (hRedRel : ∀ stmt wit, redeemSys.rel stmt wit ↔
      IhatRedeemRel (C := voleIhatCarriers PK SK Sig IssueProof RedeemProof)
        (some ihatMaxShows) (some ihatMaxAnchors) (kp800IhatDerive π)
        (voleIhatBlindCom π) (fun c _ => c) sig stmt wit) :
    IHAT.Scheme (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) :=
  commitProveIHAT (voleIhatConfig π sig issueSys redeemSys hIssRel hRedRel)

/-! ### Exact degree-32 issue & redeem circuit equivalences and wire sizes -/

/-- Exact degree-`32` `VOLE-IHAT` issuance circuit (`132 B` witness: `16 B r + 16 B nf_key +
100 B s7`). -/
structure VoleIhatIssueCircuit (rc : Fin 12 → Fin 32 → Bool)
    (stmt : VoleIhatIssueStmt) (wit : VoleIhatIssueWit) (s7Com : KState (ZMod 2)) : Prop where
  /-- Round-7 meet-in-the-middle constraint for `Com(nf_key, ctx_iss, r)`. -/
  com_meet :
    meetResidual rc
      (fixedBytes100ToKState (ihatComState ⟨wit.nfKey, stmt.ctxIss, wit.r⟩)) s7Com = 0
  /-- `45`-byte commitment digest extracted from `forward5 rc s7Com`. -/
  com_out :
    (uovTargetOutputEquiv (kStateToFixedBytes100 (forward5 rc s7Com))).1 = stmt.c

/-- Exact equivalence between the degree-`32` `VOLE-IHAT` issuance circuit and `IhatIssueRel`
for any carrier instantiation. -/
theorem voleIhatIssueCircuit_iff {PK SK Sig IssueProof RedeemProof : Type}
    (rc : Fin 12 → Fin 32 → Bool)
    (stmt : VoleIhatIssueStmt) (wit : VoleIhatIssueWit) :
    (∃ s7Com, VoleIhatIssueCircuit rc stmt wit s7Com) ↔
      IhatIssueRel (C := voleIhatCarriers PK SK Sig IssueProof RedeemProof)
        false (voleIhatBlindCom (keccakP800Perm rc)) stmt wit := by
  have hrelEq : IhatIssueRel (C := voleIhatCarriers PK SK Sig IssueProof RedeemProof)
      false (voleIhatBlindCom (keccakP800Perm rc)) stmt wit =
      ((uovTargetOutputEquiv (kStateToFixedBytes100 (forward5 rc (middle3 rc (forward4 rc
        (fixedBytes100ToKState (ihatComState ⟨wit.nfKey, stmt.ctxIss, wit.r⟩))))))).1 =
        stmt.c) := by
    simp only [IhatIssueRel, Bool.false_eq_true, ↓reduceIte, voleIhatBlindCom, kp800IhatCom,
      kp800IhatComOfInput, keccakP800Perm_apply]
  rw [hrelEq]
  constructor
  · rintro ⟨s7, hmeet, hout⟩
    rw [meetResidual_eq_zero_iff] at hmeet
    subst hmeet
    exact hout
  · intro hrel
    exact ⟨middle3 rc (forward4 rc (fixedBytes100ToKState
        (ihatComState ⟨wit.nfKey, stmt.ctxIss, wit.r⟩))),
      (meetResidual_eq_zero_iff _ _ _).mpr rfl, hrel⟩

/-- Auxiliary degree-`32` witness for `VOLE-IHAT` redemption (`353 + anchorSelectorBytes n` B). -/
structure VoleIhatRedeemAux (n : ℕ) where
  /-- Round-7 MitM midpoint for `Com(nf_key, ctx_iss, r) = y`. -/
  s7Com : KState (ZMod 2)
  /-- Round-7 MitM midpoint for `Derive(nf_key, ctx_red, show_index) = nf`. -/
  s7Derive : KState (ZMod 2)
  /-- Binary anchor-selector bits (`⌈log₂ n⌉` bits). -/
  selBits : Fin (anchorSelectorBits n) → ZMod 2

/-- Exact degree-`32` `VOLE-IHAT` redemption circuit relation (combining `Keccak800Mitm` for `Com`
and `Derive`, 16-bit `rangeCheck16` for `showIndex < maxShows`, public Anchor-Set validity, and
binary selector `constrainIndexLt` for `anchorIdx < anchors.length ≤ 2^30`). -/
structure VoleIhatRedeemCircuit {PK SK Sig : Type}
    (rc : Fin 12 → Fin 32 → Bool)
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (stmt : VoleIhatRedeemStmt PK) (wit : VoleIhatRedeemWit Sig)
    (aux : VoleIhatRedeemAux stmt.anchors.length) : Prop where
  /-- Public `u16` show-limit cap. -/
  maxShows_le : stmt.maxShows ≤ ihatMaxShows
  /-- Public Anchor-Set cardinality cap (`≤ 2^30`). -/
  anchors_le : stmt.anchors.length ≤ ihatMaxAnchors
  /-- Public non-emptiness of the Anchor Set. -/
  anchors_pos : 0 < stmt.anchors.length
  /-- Public duplicate-freedom of the Anchor Set (`IHAT.validAnchorSet`). -/
  anchors_nodup : stmt.anchors.Nodup
  /-- Witness show index fits in `u16` (`≤ 65535`). -/
  showIdx_u16 : wit.showIndex ≤ ihatMaxShows
  /-- `rangeCheck16` enforces `showIndex < maxShows` (degree `≤ 16`). -/
  showIdx_range :
    rangeCheck16 (fixedBytesToBits (natToFixedBytesLE 2 wit.showIndex))
      ((BitString.equivFin 16).symm ⟨stmt.maxShows, Nat.lt_succ_of_le maxShows_le⟩) = 0
  /-- Binary selector decodes to `wit.anchorIdx`. -/
  sel_eq : bitsToNat (anchorSelectorBits stmt.anchors.length) aux.selBits = wit.anchorIdx
  /-- Binary selector satisfies `constrainIndexLt` (handling power-of-two `n`, including `1`). -/
  sel_lt : constrainIndexLt stmt.anchors.length aux.selBits
  /-- `Com` MitM constraint. -/
  com_meet :
    meetResidual rc
      (fixedBytes100ToKState (ihatComState ⟨wit.nfKey, stmt.ctxIss, wit.r⟩)) aux.s7Com = 0
  /-- `Derive` MitM constraint. -/
  derive_meet :
    meetResidual rc
      (fixedBytes100ToKState
        (ihatDeriveState ⟨wit.nfKey, stmt.ctxRed, natToFixedBytesLE 2 wit.showIndex⟩))
      aux.s7Derive = 0
  /-- `24`-byte nullifier output match. -/
  derive_out :
    (ihatDeriveOutputEquiv (kStateToFixedBytes100 (forward5 rc aux.s7Derive))).1 = stmt.nf
  /-- Selected Anchor's signature verification on the `45`-byte `Com` output (realized in the
  concrete UOV circuit via `muxSelect` over degree-`2` UOV evaluations at degree `≤ 32`). -/
  sig_ok : ∃ hlt : wit.anchorIdx < stmt.anchors.length,
    sig.verify (stmt.anchors[wit.anchorIdx]'hlt)
      (uovTargetOutputEquiv (kStateToFixedBytes100 (forward5 rc aux.s7Com))).1 wit.sig = true

private lemma rangeCheck16_u16_iff {idx bound : ℕ} (hidx : idx ≤ ihatMaxShows)
    (hbound : bound ≤ ihatMaxShows) :
    rangeCheck16 (fixedBytesToBits (natToFixedBytesLE 2 idx))
      ((BitString.equivFin 16).symm ⟨bound, Nat.lt_succ_of_le hbound⟩) = 0 ↔ idx < bound := by
  rw [rangeCheck16_eq_zero_iff, Equiv.apply_symm_apply]
  change bitsToNat (8 * 2) (fixedBytesToBits (natToFixedBytesLE 2 idx)) < bound ↔ idx < bound
  rw [bitsToNat_fixedBytesToBits,
    fixedBytesToNatLE_natToFixedBytesLE (Nat.lt_of_le_of_lt hidx (by decide))]

/-- Exact equivalence between the degree-`32` `VOLE-IHAT` redemption circuit and
`IhatRedeemRel` at caps `(some 65535, some (2 ^ 30))`. -/
theorem voleIhatRedeemCircuit_iff {PK SK Sig IssueProof RedeemProof : Type} [DecidableEq PK]
    (rc : Fin 12 → Fin 32 → Bool)
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (stmt : VoleIhatRedeemStmt PK) (wit : VoleIhatRedeemWit Sig) :
    (∃ aux, VoleIhatRedeemCircuit rc sig stmt wit aux) ↔
      IhatRedeemRel (C := voleIhatCarriers PK SK Sig IssueProof RedeemProof)
        (some ihatMaxShows) (some ihatMaxAnchors) (kp800IhatDerive (keccakP800Perm rc))
        (voleIhatBlindCom (keccakP800Perm rc)) (fun c _ => c) sig stmt wit := by
  constructor
  · rintro ⟨aux, h⟩
    have hcom := (meetResidual_eq_zero_iff rc _ aux.s7Com).mp h.com_meet
    have hder := (meetResidual_eq_zero_iff rc _ aux.s7Derive).mp h.derive_meet
    have hne : stmt.anchors.isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos h.anchors_pos)
    obtain ⟨_, hsig⟩ := h.sig_ok
    exact
      { validAnchors := by
          simp only [IHAT.validAnchorSet, hne, Bool.not_false, h.anchors_nodup, decide_true,
            Bool.and_self]
        maxShows_cap := decide_eq_true h.maxShows_le
        maxAnchors_cap := decide_eq_true h.anchors_le
        anchorIdx_lt :=
          h.sel_eq ▸ (constrainIndexLt_iff stmt.anchors.length aux.selBits).mp h.sel_lt
        showIndex_lt := (rangeCheck16_u16_iff h.showIdx_u16 h.maxShows_le).mp h.showIdx_range
        nf_eq := by
          rw [kp800IhatDerive, kp800IhatDeriveBytes, keccakP800Perm_apply, ← hder]
          exact h.derive_out
        sig_valid := by
          simpa only [voleIhatBlindCom, kp800IhatCom, kp800IhatComOfInput, keccakP800Perm_apply,
            ← hcom] using hsig }
  · intro h
    have hms : stmt.maxShows ≤ ihatMaxShows := of_decide_eq_true h.maxShows_cap
    have hval := Bool.and_eq_true _ _ |>.mp h.validAnchors
    have hshowU16 : wit.showIndex ≤ ihatMaxShows := le_trans h.showIndex_lt.le hms
    let selBits : Fin (anchorSelectorBits stmt.anchors.length) → ZMod 2 := fun i =>
      BitString.bitVal (ZMod 2) ((BitString.equivFin _).symm
        ⟨wit.anchorIdx, lt_of_lt_of_le h.anchorIdx_lt (Nat.le_pow_clog (by decide) _)⟩ i)
    have hselEq : bitsToNat (anchorSelectorBits stmt.anchors.length) selBits = wit.anchorIdx := by
      simp only [selBits, bitsToNat_bitVal, Equiv.apply_symm_apply]
    refine ⟨⟨middle3 rc (forward4 rc (fixedBytes100ToKState
          (ihatComState ⟨wit.nfKey, stmt.ctxIss, wit.r⟩))),
        middle3 rc (forward4 rc (fixedBytes100ToKState
          (ihatDeriveState ⟨wit.nfKey, stmt.ctxRed, natToFixedBytesLE 2 wit.showIndex⟩))),
        selBits⟩,
      { maxShows_le := hms
        anchors_le := of_decide_eq_true h.maxAnchors_cap
        anchors_pos := List.length_pos_of_ne_nil fun hnil => by
          simpa only [hnil, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true] using hval.1
        anchors_nodup := of_decide_eq_true hval.2
        showIdx_u16 := hshowU16
        showIdx_range := (rangeCheck16_u16_iff hshowU16 hms).mpr h.showIndex_lt
        sel_eq := hselEq
        sel_lt := (constrainIndexLt_iff _ _).mpr (hselEq.symm ▸ h.anchorIdx_lt)
        com_meet := (meetResidual_eq_zero_iff _ _ _).mpr rfl
        derive_meet := (meetResidual_eq_zero_iff _ _ _).mpr rfl
        derive_out := by
          simpa only [kp800IhatDerive, kp800IhatDeriveBytes, keccakP800Perm_apply] using h.nf_eq
        sig_ok := ⟨h.anchorIdx_lt, by
          simpa only [voleIhatBlindCom, kp800IhatCom, kp800IhatComOfInput, keccakP800Perm_apply]
            using h.sig_valid⟩ }⟩

/-- For every Anchor Set of size `n ≤ 2^30`, binary-muxing degree-`2` UOV polynomials stays within
the QuickSilver degree budget `32`. -/
theorem voleIhat_mux_uov_degree_le_32 {n : ℕ} (hn : n ≤ ihatMaxAnchors) :
    anchorSelectorBits n + 2 ≤ 32 := by
  have hclog : Nat.clog 2 n ≤ 30 := (Nat.clog_le_iff_le_pow (by decide)).mpr hn
  exact Nat.add_le_add_right hclog 2

/-- Concrete `VOLE-IHAT` `FAEST-EM-128f` proof sizes (issue `132 B → 6429 B`, redeem at `n = 64`
`354 B → 10203 B`). -/
theorem voleIhat_wireSizes :
    (VoleithWireLayout.mk 132 32 true).em128fProofBytes = 6429 ∧
    (VoleithWireLayout.mk (353 + anchorSelectorBytes 64) 32 true).em128fProofBytes = 10203 := by
  decide

/-! ### Correctness (bounded-wire), cap-boundary witness, and nullifier determinism -/

/-- Issuance-phase correctness of `voleIhatScheme` for any correct `sig` and complete `issueSys`. -/
theorem voleIhatScheme_issueCorrect {PK SK Sig IssueProof RedeemProof : Type} [DecidableEq PK]
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (hIss : issueSys.Complete)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hIssRel) (hRedRel) :
    (voleIhatScheme π sig issueSys redeemSys hIssRel hRedRel).IssueCorrect :=
  commitProveIHAT_issueCorrect (voleIhatConfig π sig issueSys redeemSys hIssRel hRedRel) hSig hIss

/-- Bounded-wire redemption correctness for `maxShows ≤ 65535` and `anchors.length ≤ 2^30`. -/
theorem voleIhatScheme_redeemCorrect_withinCaps
    {PK SK Sig IssueProof RedeemProof : Type} [DecidableEq PK]
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hRed : redeemSys.Complete) (hIssRel) (hRedRel)
    {kp : IHAT.KeyPair PK SK} {ctxIss : FixedBytes 16}
    {tok : IhatToken (FixedBytes 16) (FixedBytes 16) Sig}
    {params : IHAT.RedeemParams (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof))}
    {showIndex : ℕ}
    (hiss : (voleIhatScheme π sig issueSys redeemSys hIssRel hRedRel).HonestIssue kp ctxIss tok)
    (hval : params.Valid kp.pk ctxIss showIndex)
    (hShows : params.maxShows ≤ ihatMaxShows)
    (hAnchors : params.anchors.length ≤ ihatMaxAnchors) :
    ∀ rreq? ∈ (ProbComp.eval
        ((voleIhatScheme π sig issueSys redeemSys hIssRel hRedRel).redeemReq
          tok params showIndex)).support,
      ∃ rreq, rreq? = some rreq ∧
        (voleIhatScheme π sig issueSys redeemSys hIssRel hRedRel).verifyRedeem params rreq =
          some (kp800IhatDerive π tok.nfKey params.ctxRed showIndex) :=
  commitProveIHAT_redeemCorrect_withinCaps
    (voleIhatConfig π sig issueSys redeemSys hIssRel hRedRel) hRed hiss hval (by
      simp only [IhatConfig.withinCaps, voleIhatConfig, withinCap, hShows, hAnchors, decide_true,
        Bool.and_self])

/-- Wire-cap boundary witness: because `maxShows` is encoded as `u16` (`≤ 65535`),
`voleIhatScheme` rejects `params.maxShows = 65536` and therefore does not satisfy unbounded
`IHAT.Scheme.RedeemCorrect` (honest scope separation vs.
`voleIhatScheme_redeemCorrect_withinCaps`). -/
theorem voleIhatScheme_not_unbounded_redeemCorrect
    {PK SK Sig IssueProof RedeemProof : Type} [DecidableEq PK]
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (hIss : issueSys.Complete)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hIssRel) (hRedRel) :
    ¬ (voleIhatScheme π sig issueSys redeemSys hIssRel hRedRel).RedeemCorrect := by
  intro hRC
  let S := voleIhatScheme π sig issueSys redeemSys hIssRel hRedRel
  have hIssCorr := voleIhatScheme_issueCorrect π sig hSig issueSys hIss redeemSys hIssRel hRedRel
  obtain ⟨kp, hkp⟩ := PMF.support_nonempty (ProbComp.eval S.keyGen)
  obtain ⟨⟨pend, req⟩, hreq⟩ := PMF.support_nonempty (ProbComp.eval (S.issueReq (zeroBytes 16)))
  obtain ⟨resp?, hresp?⟩ :=
    PMF.support_nonempty (ProbComp.eval (S.issueResp kp.sk req (zeroBytes 16)))
  obtain ⟨resp, rfl⟩ := hIssCorr.issueResp_isSome hkp hreq hresp?
  obtain ⟨tok, hfin⟩ := hIssCorr.finalizeIssue_isSome hkp hreq hresp?
  have hiss : S.HonestIssue kp (zeroBytes 16) tok := ⟨hkp, hreq, hresp?, hfin⟩
  let params : IHAT.RedeemParams (ihatTypes (voleIhatCarriers PK SK Sig IssueProof RedeemProof)) :=
    ⟨[kp.pk], zeroBytes 16, zeroBytes 16, zeroBytes 32, ihatMaxShows + 1⟩
  have hval : params.Valid kp.pk (zeroBytes 16) 0 :=
    { validAnchors := by
        simp only [params, IHAT.validAnchorSet, List.isEmpty_cons, Bool.not_false,
          List.nodup_singleton, decide_true, Bool.and_self]
      issuer_mem := List.mem_singleton_self kp.pk
      ctxIss_eq := rfl
      showIndex_lt := Nat.zero_lt_succ ihatMaxShows }
  have hnone : none ∈ (ProbComp.eval (S.redeemReq tok params 0)).support := by
    change none ∈ (ProbComp.eval ((commitProveIHAT _).redeemReq tok params 0)).support
    simp only [commitProveIHAT, IhatConfig.withinCaps, voleIhatConfig, withinCap, params,
      show ¬ (ihatMaxShows + 1 ≤ ihatMaxShows) by decide, decide_false, Bool.false_and,
      Bool.and_false, Bool.not_false, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff]
  obtain ⟨_, hcontra⟩ := hRC.redeemReq_isSome hiss hval hnone
  exact nomatch hcontra

/-- Unconditional nullifier determinism for `VOLE-IHAT`. -/
theorem voleIhatScheme_nullifierDeterministic
    {PK SK Sig IssueProof RedeemProof : Type} [DecidableEq PK]
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hIssRel) (hRedRel) :
    (voleIhatScheme π sig issueSys redeemSys hIssRel hRedRel).NullifierDeterministic :=
  commitProveIHAT_nullifierDeterministic (voleIhatConfig π sig issueSys redeemSys hIssRel hRedRel)

end Cslib.Crypto.AnonymousToken.VoleIhatD32
