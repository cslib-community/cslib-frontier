/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.Scheme
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.Common

/-!
# Shared ACT Game Records and Combined Secret-Opening ZK Interface

Shared auxiliary types and the combined issuance-and-spend `SecretOpeningZK` interface used by
concrete security reductions (`Conservation`, `ChallengeBinding`, `ChallengeBindingNoReissue`,
`Unlinkability`) for `Cslib.Crypto.AnonymousToken.MintPresent.commitProveACT`.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.ActTagPair`: full `(c, attr)` input pair to `mint.tag`
  for tag-collision games.
* `Cslib.Crypto.AnonymousToken.MintPresent.ActZKStmt`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActZKWit`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActZKProof`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActSpendAux`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActZKAux`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actCombinedSys`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actMkWit`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActZKSpec`: combined issuance-and-spend
  `SecretOpeningZK` interface sharing opaque commitment opening handles.
* `Cslib.Crypto.AnonymousToken.MintPresent.ActSimToken`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ActSimPending`: opening-free simulated token and
  pending-spend records shared across challenge-binding and unlinkability hybrids.

## References

* [T. Zhang, C. Patton, and S. Schlesinger, *VOLE-ACT*][VOLEACT2026].
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026].
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

/-- Full input pair `(c, attr)` to `mint.tag`, used by tag-collision experiments. -/
structure ActTagPair (Com Context : Type) where
  /-- Token commitment. -/
  c : Com
  /-- Public tag attribute `(isInit, delta, ctxIss)`. -/
  attr : ActTagAttr Context
  deriving DecidableEq

/-! ### Combined Secret-Opening ZK interface for ACT -/

section CombinedZK

variable {C : ActCarriers}

/-- Combined issuance-or-spend statement type for ACT `SecretOpeningZK`. -/
abbrev ActZKStmt (C : ActCarriers) : Type :=
  ActIssueStmt C.Context C.Com ⊕ ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com

/-- Combined issuance-or-spend witness type for ACT `SecretOpeningZK`. -/
abbrev ActZKWit (C : ActCarriers) : Type :=
  ActIssueWit C.NfSecret C.Opening ⊕ ActSpendWit C.NfSecret C.Opening C.Com C.Sig

/-- Combined issuance-or-spend proof type for ACT `SecretOpeningZK`. -/
abbrev ActZKProof (C : ActCarriers) : Type := C.IssueProof ⊕ C.SpendProof

/-- Non-opening auxiliary witness data supplied to the ACT `SecretOpeningZK` oracle on a spend. -/
structure ActSpendAux (C : ActCarriers) where
  /-- Tag-bound credit delta `x` of the spent token. -/
  x : ℕ
  /-- Initial-token flag `isInit` of the spent token. -/
  isInit : Bool
  /-- Commitment `c` of the spent token. -/
  c : C.Com
  /-- Issuer signature `s` of the spent token. -/
  s : C.Sig

/-- Auxiliary witness for `actMkWit`: `Unit` for issuance, `ActSpendAux` for spend. -/
abbrev ActZKAux (C : ActCarriers) : Type := Unit ⊕ ActSpendAux C

/-- Combined issuance + spend `PresentationSystem` sharing opaque opening handles `cid`. -/
@[expose] def actCombinedSys (cfg : ActConfig C) :
    PresentationSystem (ActZKStmt C) (ActZKWit C) (ActZKProof C) :=
  cfg.mint.issueProof.sum cfg.spendSys

/-- Witness assembler for ACT `SecretOpeningZK`:
* issuance uses 1 handle `[cid]` → `ActIssueWit ⟨m.nfSec, r⟩`;
* spend uses 2 handles `[oldCid, newCid]` → `ActSpendWit` without ever exposing `r` or `rNext`. -/
@[expose] def actMkWit :
    List (ActComMsg C.NfSecret C.Context × C.Opening) → ActZKAux C → Option (ActZKWit C)
  | [(m, r)], .inl () => some (.inl ⟨m.nfSec, r⟩)
  | [(mOld, rOld), (mNew, rNew)], .inr aux =>
    some (.inr ⟨mOld.nfSec, mOld.credit, rOld, aux.x, aux.isInit, aux.c, aux.s,
      mNew.nfSec, mNew.credit, rNew⟩)
  | _, _ => none

/-- Oracle reply spec for ACT `SecretOpeningZK` distinguishers. -/
abbrev ActZKSpec (C : ActCarriers) :=
  secretOpeningZKReply (ActComMsg C.NfSecret C.Context) C.Com
    (ActZKStmt C) (ActZKAux C) (ActZKProof C)

/-- Opening-free honest token metadata shared by ACT challenge-binding and unlinkability hybrids. -/
structure ActSimToken (C : ActCarriers) where
  /-- Opaque commitment handle `cid` (used in the ZK hop; `0` once simulated). -/
  cid : ℕ
  /-- Issuance context. -/
  ctxIss : C.Context
  /-- Secret nullifier seed (or pre-derived `nf` in the OWF inverter). -/
  nfSec : C.NfSecret
  /-- Committed credit `t`. -/
  t : ℕ
  /-- Tag-bound delta `x`. -/
  x : ℕ
  /-- Initial-token flag. -/
  isInit : Bool
  /-- Public commitment `c`. -/
  c : C.Com
  /-- Issuer signature `s`. -/
  s : C.Sig

/-- Opening-free honest pending spend metadata shared by ACT challenge-binding and unlinkability
hybrids. -/
structure ActSimPending (C : ActCarriers) where
  /-- Opaque commitment handle for `cNext`. -/
  cidNext : ℕ
  /-- Issuance context. -/
  ctxIss : C.Context
  /-- Next secret nullifier seed. -/
  nfSecNext : C.NfSecret
  /-- Remaining credit `tNext`. -/
  tNext : ℕ
  /-- Change commitment `cNext`. -/
  cNext : C.Com

end CombinedZK

/-! ### Non-vacuity witness -/

private example :
    let C : ActCarriers :=
      { PK := Unit, SK := Unit, Context := Bool, Challenge := ℕ, NfSecret := ℕ, Nullifier := ℕ,
        Com := ActComMsg ℕ Bool, Opening := Unit, Target := ActTagPair (ActComMsg ℕ Bool) Bool,
        Sig := Unit, IssueProof := Unit, SpendProof := Unit }
    let c₀ : ActComMsg ℕ Bool := ⟨1, true, 0⟩
    actMkWit (C := C) [(c₀, ())] (.inl ()) = some (.inl ⟨1, ()⟩) ∧
    actMkWit (C := C) [] (.inl ()) = none :=
  ⟨rfl, rfl⟩

end Cslib.Crypto.AnonymousToken.MintPresent
