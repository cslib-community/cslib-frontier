/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.Defs
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Run

/-!
# Oracle-Level Subroutines for Salted Sanitizable Signatures

Defines the `ProbOracleComp` subroutines implementing `Verify`, `Sign`, `Sanit`, and `Judge`
against the salted random oracle `Salt x SanitRoQuery -> R`, together with pure-table run
equivalences for `Verify` and `Judge` and query bounds for all four subroutines.
-/

namespace Cslib.Crypto.AIROM.SaltedSanitizableSig

open Cslib.ProbOracleComp
open scoped Probability

section OracleSubroutines

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R : Type}

/-- Oracle-level signature verification returning `(chDigest, verified)` using only forward maps
`fwdSig` and `fwdSan` (makes `2` RO queries). -/
@[expose] public noncomputable def saltedSanitVerifyOracle [Add R] [DecidableEq Salt]
    [DecidableEq R] (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (m : SanitMsg FixMsg MutMsg)
    (sig : SanitSig Salt R) :
    ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) (R × Bool) := do
  let c ← ProbOracleComp.query (a, .cham (sigChamInput m sig))
  let h := c + fwdSan pkSan sig.rand
  let y ← ProbOracleComp.query (a, .sig pkSan m.fixed sig.tagCom h)
  return (h, decide (sig.salt = a ∧ fwdSig pkSig sig.fdhPreimage = y))

/-- Oracle-level signing subroutine sampling uniform `x <- Nonce` and `r <- R` and making `4` RO
queries (`.com`, `.tag`, `.cham`, `.sig`), returning `(sig, logEntry)`. -/
@[expose] public noncomputable def saltedSanitSignOracle [AddCommGroup R] [Fintype Nonce]
    [Nonempty Nonce] [Fintype R] (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (m : SanitMsg FixMsg MutMsg) :
    ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
      (SanitSig Salt R × SanitLogEntry SanPK FixMsg MutMsg Nonce R) := do
  let x ← ProbOracleComp.sample ($ᵗ Nonce)
  let r ← ProbOracleComp.sample ($ᵗ R)
  let tagCom ← ProbOracleComp.query (a, .com x)
  let tag ← ProbOracleComp.query (a, .tag x m.fixed m.mutable)
  let c ← ProbOracleComp.query (a, .cham ⟨m.fixed, tagCom, m.mutable, tag⟩)
  let h := c + fSan pkSan r
  let y ← ProbOracleComp.query (a, .sig pkSan m.fixed tagCom h)
  let pre := (fSig pkSig).symm y
  return (⟨a, tagCom, tag, r, pre⟩, ⟨pkSan, m, x, tagCom, tag, r, h⟩)

/-- Oracle-level sanitization subroutine: verifies `(m, sig)`, samples uniform `t' <- R`, queries
the new chameleon RO point, and adapts `r'` via `(fSan pkSan).symm` (makes at most `3` RO queries).
-/
@[expose] public noncomputable def saltedSanitSanitOracle [AddCommGroup R] [Fintype R]
    [DecidableEq Salt] [DecidableEq R] (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (m : SanitMsg FixMsg MutMsg)
    (sig : SanitSig Salt R) (mMut' : MutMsg) :
    ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
      (Option (SanitSig Salt R)) := do
  let (h, ver) ← saltedSanitVerifyOracle (fun pk => fSig pk) (fun pk => fSan pk)
    pkSig pkSan a m sig
  if ver then
    let t' ← ProbOracleComp.sample ($ᵗ R)
    let c' ← ProbOracleComp.query (a, .cham ⟨m.fixed, sig.tagCom, mMut', t'⟩)
    let r' := (fSan pkSan).symm (h - c')
    return some ⟨a, sig.tagCom, t', r', sig.fdhPreimage⟩
  else
    return none

/-- Oracle-level `Judge` check given already-computed `(h1, ver)` from `saltedSanitVerifyOracle`
(makes at most `4` RO queries). -/
@[expose] public noncomputable def saltedSanitJudgeGivenVerOracle [Add R] [DecidableEq MutMsg]
    [DecidableEq R] (fwdSan : SanPK → R → R) (pkSan : SanPK) (a : Salt)
    (m : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R) (h1 : R) (ver : Bool)
    (proof : Option (SanitProof MutMsg Nonce R)) :
    ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
      AccountabilityVerdict :=
  match proof with
  | none => pure .signer
  | some p => do
    let c0 ← ProbOracleComp.query (a, .cham ⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩)
    let h0 := c0 + fwdSan pkSan p.origRand
    let tc ← ProbOracleComp.query (a, .com p.nonce)
    let t0 ← ProbOracleComp.query (a, .tag p.nonce m.fixed p.origMutable)
    let t1 ← ProbOracleComp.query (a, .tag p.nonce m.fixed m.mutable)
    if ver && decide ((p.origMutable, p.origTag) ≠ (m.mutable, sig.tag) ∧
        h0 = h1 ∧ tc = sig.tagCom ∧ t0 = p.origTag ∧ t1 ≠ sig.tag) then
      return .sanitizer
    else
      return .signer

/-- Running `saltedSanitVerifyOracle` against a pure oracle table `H` returns `(chDigest, verify)`.
-/
public theorem run_saltedSanitVerifyOracle [Add R] [DecidableEq Salt] [DecidableEq R]
    (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (m : SanitMsg FixMsg MutMsg)
    (sig : SanitSig Salt R) :
    (saltedSanitVerifyOracle fwdSig fwdSan pkSig pkSan a m sig).run (fun q => pure (H q)) =
      pure (H (a, .cham (sigChamInput m sig)) + fwdSan pkSan sig.rand,
        saltedSanitVerify fwdSig fwdSan H pkSig pkSan a m sig) := by
  simp [saltedSanitVerifyOracle, saltedSanitVerify]

/-- Running `saltedSanitVerifyOracle` followed by `saltedSanitJudgeGivenVerOracle` against a pure
oracle table `H` agrees with `saltedSanitJudge`. -/
public theorem run_saltedSanitJudgeOracle [Add R] [DecidableEq Salt] [DecidableEq MutMsg]
    [DecidableEq R] (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (m : SanitMsg FixMsg MutMsg)
    (sig : SanitSig Salt R) (proof : Option (SanitProof MutMsg Nonce R)) :
    (do
      let (h1, ver) ← saltedSanitVerifyOracle fwdSig fwdSan pkSig pkSan a m sig
      saltedSanitJudgeGivenVerOracle fwdSan pkSan a m sig h1 ver proof).run
      (fun q => pure (H q)) =
      pure (saltedSanitJudge fwdSig fwdSan H pkSig pkSan a m sig proof) := by
  cases proof with
  | none => simp [saltedSanitVerifyOracle, saltedSanitJudgeGivenVerOracle, saltedSanitJudge]
  | some p =>
    simp only [saltedSanitVerifyOracle, saltedSanitJudgeGivenVerOracle, saltedSanitJudge,
      run_bind, run_query, run_pure, pure_bind]
    have hcond :
        (decide (sig.salt = a ∧ fwdSig pkSig sig.fdhPreimage =
          H (a, .sig pkSan m.fixed sig.tagCom
            (H (a, .cham (sigChamInput m sig)) + fwdSan pkSan sig.rand))) &&
          decide ((p.origMutable, p.origTag) ≠ (m.mutable, sig.tag) ∧
            H (a, .cham ⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩) + fwdSan pkSan p.origRand =
              H (a, .cham (sigChamInput m sig)) + fwdSan pkSan sig.rand ∧
            H (a, .com p.nonce) = sig.tagCom ∧
            H (a, .tag p.nonce m.fixed p.origMutable) = p.origTag ∧
            H (a, .tag p.nonce m.fixed m.mutable) ≠ sig.tag)) =
        (saltedSanitVerify fwdSig fwdSan H pkSig pkSan a m sig &&
          decide ((p.origMutable, p.origTag) ≠ (m.mutable, sig.tag) ∧
            H (a, .cham ⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩) + fwdSan pkSan p.origRand =
              H (a, .cham (sigChamInput m sig)) + fwdSan pkSan sig.rand ∧
            H (a, .com p.nonce) = sig.tagCom ∧
            H (a, .tag p.nonce m.fixed p.origMutable) = p.origTag ∧
            H (a, .tag p.nonce m.fixed m.mutable) ≠ sig.tag)) := rfl
    rw [hcond]
    split_ifs <;> rfl

/-- Query bound `2` for `saltedSanitVerifyOracle`. -/
public theorem isQueryBounded_saltedSanitVerifyOracle [Add R] [DecidableEq Salt] [DecidableEq R]
    (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (m : SanitMsg FixMsg MutMsg)
    (sig : SanitSig Salt R) :
    (saltedSanitVerifyOracle (Nonce := Nonce) fwdSig fwdSan pkSig pkSan a m sig).IsQueryBounded
      2 := by
  unfold saltedSanitVerifyOracle
  exact (IsQueryBounded.query _).bind fun _ => (IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Query bound `4` for `saltedSanitSignOracle`. -/
public theorem isQueryBounded_saltedSanitSignOracle [AddCommGroup R] [Fintype Nonce]
    [Nonempty Nonce] [Fintype R] (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (m : SanitMsg FixMsg MutMsg) :
    (saltedSanitSignOracle (Nonce := Nonce) fSig fSan pkSig pkSan a m).IsQueryBounded 4 := by
  unfold saltedSanitSignOracle
  simpa using (IsQueryBounded.sample ($ᵗ Nonce)).bind fun _ =>
    (IsQueryBounded.sample ($ᵗ R)).bind fun _ =>
      (IsQueryBounded.query _).bind fun _ =>
        (IsQueryBounded.query _).bind fun _ =>
          (IsQueryBounded.query _).bind fun _ =>
            (IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Query bound `3` for `saltedSanitSanitOracle`. -/
public theorem isQueryBounded_saltedSanitSanitOracle [AddCommGroup R] [Fintype R]
    [DecidableEq Salt] [DecidableEq R] (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt) (m : SanitMsg FixMsg MutMsg)
    (sig : SanitSig Salt R) (mMut' : MutMsg) :
    (saltedSanitSanitOracle (Nonce := Nonce) fSig fSan pkSig pkSan a m sig mMut').IsQueryBounded
      3 := by
  unfold saltedSanitSanitOracle
  refine ((isQueryBounded_saltedSanitVerifyOracle (Nonce := Nonce) _ _ pkSig pkSan a m sig).bind
    (m := 1) fun (h, ver) => ?_).mono (by omega)
  cases ver with
  | false => exact .pure none 1
  | true =>
    simpa using (IsQueryBounded.sample ($ᵗ R)).bind fun _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Query bound `4` for `saltedSanitJudgeGivenVerOracle`. -/
public theorem isQueryBounded_saltedSanitJudgeGivenVerOracle [Add R] [DecidableEq MutMsg]
    [DecidableEq R] (fwdSan : SanPK → R → R) (pkSan : SanPK) (a : Salt)
    (m : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R) (h1 : R) (ver : Bool)
    (proof : Option (SanitProof MutMsg Nonce R)) :
    (saltedSanitJudgeGivenVerOracle fwdSan pkSan a m sig h1 ver proof).IsQueryBounded 4 := by
  unfold saltedSanitJudgeGivenVerOracle
  cases proof with
  | none => exact .pure _ 4
  | some p =>
    exact (IsQueryBounded.query _).bind (m := 3) fun _ =>
      (IsQueryBounded.query _).bind (m := 2) fun _ =>
        (IsQueryBounded.query _).bind (m := 1) fun _ =>
          (IsQueryBounded.query _).bind (m := 0) fun _ => by
            split_ifs <;> exact .pure _ 0

end OracleSubroutines

end Cslib.Crypto.AIROM.SaltedSanitizableSig
