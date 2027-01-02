/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.Games
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity

/-!
# Trapdoor-Free Target-Inversion Games for Salted Sanitizable Signatures

Defines the two trapdoor-free Bellare-Rogaway target-inversion games used as conditional reduction
targets by Immutability, Sanitizer-Accountability, and Signer-Accountability, proves exact
`1 / |R|` constant-adversary sanity theorems witnessing that neither game is vacuous or trivial,
and provides the shared `BF-ROM` → `AI-ROM` → `Negligible` target-inversion lift helpers:

* `Cslib.Crypto.AIROM.SaltedSanitizableSig.sanitSignTargetInvertGame`: embeds `sanitSignToFdh`
  using only forward maps `fwdSig` and `fwdSan` (no inverses); shared by Immutability and
  Sanitizer-Accountability.
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.sigAccTargetInvertGame`: embeds lazy trapdoor-free
  `Sanit` programming (`sigAccProgLoop` via `ProbOracleComp.simulateState`) and `sigAccProgToFdh`
  using only forward maps `fwdSig` and `fwdSan`; used by Signer-Accountability.
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_targetInvert_le`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_targetInvert_le_two`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_targetInvert_zero_le`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.negligible_airom_targetInvert_of_le`: shared concrete,
  pure-ROM, and asymptotic `Negligible` lifts consumed by `Immutability`,
  `SanitizerAccountability`, and `SignerAccountability`.
-/

namespace Cslib.Crypto.AIROM.SaltedSanitizableSig

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open scoped NNReal Probability

section TargetGames

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type}

/-- Carried state between FDH rounds for `sanitSignToFdh`. -/
public structure SanitSignFdhState (Salt R State : Type) where
  /-- Malicious sanitizer's private state. -/
  advState : State
  /-- Signer nonce commitment `H (a, .com x)`. -/
  tagCom : R
  /-- Signer accountability tag `H (a, .tag x m.fixed m.mutable)`. -/
  tag : R
  /-- Chameleon randomness `r`. -/
  rand : R
  /-- Public salt `a`. -/
  salt : Salt

/-- Trapdoor-free adapter converting a malicious-sanitizer adversary `B` into a `SaltedFDH`
adversary against the signer's permutation `fSig`, using only the forward sanitizer map `fwdSan`.
-/
@[expose] public noncomputable def sanitSignToFdh [AddCommGroup R] [Fintype Nonce] [Nonempty Nonce]
    [Fintype R] (fwdSan : SanPK → R → R)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (c : SaltedFdhChallenge SigPK Salt R (SanitSignFdhState Salt R State)) :
    ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
      (SaltedFdhQuery (SanitRoQuery SanPK FixMsg MutMsg Nonce R) Salt R
        (SanitSignFdhState Salt R State)) :=
  let st : Option (State × SanitSig Salt R) :=
    c.reply.map fun (fs, fdhSig) =>
      (fs.advState, ⟨fs.salt, fs.tagCom, fs.tag, fs.rand, fdhSig.preimage⟩)
  B ⟨c.pk, c.salt, st⟩ >>= fun
    | .forge pkSan m sig => do
      let ch ← ProbOracleComp.query (c.salt, .cham (sigChamInput m sig))
      let h := ch + fwdSan pkSan sig.rand
      return .forge (.sig pkSan m.fixed sig.tagCom h) ⟨sig.salt, sig.fdhPreimage⟩
    | .sign pkSan m st' => do
      let x ← ProbOracleComp.sample ($ᵗ Nonce)
      let r ← ProbOracleComp.sample ($ᵗ R)
      let tagCom ← ProbOracleComp.query (c.salt, .com x)
      let tag ← ProbOracleComp.query (c.salt, .tag x m.fixed m.mutable)
      let ch ← ProbOracleComp.query (c.salt, .cham ⟨m.fixed, tagCom, m.mutable, tag⟩)
      let h := ch + fwdSan pkSan r
      return .sign (.sig pkSan m.fixed tagCom h) ⟨st', tagCom, tag, r, c.salt⟩

/-- Trapdoor-free Bellare-Rogaway signer-key target-inversion game (shared by Immutability and
Sanitizer-Accountability). Uses only forward maps `fwdSig` and `fwdSan` (no inverses); returns
`PMF.pure false` when `T = 0`. -/
@[expose] public noncomputable def sanitSignTargetInvertGame [AddCommGroup R]
    [Fintype SigPK] [Nonempty SigPK] [Fintype SanPK] [DecidableEq SanPK]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]
    {P : ℕ} (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R) (q T : ℕ)
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) : Game :=
  if 0 < T then
    saltedFdhTargetInvertGame fwdSig q (4 * T) O (sanitSignToFdh fwdSan B)
  else
    PMF.pure false

/-- When `T = 0`, `sanitSignTargetInvertGame` returns `PMF.pure false`. -/
@[simp] public theorem sanitSignTargetInvertGame_zero_queries [AddCommGroup R]
    [Fintype SigPK] [Nonempty SigPK] [Fintype SanPK] [DecidableEq SanPK]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]
    {P : ℕ} (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R) (q : ℕ)
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    sanitSignTargetInvertGame fwdSig fwdSan q 0 O B = PMF.pure false := by
  simp [sanitSignTargetInvertGame]

/-- State for lazy trapdoor-free `Sanit` programming in Signer-Accountability: records seen
chameleon inputs and programmed `(u_out, val)` bindings. -/
public structure SigAccProgState (FixMsg MutMsg R : Type) where
  /-- All salt-`a` chameleon inputs observed so far. -/
  seen : List (ChamInput FixMsg MutMsg R)
  /-- Programmed `(u_out, h_in - fwdSan pkSan r')` entries created by `Sanit`. -/
  prog : List (ChamInput FixMsg MutMsg R × R)

/-- Lookup helper on the programmed chameleon table. -/
@[expose] public def lookupProg [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq R]
    (u : ChamInput FixMsg MutMsg R) : List (ChamInput FixMsg MutMsg R × R) → Option R
  | [] => none
  | (u', v) :: rest => if u = u' then some v else lookupProg u rest

/-- Stateful outer-RO handler for `ProbOracleComp.simulateState`: serves programmed `.cham` points
on salt `a` from `st.prog` (0 outer RO queries) and forwards all other queries to the outer RO
(1 outer RO query), recording fresh salt-`a` `.cham` queries in `st.seen`. -/
@[expose] public def sigAccProgHandler [DecidableEq Salt] [DecidableEq FixMsg]
    [DecidableEq MutMsg] [DecidableEq R] (a : Salt) :
    (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) →
      StateT (SigAccProgState FixMsg MutMsg R)
        (ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)) R
  | (a', .cham u), st =>
    if a' = a then
      match lookupProg u st.prog with
      | some v => pure (v, st)
      | none => ProbOracleComp.query (a, .cham u) >>= fun v =>
          pure (v, ⟨if u ∈ st.seen then st.seen else u :: st.seen, st.prog⟩)
    else
      ProbOracleComp.query (a', .cham u) >>= fun v => pure (v, st)
  | q, st => ProbOracleComp.query q >>= fun v => pure (v, st)

/-- Result of running `sigAccProgLoop` before the final FDH collision extraction. -/
public structure SigAccProgResult (FixMsg MutMsg R : Type) where
  /-- Proof chameleon input `u0`. -/
  u0 : ChamInput FixMsg MutMsg R
  /-- Forgery chameleon input `u1`. -/
  u1 : ChamInput FixMsg MutMsg R
  /-- Proof randomness `r0`. -/
  r0 : R
  /-- Forgery randomness `r1`. -/
  r1 : R

/-- Trapdoor-free programmed `Sanit` loop running inside `ProbOracleComp` using
`ProbOracleComp.simulateState (sigAccProgHandler a)`. Uses only forward maps `fwdSig` and `fwdSan`
and returns `some { u0, u1, r0, r1 }` whenever `B` outputs a framing attempt with `u0 != u1` and
neither `u0` nor `u1` programmed by `Sanit`. -/
@[expose] public noncomputable def sigAccProgLoop [AddCommGroup R] [Fintype R]
    [DecidableEq Salt] [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq R]
    (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R) (pkSan : SanPK) (a : Salt)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ℕ → Option (State × Option (SanitSig Salt R)) → SigAccProgState FixMsg MutMsg R →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
        (Option (SigAccProgResult FixMsg MutMsg R))
  | rem, st, pst => do
    let (resp, pst') ← (ProbOracleComp.simulateState (sigAccProgHandler a)
      (B ⟨pkSan, a, st⟩)).run pst
    match resp with
    | .frame _ m sig proof =>
      match proof with
      | none => return none
      | some p =>
        let u0 : ChamInput FixMsg MutMsg R := ⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩
        let u1 : ChamInput FixMsg MutMsg R := sigChamInput m sig
        if u0 ≠ u1 ∧ (lookupProg u0 pst'.prog).isNone ∧ (lookupProg u1 pst'.prog).isNone then
          return some ⟨u0, u1, p.origRand, sig.rand⟩
        else
          return none
    | .sanit pkSig m sig mMut' st' =>
      match rem with
      | 0 => return none
      | rem' + 1 =>
        let ((h, ver), pst'') ← (ProbOracleComp.simulateState (sigAccProgHandler a)
          (saltedSanitVerifyOracle fwdSig fwdSan pkSig pkSan a m sig)).run pst'
        if ver then
          let t' ← ProbOracleComp.sample ($ᵗ R)
          let r' ← ProbOracleComp.sample ($ᵗ R)
          let uOut : ChamInput FixMsg MutMsg R := ⟨m.fixed, sig.tagCom, mMut', t'⟩
          if uOut ∈ pst''.seen then
            return none
          else
            let pst''' : SigAccProgState FixMsg MutMsg R :=
              ⟨uOut :: pst''.seen, (uOut, h - fwdSan pkSan r') :: pst''.prog⟩
            sigAccProgLoop fwdSig fwdSan pkSan a B rem'
              (some (st', some ⟨a, sig.tagCom, t', r', sig.fdhPreimage⟩)) pst'''
        else
          sigAccProgLoop fwdSig fwdSan pkSan a B rem' (some (st', none)) pst''

/-- Trapdoor-free 1-signing-query `SaltedFDH` adapter against the sanitizer's homomorphic
permutation `fSan`, extracting `(fSan pkSan).symm (H (a, .cham u1))` from any non-programmed
chameleon collision returned by `sigAccProgLoop`. -/
@[expose] public noncomputable def sigAccProgToFdh [AddCommGroup R] [Fintype R] [Nonempty Nonce]
    [DecidableEq Salt] [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq R]
    (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R) (q : ℕ)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (c : SaltedFdhChallenge SanPK Salt R (Option (SigAccProgResult FixMsg MutMsg R))) :
    ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
      (SaltedFdhQuery (SanitRoQuery SanPK FixMsg MutMsg Nonce R) Salt R
        (Option (SigAccProgResult FixMsg MutMsg R))) :=
  match c.reply with
  | some (some res, fdhSig) =>
    pure (.forge (.cham res.u1) ⟨c.salt, fdhSig.preimage + res.r0 - res.r1⟩)
  | some (none, _) =>
    pure (.forge (.com (Classical.arbitrary Nonce)) ⟨c.salt, 0⟩)
  | none => do
    let out ← sigAccProgLoop fwdSig fwdSan c.pk c.salt B q none ⟨[], []⟩
    match out with
    | none => return .sign (.com (Classical.arbitrary Nonce)) none
    | some res => return .sign (.cham res.u0) (some res)

/-- Trapdoor-free Bellare-Rogaway sanitizer-key target-inversion game for Signer-Accountability.
Uses only forward maps `fwdSig` and `fwdSan` (no inverses); automatically returns `PMF.pure false`
when `q = 0` and `T = 0`. -/
@[expose] public noncomputable def sigAccTargetInvertGame [AddCommGroup R]
    [Fintype SanPK] [Nonempty SanPK] [DecidableEq SanPK]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype FixMsg] [DecidableEq FixMsg]
    [Fintype MutMsg] [DecidableEq MutMsg]
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]
    {P : ℕ} (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R) (q T : ℕ)
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) : Game :=
  saltedFdhTargetInvertGame fwdSan 1 ((q + 1) * T + 2 * q) O (sigAccProgToFdh fwdSig fwdSan q B)

/-- When `q = 0` and `T = 0`, `sigAccTargetInvertGame` returns `PMF.pure false`. -/
@[simp] public theorem sigAccTargetInvertGame_zero_queries [AddCommGroup R]
    [Fintype SanPK] [Nonempty SanPK] [DecidableEq SanPK]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype FixMsg] [DecidableEq FixMsg]
    [Fintype MutMsg] [DecidableEq MutMsg]
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]
    {P : ℕ} (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R)
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    sigAccTargetInvertGame fwdSig fwdSan 0 0 O B = PMF.pure false := by
  simp [sigAccTargetInvertGame]

private theorem uniform_decide_eq_inv [Fintype R] [Nonempty R] [DecidableEq R] (x : R) :
    ((PMF.uniformOfFintype R).bind fun y => PMF.pure (decide (x = y))) true =
      (Fintype.card R : ENNReal)⁻¹ := by
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single x]
  · simp [PMF.uniformOfFintype_apply]
  · intro y _ hne
    simp [Ne.symm hne]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- Trapdoor-free sanity witness for `sanitSignTargetInvertGame`: a constant adversary outputting a
fixed forgery `(pkSan0, m0, sig0)` succeeds with exact probability `1 / |R|` (never `1`). -/
public theorem succProbability_sanitSignTargetInvertGame_const [AddCommGroup R]
    [Fintype SigPK] [Nonempty SigPK] [Fintype SanPK] [DecidableEq SanPK]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]
    {P q T : ℕ} (hT : 0 < T) (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R)
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (pkSan0 : SanPK) (m0 : SanitMsg FixMsg MutMsg) (sig0 : SanitSig Salt R) :
    (Game.succProbability (sanitSignTargetInvertGame (State := State) fwdSig fwdSan q T O
      fun _ => pure (.forge pkSan0 m0 sig0)) : ℝ) = 1 / (Fintype.card R : ℝ) := by
  have hQ : 0 < (q + 1) * (4 * T) := Nat.mul_pos (Nat.succ_pos q) (by omega)
  have : Nonempty (Fin ((q + 1) * (4 * T))) := ⟨⟨0, hQ⟩⟩
  have hsim (pk : SigPK) (a : Salt)
      (H0 : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
      (r : SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (y : R) (i : ℕ) :
      ProbComp.eval (saltedFdhSimLoop fwdSig pk a H0 r y i
        (sanitSignToFdh fwdSan fun _ => pure (MalSanQuery.forge (State := State) pkSan0 m0 sig0))
        q none ⟨[], 0, none⟩) = PMF.pure (decide (fwdSig pk sig0.fdhPreimage = y)) := by
    rw [saltedFdhSimLoop]
    simp only [sanitSignToFdh, pure_bind, runState_bind, runState_query, runState_pure,
      StateT.run_bind, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind, PMF.bind_const]
  have heq : (sanitSignTargetInvertGame (State := State) fwdSig fwdSan q T O
      fun _ => pure (.forge pkSan0 m0 sig0)) true = (Fintype.card R : ENNReal)⁻¹ := by
    unfold sanitSignTargetInvertGame saltedFdhTargetInvertGame
    rw [ite_eq_left hT, dite_eq_left hQ]
    simp_rw [hsim, PMF.bind_const]
    rw [PMF.bind_apply]
    simp_rw [uniform_decide_eq_inv]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Trapdoor-free sanity witness for `sigAccTargetInvertGame`: a constant adversary outputting a
fixed framing attempt with `(p0.origMutable, p0.origTag) != (m0.mutable, sig0.tag)` succeeds with
exact probability `1 / |R|` (never `1`). -/
public theorem succProbability_sigAccTargetInvertGame_const [AddCommGroup R]
    [Fintype SanPK] [Nonempty SanPK] [DecidableEq SanPK]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype FixMsg] [DecidableEq FixMsg]
    [Fintype MutMsg] [DecidableEq MutMsg]
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]
    {P q T : ℕ} (hQ : 0 < (q + 1) * T + 2 * q)
    (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R)
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (pkSig0 : SigPK) (m0 : SanitMsg FixMsg MutMsg) (sig0 : SanitSig Salt R)
    (p0 : SanitProof MutMsg Nonce R)
    (hne : (p0.origMutable, p0.origTag) ≠ (m0.mutable, sig0.tag)) :
    (Game.succProbability (sigAccTargetInvertGame (State := State) fwdSig fwdSan q T O
      fun _ => pure (.frame pkSig0 m0 sig0 (some p0))) : ℝ) = 1 / (Fintype.card R : ℝ) := by
  have hQ2 : 0 < (1 + 1) * ((q + 1) * T + 2 * q) := Nat.mul_pos (by omega) hQ
  have : Nonempty (Fin ((1 + 1) * ((q + 1) * T + 2 * q))) := ⟨⟨0, hQ2⟩⟩
  have hune : (⟨m0.fixed, sig0.tagCom, p0.origMutable, p0.origTag⟩ : ChamInput FixMsg MutMsg R) ≠
      sigChamInput m0 sig0 := fun heq =>
    hne (Prod.ext (congrArg ChamInput.mutable heq) (congrArg ChamInput.tag heq))
  have hstep0 (pk : SanPK) (a : Salt) :
      sigAccProgToFdh fwdSig fwdSan q
        (fun _ => pure (MalSigQuery.frame (State := State) pkSig0 m0 sig0 (some p0)))
        ⟨pk, a, none⟩ =
      pure (.sign (.cham ⟨m0.fixed, sig0.tagCom, p0.origMutable, p0.origTag⟩)
        (some ⟨⟨m0.fixed, sig0.tagCom, p0.origMutable, p0.origTag⟩, sigChamInput m0 sig0,
          p0.origRand, sig0.rand⟩)) := by
    rw [sigAccProgToFdh]
    dsimp only
    rw [sigAccProgLoop]
    simp only [simulateState_pure, StateT.run_pure, pure_bind, lookupProg, Option.isNone_none,
      and_true, hune, ne_eq, not_false_eq_true, ↓reduceIte]
  have hsim (pk : SanPK) (a : Salt)
      (H0 : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
      (r : SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (y : R) (i : ℕ) :
      ProbComp.eval (saltedFdhSimLoop fwdSan pk a H0 r y i
        (sigAccProgToFdh fwdSig fwdSan q
          fun _ => pure (MalSigQuery.frame (State := State) pkSig0 m0 sig0 (some p0)))
        1 none ⟨[], 0, none⟩) =
        PMF.pure (decide (fwdSan pk (r (.cham ⟨m0.fixed, sig0.tagCom, p0.origMutable, p0.origTag⟩) +
          p0.origRand - sig0.rand) = y)) := by
    rw [saltedFdhSimLoop, hstep0]
    simp only [runState_pure, StateT.run_pure, pure_bind]
    rw [saltedFdhSimLoop]
    simp [sigAccProgToFdh, runState_pure, StateT.run_pure, ProbComp.eval_pure]
  have heq : (sigAccTargetInvertGame (State := State) fwdSig fwdSan q T O
      fun _ => pure (.frame pkSig0 m0 sig0 (some p0))) true = (Fintype.card R : ENNReal)⁻¹ := by
    unfold sigAccTargetInvertGame saltedFdhTargetInvertGame
    rw [dite_eq_left hQ2]
    simp_rw [hsim, PMF.bind_const]
    rw [PMF.bind_apply]
    have hinner (pk : SanPK) :
        ((PMF.uniformOfFintype R).bind fun y =>
          (uniformOracle (SanitRoQuery SanPK FixMsg MutMsg Nonce R) R).bind fun r =>
            PMF.pure (decide (fwdSan pk (r (.cham ⟨m0.fixed, sig0.tagCom, p0.origMutable,
              p0.origTag⟩) + p0.origRand - sig0.rand) = y))) true =
          (Fintype.card R : ENNReal)⁻¹ := by
      rw [PMF.bind_comm (PMF.uniformOfFintype R) (uniformOracle _ R), PMF.bind_apply]
      simp_rw [uniform_decide_eq_inv]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

end TargetGames

/-! ### Shared `BF-ROM` → `AI-ROM` → `Negligible` Target-Inversion Lifts -/

section TargetInvertLifts

/-- Shared `(S, T)`-`AI-ROM` presampling lift from a `(P, T)`-`BF-ROM` bound `bound` monotone in
the target-inversion success probability. -/
public theorem airom_targetInvert_le {D R γ α : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {S T T_exp P : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (hExp : ∀ B, (∀ c, (B c).IsQueryBounded T) → (exp B).IsQueryBounded T_exp)
    (target : BitFixingOracle D R P → (γ → ProbOracleComp (fun _ : D => R) α) → Game)
    (bound : ℝ → ℝ) (hmono : ∀ ⦃x y : ℝ⦄, x ≤ y → bound x ≤ bound y)
    (A : AIROMAdversary D R S γ α) (hA : A.IsQueryBounded T) (hP : 1 ≤ P)
    {slack eps_inv : ℝ} (hslack : 0 < slack)
    (hbf : ∀ (O : BitFixingOracle D R P) (B : γ → ProbOracleComp (fun _ : D => R) α),
      (∀ c, (B c).IsQueryBounded T) →
      (Game.succProbability (bfromGame O exp B) : ℝ) ≤
        bound (Game.succProbability (target O B) : ℝ))
    (hInv : ∀ (O : BitFixingOracle D R P) (σ : BitString S),
      (Game.succProbability (target O (A.online σ)) : ℝ) ≤ eps_inv) :
    (Game.succProbability (airomGame exp A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)) *
        bound eps_inv + (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le exp hExp A hA hP hslack fun O σ => by
    rw [← Game.coe_succProbability]
    exact (hbf O (A.online σ) (hA.online_bounded σ)).trans (hmono (hInv O σ))

/-- Shared standard-regime (`(S + slack) * T_exp ≤ P`) specialization replacing the exponential
presampling factor with `2`. -/
public theorem airom_targetInvert_le_two {S T_exp P : ℕ} {G G_inv : Game}
    {slack eps_inv bound : ℝ} (hslack : 0 < slack) (hTexp : 0 < T_exp)
    (hregime : ((S : ℝ) + slack) * (T_exp : ℝ) ≤ (P : ℝ))
    (hInv0 : (Game.succProbability G_inv : ℝ) ≤ eps_inv)
    (hnn : 0 ≤ eps_inv → 0 ≤ bound)
    (hAirom : 1 ≤ P → (Game.succProbability G : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)) * bound +
        (2 : ℝ) ^ (-slack)) :
    (Game.succProbability G : ℝ) ≤ 2 * bound + (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := exp_log_two_le_two hslack hTexp hregime
  have hε : 0 ≤ eps_inv := le_trans (NNReal.coe_nonneg _) hInv0
  exact (hAirom hP).trans (add_le_add (mul_le_mul_of_nonneg_right hexp (hnn hε)) le_rfl)

/-- Shared junk-free pure-ROM (`S = 0`) specialization from a `P = 0` `BF-ROM` bound. -/
public theorem airom_targetInvert_zero_le {D R γ α : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] [Zero R] {T : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (target : BitFixingOracle D R 0 → (γ → ProbOracleComp (fun _ : D => R) α) → Game)
    (bound : ℝ → ℝ) (hmono : ∀ ⦃x y : ℝ⦄, x ≤ y → bound x ≤ bound y)
    (A : AIROMAdversary D R 0 γ α) (hA : A.IsQueryBounded T) {eps_inv : ℝ}
    (hbf : ∀ (O : BitFixingOracle D R 0) (B : γ → ProbOracleComp (fun _ : D => R) α),
      (∀ c, (B c).IsQueryBounded T) →
      (Game.succProbability (bfromGame O exp B) : ℝ) ≤
        bound (Game.succProbability (target O B) : ℝ))
    (hInv : (Game.succProbability (target ⟨∅, le_rfl, fun _ => 0⟩
      (A.online Fin.elim0)) : ℝ) ≤ eps_inv) :
    (Game.succProbability (airomGame exp A) : ℝ) ≤ bound eps_inv := by
  rw [airomGame_zero_advice_eq_bfromGame (P := 0) exp A (fun _ => 0) Fin.elim0]
  exact (hbf ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)
    (hA.online_bounded Fin.elim0)).trans (hmono hInv)

/-- Shared sharp `Filter.Eventually` `Negligible` lift from a balanced-budget
`airom_targetInvert_le_two` family via `SaltedFDH.negligible_of_airom_fdh_bound`. -/
public theorem negligible_airom_targetInvert_of_le {Salt R : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Fintype (R n)]
    {S Bq polyQ : ℕ → ℕ} {epsEff : ℕ → ℝ≥0} {G : ℕ → Game} {body : ℕ → ℝ}
    {P_inv : ℕ → Prop}
    (hpolyQ : PolynomiallyBounded polyQ)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hR : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (R n))
    (hEpsEff : Negligible epsEff)
    (hInvBound : ∀ᶠ n in Filter.atTop, P_inv n)
    (hAirom : ∀ n, P_inv n →
      ∀ {slack : ℝ}, 0 < slack →
        ((S n : ℝ) + slack) * (Bq n : ℝ) ≤ (((S n + (n + 1)) * Bq n : ℕ) : ℝ) →
        (Game.succProbability (G n) : ℝ) ≤ 2 * body n + (2 : ℝ) ^ (-slack))
    (hbody : ∀ n, body n ≤
      (((S n + (n + 1)) * polyQ n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) +
        1 / (Fintype.card (R n) : ℝ) + (polyQ n : ℝ) * (epsEff n : ℝ)) :
    Negligible (fun n => Game.succProbability (G n)) := by
  refine negligible_of_airom_fdh_bound (Salt := Salt) (X := R) (S := S)
    (polyQ := polyQ) hpolyQ hSaltS hSalt hR hEpsEff ?_
  filter_upwards [hInvBound] with n hInvn
  have hb := hAirom n hInvn (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) (by cast_linarith)
  exact hb.trans (add_le_add (mul_le_mul_of_nonneg_left (hbody n) zero_le_two) le_rfl)

end TargetInvertLifts

end Cslib.Crypto.AIROM.SaltedSanitizableSig
