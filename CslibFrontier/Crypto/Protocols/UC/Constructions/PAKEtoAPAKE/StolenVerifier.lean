/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.ImpossibilityBase
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Stolen-Verifier Client-to-Server Separation for Bare Salted-Hash `PAKE-to-aPAKE`

This module proves that even in the local programmable random-oracle `(fpake, fro)`-hybrid model,
the bare salted-hash `PAKE-to-aPAKE` compiler (`pakeToApakeLocalProtocol`) without asymmetric
client-to-server authentication does **not** UC-realize unmodified `fapakeUniform`
(`CslibFrontier.Crypto.Protocols.UC.Functionality.APAKE`):

On `C = {1}` (honest server `0`, corrupted client `1`), the `9`-call environment
`stolenVerifierImpersonateEnv` registers a random `κ`-bit password `pw` on honest server `0`,
triggers `compromiseFile`, steals `(salt, rw)` via `readPwdFile`, opens a server session, and uses
`rw` directly in `fpake.testPwd` + `fpake.newKey` + `deliverClientConfirm` to force honest server
`0` to accept a chosen session key `[]` with probability `1`. In `fapakeUniform`, `impersonate`
compromises only client sessions `(1, sid)` and never server sessions `(0, sid)`, so forcing
honest server `0` to output a key requires guessing `pw`, which succeeds with probability at most
`4 * pS.eval κ / 2 ^ κ`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.stolenVerifierImpersonateEnv`: `9`-call local environment
  separating `pakeToApakeLocalProtocol` from unmodified `fapakeUniform` on `C = {1}` after
  `compromiseFile`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.localC1SubState`: `(fpakeBundle, froBits)` subroutine state
  under `C = {1}`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.BlindC1State`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.fapakeC1StateOf`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.blindFapakeC1Step`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.fapakeC1RealStep`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.fapakeC1BlindStep`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.openBlindServerC1`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.fapakeC1BlindTail`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.fapakeC1BlindChain`: password-blind `C = {1}` transition
  abstraction and four-activation chain for `fapakeUniform`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.stolenVerifierImpersonateEnv_polyBounded`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeLocal_C1_storePwdFile_handle`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeLocal_C1_serverSession_handle`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeLocal_C1_deliverClientConfirm_handle`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_exec_pakeToApakeLocal_stolenVerifier`: real-world
  execution analysis proving acceptance probability `1` against `pakeToApakeLocalProtocol`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.handle_corruptRouter_fapake_C1_match`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.closeEval_fapake_C1_liftNet`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_exec_fapake_stolenVerifier_eq`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.mem_support_fapakeC1BlindStep`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.runWith_fapakeC1_le_blind`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.fapakeC1BlindChain_watched_length_le`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.fapakeC1_real_le_blindChain`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_exec_fapake_stolenVerifier_le`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.advantage_pakeToApakeLocal_stolenVerifier_ge`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.not_realizes_pakeToApakeLocal_fapake`: quantitative bound
  and asymptotic stolen-verifier separation against unmodified `fapakeUniform`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Polynomial Probability ForMathlib.List
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open scoped NNReal ENNReal

/-- `9`-call local-UC environment separating `pakeToApakeLocalProtocol` from unmodified
`fapakeUniform` on `C = {1}`: registers a random `κ`-bit password on honest server `0`, triggers
`compromiseFile`, steals `(salt, rw)`, opens a server session, uses `rw` in `fpake.testPwd` +
`fpake.newKey` + `deliverClientConfirm` to force honest server `0` to output `key []`, and polls
honest server `0`. -/
@[expose] def stolenVerifierImpersonateEnv :
    Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) :=
  fun κ _ => do
    let pw ← ProbOracleComp.sample (BitString.uniformBits κ)
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
      (.inl (0, .storePwdFile ⟨[]⟩ pw))
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
      (.inl (0, .compromiseFile ⟨[]⟩))
    let rFile ← ProbOracleComp.query
      (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
      (.inr (.inr (.outer (.readPwdFile ⟨[]⟩))))
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
      (.inl (0, .serverSession ⟨[]⟩ ⟨[]⟩))
    match rFile with
    | .inr (.inl (.pwdFile (some (_, rw)))) =>
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
          (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
        (.inr (.inr (.sub 0 (.inr (.testPwd ⟨[]⟩ 0 rw)))))
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
          (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
        (.inr (.inr (.sub 0 (.inr (.newKey ⟨[]⟩ 0 (some { key := [], kcS := [], kcC := [] }))))))
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
          (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
        (.inr (.inr (.outer (.deliverClientConfirm ⟨[]⟩ []))))
      let out ← ProbOracleComp.query
        (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
          (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
        (.inl (0, .poll ⟨[]⟩))
      return decide (out = some (.key []))
    | _ => return false

/-- `stolenVerifierImpersonateEnv` makes at most `9` calls per execution. -/
theorem stolenVerifierImpersonateEnv_polyBounded :
    stolenVerifierImpersonateEnv.PolyBounded 9 := fun κ _ => by
  rw [Polynomial.eval_ofNat]
  refine ((Machine.isQueryBounded_sample (BitString.uniformBits_isQueryBounded κ)).bind (m := 8)
    fun _ => ?_).mono (by omega)
  refine ((isQueryBounded_probQuery _).bind (m := 7) fun _ => ?_).mono (by omega)
  refine ((isQueryBounded_probQuery _).bind (m := 6) fun _ => ?_).mono (by omega)
  refine ((isQueryBounded_probQuery _).bind (m := 5) fun rFile => ?_).mono (by omega)
  refine ((isQueryBounded_probQuery _).bind (m := 4) fun _ => ?_).mono (by omega)
  rcases rFile with _ | (nr | _) <;> try exact OracleComp.IsCostBounded.pure _ 4
  rcases nr with (_ | ⟨_, _⟩) | _ | _ | _ <;> try exact OracleComp.IsCostBounded.pure _ 4
  exact ((isQueryBounded_probQuery _).bind (m := 3) fun _ =>
    ((isQueryBounded_probQuery _).bind (m := 2) fun _ =>
      ((isQueryBounded_probQuery _).bind (m := 1) fun _ =>
        ((isQueryBounded_probQuery _).bind (m := 0) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)).mono (by omega)).mono
      (by omega)).mono (by omega)

private theorem liftHetMultiParty_sample_bind' {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type}
    {α β : Type} (p : ProbComp α)
    (k : α → ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) β) :
    liftHetMultiParty (NQ := NQ) (NR := NR) (ProbOracleComp.sample p >>= k) =
      ProbOracleComp.sample p >>= fun a => liftHetMultiParty (NQ := NQ) (NR := NR) (k a) := by
  rw [liftHetMultiParty_bind]
  refine congrArg (· >>= _) ?_
  dsimp only [liftHetMultiParty]
  induction p using OracleComp.induction with
  | pure a => rfl
  | query_bind d _ ih =>
    have hq : ProbOracleComp.sample
        (spec := SSP.depSessionSpec fun j => protocolSpec n (SubIn j) (SubOut j) (NQ j) (NR j))
        (OracleComp.query d) = OracleComp.query (Sum.inl d) := OracleComp.substitute_query _ _
    have hq' : ProbOracleComp.sample (spec := hetMultiPartySpec m n SubIn SubOut)
        (OracleComp.query d) = OracleComp.query (Sum.inl d) := OracleComp.substitute_query _ _
    rw [ProbOracleComp.sample_freeMBind, ProbOracleComp.sample_freeMBind, hq, hq']
    simp only [PFunctor.FreeM.bind_eq_bind]
    exact congrArg (OracleComp.query (Sum.inl d) >>= ·) (funext ih)

/-- Subroutine state of `(fpakeBundle, froBits)` under static client corruption `C = {1}`. -/
abbrev localC1SubState (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (pSt : PAKEState PAKEKeyBundle) (cache : List (PAKEtoAPAKEHashQuery × List Bool)) :
    (hetSessionRouter ({1} : Finset (Fin 2)) fun j =>
      pakeToApakeSubProtocols outLen keyLen kcLen j κ {1}).State :=
  fun j => match j with
    | 0 => pSt
    | 1 => { secParam := κ, cache := cache }

private abbrev localC1SubM (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) :=
  hetSessionRouter ({1} : Finset (Fin 2)) fun j =>
    pakeToApakeSubProtocols outLen keyLen kcLen j κ {1}

private abbrev localC1Wrap (saltLen : ℕ → ℕ) (κ : ℕ) :=
  pkgMultiHybridWrap
    (NQ := fun j => RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (hetReplyPkg 2 pakeToApakeSubOut pakeToApakeSubBackR).inj
    (pakeToApakeLocalHybrid true saltLen κ {1})

private theorem localC1_subPAKE_pure (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (q : Fin 2 × PAKEInput ⊕ RoutedNetQ 2 PAKEInput (PAKEBackQ PAKEKeyBundle))
    (pSt pSt' : PAKEState PAKEKeyBundle)
    (r : protocolSpec 2 PAKEInput (PAKEOutput PAKEKeyBundle)
      (RoutedNetQ 2 PAKEInput (PAKEBackQ PAKEKeyBundle))
      (RoutedNetR (PAKEOutput PAKEKeyBundle) PAKEBackR) q)
    (cache : List (PAKEtoAPAKEHashQuery × List Bool))
    (hq : ((corruptRouter ({1} : Finset (Fin 2))
        ((fpakeBundle keyLen kcLen).toProtocol κ {1})).handle q).run pSt = pure (r, pSt')) :
    ((localC1SubM outLen keyLen kcLen κ).handle ⟨0, q⟩).run
        (localC1SubState outLen keyLen kcLen κ pSt cache) =
      pure (r, localC1SubState outLen keyLen kcLen κ pSt' cache) := by
  change Prod.map id (Function.update (localC1SubState outLen keyLen kcLen κ pSt cache) 0) <$>
    ((corruptRouter ({1} : Finset (Fin 2))
      ((fpakeBundle keyLen kcLen).toProtocol κ {1})).handle q).run pSt = _
  rw [hq]
  erw [map_pure]
  dsimp only [Prod.map, id_eq]
  congr 2
  funext j
  fin_cases j <;> rfl

private theorem localC1_party0_pure (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (x : APAKEInput) (s s' : PAKEtoAPAKEState) (r : Option (APAKEOutput (List Bool)))
    (sub : (localC1SubM outLen keyLen kcLen κ).State)
    (hcore : ((pakeToApakeLocalHybrid true saltLen κ {1}).handle (.inl (0, x))).run s =
      pure (r, s')) :
    ((corruptRouter ({1} : Finset (Fin 2))
        (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen κ {1})).handle (.inl (0, x))).run
        (s, sub) =
      pure (r, (s', sub)) := by
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  change (if (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) then pure (none, (s, sub))
    else Equiv.prodAssoc _ _ _ <$>
      (localC1SubM outLen keyLen kcLen κ).runFrom
        (liftHetMultiParty (((pakeToApakeLocalHybrid true saltLen κ {1}).handle
          (.inl (0, x))).run s)) sub) = _
  rw [ite_eq_right h01, hcore]
  erw [Machine.runFrom_pure, map_pure]
  rfl

private theorem localC1_sub0_pure (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (nq : RoutedNetQ 2 PAKEInput (PAKEBackQ PAKEKeyBundle))
    (s : PAKEtoAPAKEState)
    (sub sub' : (localC1SubM outLen keyLen kcLen κ).State)
    (r : RoutedNetR (PAKEOutput PAKEKeyBundle) PAKEBackR)
    (hsub : ((localC1SubM outLen keyLen kcLen κ).handle ⟨0, .inr nq⟩).run sub = pure (r, sub')) :
    ((corruptRouter ({1} : Finset (Fin 2))
        (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen κ {1})).handle
        (.inr (.inr (.sub 0 nq)))).run (s, sub) =
      pure (.inr (.inr ⟨0, r⟩), (s, sub')) := by
  let sW : (localC1Wrap saltLen κ).State := s
  have hW : ((localC1Wrap saltLen κ).handle (.inr (.sub 0 nq))).run sW =
      (fun r' => ((Sum.inr ⟨(0 : Fin 2), r'⟩ : PAKEtoAPAKELocalNetR), sW)) <$>
        ProbOracleComp.query
          (spec := hetSessionSpec 2 pakeToApakeSubIn pakeToApakeSubOut
            (fun j => RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
            (fun j => RoutedNetR (pakeToApakeSubOut j) (pakeToApakeSubBackR j)))
          ⟨0, .inr nq⟩ := by
    dsimp only [localC1Wrap, pkgMultiHybridWrap, hetReplyPkg]
    erw [StateT.run_lift, bind_pure_comp, Functor.map_map]
  have hM : ((corruptRouter ({1} : Finset (Fin 2))
      (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen κ {1})).handle
      (.inr (.inr (.sub 0 nq)))).run (s, sub) =
      Prod.map Sum.inr id <$> (Equiv.prodAssoc _ _ _ <$>
        (localC1SubM outLen keyLen kcLen κ).runFrom
          (((localC1Wrap saltLen κ).handle (.inr (.sub 0 nq))).run sW) sub) := by
    dsimp only [corruptRouter, routeNet]
    exact StateT.run_map _ _ _
  rw [hM, hW]
  erw [Machine.runFrom_map, Machine.runFrom_query, hsub, map_pure]
  rfl

/-- Real-world registration step (`storePwdFile` at honest server `0`) for
`pakeToApakeLocalProtocol` on `C = {1}`: draws a fresh `salt` and `rw`, stores the file entry, and
caches `({ uid := ⟨[]⟩, salt, pw }, rw)` in `froBits`. -/
theorem pakeToApakeLocal_C1_storePwdFile_handle
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (pw : List Bool) :
    let M := corruptRouter ({1} : Finset (Fin 2))
      (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen κ {1})
    let s0 : PAKEtoAPAKEState := { secParam := κ, serverCorrupt := false, clientCorrupt := true }
    let p0C1 : PAKEState PAKEKeyBundle := { secParam := κ, corrupt0 := false, corrupt1 := true }
    Machine.closeEval ((M.handle (.inl (0, .storePwdFile ⟨[]⟩ pw))).run
        ((s0, localC1SubState outLen keyLen kcLen κ p0C1 []) : M.State)) =
      (BitString.uniformList (saltLen κ)).bind fun salt =>
        let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
        (BitString.uniformList (outLen κ)).map fun rw =>
          (none, ((s0.setFile ⟨[]⟩ { salt := salt, rw := rw, compromised := false },
            localC1SubState outLen keyLen kcLen κ p0C1 [(hq, rw)]) : M.State)) := by
  intro M s0 p0C1
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  let sub0 := localC1SubState outLen keyLen kcLen κ p0C1 []
  let s0W : (localC1Wrap saltLen κ).State := s0
  have hcore : ((pakeToApakeLocalHybrid true saltLen κ {1}).handle
      (.inl (0, .storePwdFile ⟨[]⟩ pw))).run s0 =
      (ProbOracleComp.sample (BitString.uniformBits (saltLen κ)) >>= fun salt =>
        ProbOracleComp.query
          (spec := hetMultiPartySpec 2 2 pakeToApakeSubIn pakeToApakeSubOut)
          ⟨1, 0, { uid := ⟨[]⟩, salt := salt, pw := pw }⟩ >>= fun mrw =>
        pure (none,
          s0.setFile ⟨[]⟩ { salt := salt, rw := mrw.getD [], compromised := false })) := by
    simp [pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run, h01, s0, PAKEtoAPAKEState.getFile]
  have hW2 : ((localC1Wrap saltLen κ).handle (.inl (0, .storePwdFile ⟨[]⟩ pw))).run s0W =
      (ProbOracleComp.sample (BitString.uniformBits (saltLen κ)) >>= fun salt =>
        ProbOracleComp.query
          (spec := hetSessionSpec 2 pakeToApakeSubIn pakeToApakeSubOut
            (fun j => RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
            (fun j => RoutedNetR (pakeToApakeSubOut j) (pakeToApakeSubBackR j)))
          ⟨1, .inl (0, { uid := ⟨[]⟩, salt := salt, pw := pw })⟩ >>= fun mrw =>
        pure ((none : Option (APAKEOutput (List Bool))),
          (s0.setFile ⟨[]⟩ { salt := salt, rw := mrw.getD [], compromised := false } :
            (localC1Wrap saltLen κ).State))) := by
    change liftHetMultiParty (((pakeToApakeLocalHybrid true saltLen κ {1}).handle
      (.inl (0, .storePwdFile ⟨[]⟩ pw))).run s0) = _
    erw [hcore, liftHetMultiParty_sample_bind']
    rfl
  have hM2 : (M.handle (.inl (0, .storePwdFile ⟨[]⟩ pw))).run (s0, sub0) =
      (((localC1Wrap saltLen κ).comp (localC1SubM outLen keyLen kcLen κ)).handle
        (.inl (0, .storePwdFile ⟨[]⟩ pw))).run (s0W, sub0) := by
    change (if (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) then pure (none, (s0, sub0)) else _) = _
    exact ite_eq_right h01
  rw [hM2]
  erw [Machine.closeEval_comp_handle (localC1Wrap saltLen κ) (localC1SubM outLen keyLen kcLen κ)
      _ s0W sub0, hW2, Machine.runFrom_sample_bind, Machine.closeEval_bind,
    Machine.closeEval_sample, BitString.eval_uniformBits, PMF.map_bind]
  refine congrArg ((BitString.uniformList (saltLen κ)).bind ·) (funext fun salt => ?_)
  have hsubRO : Machine.closeEval (((localC1SubM outLen keyLen kcLen κ).handle
      ⟨1, .inl (0, { uid := ⟨[]⟩, salt := salt, pw := pw })⟩).run sub0) =
      (BitString.uniformList (outLen κ)).map fun rw =>
        (some rw, localC1SubState outLen keyLen kcLen κ p0C1
          [({ uid := ⟨[]⟩, salt := salt, pw := pw }, rw)]) := by
    let roEntry : List Bool → RandomOracleState PAKEtoAPAKEHashQuery (List Bool) :=
      fun rval => ⟨κ, [({ uid := ⟨[]⟩, salt := salt, pw := pw }, rval)]⟩
    have hro0 : ((corruptRouter ({1} : Finset (Fin 2)) ((froBits outLen).toProtocol κ {1})).handle
        (.inl (0, { uid := ⟨[]⟩, salt := salt, pw := pw }))).run (sub0 1) =
        (fun rval => (some rval, roEntry rval)) <$>
          ProbOracleComp.sample (BitString.uniformBits (outLen κ)) := by
      simp [sub0, localC1SubState, roEntry, corruptRouter, froBits, fro, evalRandomOracle,
        IdealFunctionality.toProtocol, StateT.run, h01, memoize, List.lookup_nil,
        ProbOracleComp.sample_map]
    change Machine.closeEval (Prod.map id (Function.update sub0 1) <$>
      ((corruptRouter ({1} : Finset (Fin 2)) ((froBits outLen).toProtocol κ {1})).handle
        (.inl (0, { uid := ⟨[]⟩, salt := salt, pw := pw }))).run (sub0 1)) = _
    erw [hro0, Machine.closeEval_map, Machine.closeEval_map, Machine.closeEval_sample,
      BitString.eval_uniformBits, PMF.map_comp]
    exact congrArg (· <$> BitString.uniformList (outLen κ))
      (funext fun rval => Prod.ext rfl (funext fun j => by fin_cases j <;> rfl))
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hsubRO,
    PMF.map_bind, PMF.bind_map]
  refine congrArg ((BitString.uniformList (outLen κ)).bind ·) (funext fun rw => ?_)
  erw [Function.comp_apply, Function.comp_apply, Machine.runFrom_pure, Machine.closeEval_pure,
    PMF.pure_map]
  rfl

/-- Real-world server-session opening step (`serverSession` at honest server `0`) for
`pakeToApakeLocalProtocol` on `C = {1}`: records the server session and opens `fpakeBundle` on
`rw`. -/
theorem pakeToApakeLocal_C1_serverSession_handle
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (salt rw : List Bool)
    (cache : List (PAKEtoAPAKEHashQuery × List Bool)) :
    let M := corruptRouter ({1} : Finset (Fin 2))
      (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen κ {1})
    let s0 : PAKEtoAPAKEState := { secParam := κ, serverCorrupt := false, clientCorrupt := true }
    let s1 := s0.setFile ⟨[]⟩ { salt := salt, rw := rw, compromised := true }
    let s2 := s1.setServer ⟨[]⟩ { uid := ⟨[]⟩, salt := salt }
    let p0C1 : PAKEState PAKEKeyBundle := { secParam := κ, corrupt0 := false, corrupt1 := true }
    let p1 := p0C1.setRecord 0 ⟨[]⟩ { password := rw }
    (M.handle (.inl (0, .serverSession ⟨[]⟩ ⟨[]⟩))).run
        ((s1, localC1SubState outLen keyLen kcLen κ p0C1 cache) : M.State) =
      pure (none, ((s2, localC1SubState outLen keyLen kcLen κ p1 cache) : M.State)) := by
  intro M s0 s1 s2 p0C1 p1
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hM5 : (M.handle (.inl (0, .serverSession ⟨[]⟩ ⟨[]⟩))).run
      (s1, localC1SubState outLen keyLen kcLen κ p0C1 cache) =
      Equiv.prodAssoc _ _ _ <$>
        (localC1SubM outLen keyLen kcLen κ).runFrom
          (((localC1Wrap saltLen κ).handle (.inl (0, .serverSession ⟨[]⟩ ⟨[]⟩))).run s1)
          (localC1SubState outLen keyLen kcLen κ p0C1 cache) := by
    change (if (0 : Fin 2) ∈ ({1} : Finset (Fin 2))
      then pure (none, (s1, localC1SubState outLen keyLen kcLen κ p0C1 cache)) else _) = _
    exact ite_eq_right h01
  have hW5 : ((localC1Wrap saltLen κ).handle (.inl (0, .serverSession ⟨[]⟩ ⟨[]⟩))).run s1 =
      (ProbOracleComp.query
        (spec := hetSessionSpec 2 pakeToApakeSubIn pakeToApakeSubOut
          (fun j => RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
          (fun j => RoutedNetR (pakeToApakeSubOut j) (pakeToApakeSubBackR j)))
        ⟨0, .inl (0, .newSession ⟨[]⟩ rw)⟩ >>= fun _ =>
        pure ((none : Option (APAKEOutput (List Bool))), s2)) := by
    change liftHetMultiParty (((pakeToApakeLocalHybrid true saltLen κ {1}).handle
      (.inl (0, .serverSession ⟨[]⟩ ⟨[]⟩))).run s1) = _
    have hcore5 : ((pakeToApakeLocalHybrid true saltLen κ {1}).handle
        (.inl (0, .serverSession ⟨[]⟩ ⟨[]⟩))).run s1 =
        (ProbOracleComp.query
          (spec := hetMultiPartySpec 2 2 pakeToApakeSubIn pakeToApakeSubOut)
          ⟨0, 0, .newSession ⟨[]⟩ rw⟩ >>= fun _ =>
          pure ((none : Option (APAKEOutput (List Bool))), s2)) := by
      simp only [s2, s1, s0, pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run,
        PAKEtoAPAKEState.getFile, PAKEtoAPAKEState.setFile, PAKEtoAPAKEState.getServer,
        Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, List.lookup_cons_self,
        List.lookup_nil, upsertAssoc]
      erw [bind_pure_comp]
    rw [hcore5]
    erw [liftHetMultiParty_bind, liftHetMultiParty_query_inr]
    rfl
  erw [hM5, hW5, Machine.runFrom_query_bind_of_pure (localC1SubM outLen keyLen kcLen κ)
    (localC1_subPAKE_pure outLen keyLen kcLen κ (.inl (0, .newSession ⟨[]⟩ rw))
      p0C1 p1 none cache (by
      simp [corruptRouter, fpakeBundle, fpake, fpakeOnInput, IdealFunctionality.toProtocol,
        StateT.run, p0C1, p1, PAKEState.isCorrupt, PAKEState.getRecord,
        ProbOracleComp.sample_pure])), Machine.runFrom_pure, map_pure]
  rfl

/-- Real-world client-confirmation step (`deliverClientConfirm ⟨[]⟩ []`) for
`pakeToApakeLocalProtocol` on `C = {1}` after `fpakeBundle` delivers the all-empty key bundle:
accepts and stores `outcome := some (.key [])` at honest server `0`. -/
theorem pakeToApakeLocal_C1_deliverClientConfirm_handle
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (salt rw : List Bool)
    (cache : List (PAKEtoAPAKEHashQuery × List Bool)) :
    let M := corruptRouter ({1} : Finset (Fin 2))
      (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen κ {1})
    let s0 : PAKEtoAPAKEState := { secParam := κ, serverCorrupt := false, clientCorrupt := true }
    let s1 := s0.setFile ⟨[]⟩ { salt := salt, rw := rw, compromised := true }
    let s2 := s1.setServer ⟨[]⟩ { uid := ⟨[]⟩, salt := salt }
    let s3 := s2.setServer ⟨[]⟩ { uid := ⟨[]⟩, salt := salt, outcome := some (.key []) }
    let eb : PAKEKeyBundle := { key := [], kcS := [], kcC := [] }
    let p0C1 : PAKEState PAKEKeyBundle := { secParam := κ, corrupt0 := false, corrupt1 := true }
    let p3 := p0C1.setRecord 0 ⟨[]⟩ { password := rw, status := .compromised, key := some eb }
    (M.handle (.inr (.inr (.outer (.deliverClientConfirm ⟨[]⟩ []))))).run
        ((s2, localC1SubState outLen keyLen kcLen κ p3 cache) : M.State) =
      pure (.inr (.inl (.ack true)),
        ((s3, localC1SubState outLen keyLen kcLen κ p3 cache) : M.State)) := by
  intro M s0 s1 s2 s3 eb p0C1 p3
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hM8 : (M.handle (.inr (.inr (.outer (.deliverClientConfirm ⟨[]⟩ []))))).run
      (s2, localC1SubState outLen keyLen kcLen κ p3 cache) =
      Prod.map Sum.inr id <$> (Equiv.prodAssoc _ _ _ <$>
        (localC1SubM outLen keyLen kcLen κ).runFrom
          (((localC1Wrap saltLen κ).handle (.inr (.outer (.deliverClientConfirm ⟨[]⟩ [])))).run s2)
          (localC1SubState outLen keyLen kcLen κ p3 cache)) := by
    dsimp only [M, corruptRouter, routeNet]
    exact StateT.run_map _ _ _
  have hW8 : ((localC1Wrap saltLen κ).handle (.inr (.outer (.deliverClientConfirm ⟨[]⟩ [])))).run
      s2 =
      Prod.map (Sum.inl : PAKEtoAPAKENetR → PAKEtoAPAKELocalNetR) id <$>
        (ProbOracleComp.query
          (spec := hetSessionSpec 2 pakeToApakeSubIn pakeToApakeSubOut
            (fun j => RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
            (fun j => RoutedNetR (pakeToApakeSubOut j) (pakeToApakeSubBackR j)))
          ⟨0, .inl (0, .poll ⟨[]⟩)⟩ >>= fun out =>
          match extractBundle out with
          | some b => pure (.ack true, s2.setServer ⟨[]⟩
              { uid := ⟨[]⟩, salt := salt,
                outcome := some (if b.kcC = [] then .key b.key else .abort) })
          | none => pure (.ack false, s2)) := by
    change liftHetMultiParty (((Sum.inl : PAKEtoAPAKENetR → PAKEtoAPAKELocalNetR) <$>
      ((pakeToApakeLocalHybrid true saltLen κ {1}).handle
        (.inr (.deliverClientConfirm ⟨[]⟩ [])))).run s2) = _
    have hcore8 : ((pakeToApakeLocalHybrid true saltLen κ {1}).handle
        (.inr (.deliverClientConfirm ⟨[]⟩ []))).run s2 =
        (ProbOracleComp.query
          (spec := hetMultiPartySpec 2 2 pakeToApakeSubIn pakeToApakeSubOut)
          ⟨0, 0, .poll ⟨[]⟩⟩ >>= fun out =>
          match extractBundle out with
          | some b => pure (.ack true, s2.setServer ⟨[]⟩
              { uid := ⟨[]⟩, salt := salt,
                outcome := some (if b.kcC = [] then .key b.key else .abort) })
          | none => pure (.ack false, s2)) := by
      simp [s2, pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run,
        PAKEtoAPAKEState.getServer, PAKEtoAPAKEState.setServer]
      rfl
    erw [StateT.run_map, hcore8, liftHetMultiParty_map]
    refine congrArg (Prod.map Sum.inl id <$> ·) ?_
    erw [liftHetMultiParty_bind, liftHetMultiParty_query_inr]
    exact congrArg (ProbOracleComp.query _ >>= ·) (funext fun out => by
      cases extractBundle out <;> rfl)
  erw [hM8, hW8, Machine.runFrom_map,
    Machine.runFrom_query_bind_of_pure (localC1SubM outLen keyLen kcLen κ)
      (localC1_subPAKE_pure outLen keyLen kcLen κ (.inl (0, .poll ⟨[]⟩))
        p3 p3 (some (.key eb)) cache (by
        simp [corruptRouter, fpakeBundle, fpake, fpakeOnInput, IdealFunctionality.toProtocol,
          StateT.run, h01, p3, p0C1, PAKEState.isCorrupt, PAKEState.getRecord, PAKEState.setRecord,
          upsertAssoc, ProbOracleComp.sample_pure]))]
  dsimp only [extractBundle, eb]
  erw [ite_eq_left rfl, Machine.runFrom_pure, map_pure]
  rfl

/-- Real-world execution of `stolenVerifierImpersonateEnv` against
`(pakeToApakeLocalProtocol, dummyAdversary)` on `C = {1}` outputs `true` with probability `1`. -/
theorem eval_exec_pakeToApakeLocal_stolenVerifier
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (z : List Bool) :
    (exec (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
      (dummyAdversary 2 _ _) {1} stolenVerifierImpersonateEnv κ z).eval = PMF.pure true := by
  let M := corruptRouter ({1} : Finset (Fin 2))
    (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen κ {1})
  let s0 : PAKEtoAPAKEState := { secParam := κ, serverCorrupt := false, clientCorrupt := true }
  let p0C1 : PAKEState PAKEKeyBundle := { secParam := κ, corrupt0 := false, corrupt1 := true }
  let sub0 := localC1SubState outLen keyLen kcLen κ p0C1 []
  let eb : PAKEKeyBundle := { key := [], kcS := [], kcC := [] }
  have hinit : M.init.eval = PMF.pure ((s0, sub0) : M.State) := by
    have hpi : ProbComp.eval (OracleComp.pi fun j =>
        (corruptRouter ({1} : Finset (Fin 2))
          (pakeToApakeSubProtocols outLen keyLen kcLen j κ {1})).init) = PMF.pure sub0 := by
      rw [show (fun j => (corruptRouter ({1} : Finset (Fin 2))
          (pakeToApakeSubProtocols outLen keyLen kcLen j κ {1})).init) =
          (fun j => pure (sub0 j)) from funext fun j => by fin_cases j <;> rfl]
      exact ProbComp.eval_pi_pure _
    change ProbComp.eval ((pakeToApakeLocalHybrid true saltLen κ {1}).init >>= fun s₁ =>
      (OracleComp.pi fun j => (corruptRouter ({1} : Finset (Fin 2))
        (pakeToApakeSubProtocols outLen keyLen kcLen j κ {1})).init) >>=
        fun s₂ => pure (s₁, s₂)) = _
    rw [ProbComp.eval_bind, show ProbComp.eval
        (pakeToApakeLocalHybrid true saltLen κ {1}).init = PMF.pure s0 from ProbComp.eval_pure _]
    erw [PMF.pure_bind, ProbComp.eval_bind, hpi, PMF.pure_bind, ProbComp.eval_pure]
    rfl
  rw [exec_dummyAdversary]
  change (M.run (stolenVerifierImpersonateEnv κ z)).eval = PMF.pure true
  rw [Machine.eval_run_of_init_pure M (stolenVerifierImpersonateEnv κ z) hinit]
  dsimp only [stolenVerifierImpersonateEnv]
  erw [Machine.runFrom_sample_bind, Machine.closeEval_bind, Machine.closeEval_sample,
    BitString.eval_uniformBits, PMF.map_bind]
  drop_uniform with pw
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
    pakeToApakeLocal_C1_storePwdFile_handle saltLen outLen keyLen kcLen κ pw,
    PMF.map_bind, PMF.bind_bind]
  drop_uniform with salt
  erw [PMF.bind_map]
  drop_uniform with rw
  erw [Function.comp_apply]
  let cache := [(({ uid := ⟨[]⟩, salt := salt, pw := pw } : PAKEtoAPAKEHashQuery), rw)]
  let s1 := s0.setFile ⟨[]⟩ { salt := salt, rw := rw, compromised := true }
  let s2 := s1.setServer ⟨[]⟩ { uid := ⟨[]⟩, salt := salt }
  let s3 := s2.setServer ⟨[]⟩ { uid := ⟨[]⟩, salt := salt, outcome := some (.key []) }
  let p1 := p0C1.setRecord 0 ⟨[]⟩ { password := rw }
  let p2 := p0C1.setRecord 0 ⟨[]⟩ { password := rw, status := .compromised }
  let p3 := p0C1.setRecord 0 ⟨[]⟩ { password := rw, status := .compromised, key := some eb }
  have h3 := localC1_party0_pure saltLen outLen keyLen kcLen κ (.compromiseFile ⟨[]⟩)
    (s0.setFile ⟨[]⟩ { salt := salt, rw := rw, compromised := false }) s1 none
    (localC1SubState outLen keyLen kcLen κ p0C1 cache) (by
      simp [s1, s0, pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run,
        PAKEtoAPAKEState.getFile, PAKEtoAPAKEState.setFile, upsertAssoc])
  have h4 : (M.handle (.inr (.inr (.outer (.readPwdFile ⟨[]⟩))))).run
      (s1, localC1SubState outLen keyLen kcLen κ p0C1 cache) =
      pure (.inr (.inl (.pwdFile (some (salt, rw)))),
        (s1, localC1SubState outLen keyLen kcLen κ p0C1 cache)) := by
    have hW4 : ((localC1Wrap saltLen κ).handle (.inr (.outer (.readPwdFile ⟨[]⟩)))).run s1 =
        pure (.inl (.pwdFile (some (salt, rw))), s1) := by
      change liftHetMultiParty (((Sum.inl : PAKEtoAPAKENetR → PAKEtoAPAKELocalNetR) <$>
        (pakeToApakeLocalHybrid true saltLen κ {1}).handle (.inr (.readPwdFile ⟨[]⟩))).run s1) = _
      erw [StateT.run_map, show ((pakeToApakeLocalHybrid true saltLen κ {1}).handle
          (.inr (.readPwdFile ⟨[]⟩))).run s1 = pure (.pwdFile (some (salt, rw)), s1) by
        simp [s1, pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run,
          PAKEtoAPAKEState.getFile, PAKEtoAPAKEState.setFile], map_pure]
      rfl
    dsimp only [M, corruptRouter, routeNet]
    erw [StateT.run_map,
      comp_handle_run (localC1Wrap saltLen κ) (localC1SubM outLen keyLen kcLen κ),
      hW4, Machine.runFrom_pure, map_pure]
    rfl
  have h6 := localC1_sub0_pure saltLen outLen keyLen kcLen κ (.inr (.testPwd ⟨[]⟩ 0 rw)) s2 _ _ _
    (localC1_subPAKE_pure outLen keyLen kcLen κ (.inr (.inr (.testPwd ⟨[]⟩ 0 rw)))
      p1 p2 (.inr (.testResult true)) cache (by
      dsimp only [corruptRouter, routeNet, fpakeBundle, fpake, IdealFunctionality.toProtocol]
      rw [StateT.run_map]
      simp [StateT.run, fpakeOnBackdoor, p1, p2, p0C1, PAKEState.getRecord, PAKEState.setRecord,
        upsertAssoc, ProbOracleComp.sample_pure]))
  have h7 := localC1_sub0_pure saltLen outLen keyLen kcLen κ (.inr (.newKey ⟨[]⟩ 0 (some eb))) s2
    _ _ _ (localC1_subPAKE_pure outLen keyLen kcLen κ (.inr (.inr (.newKey ⟨[]⟩ 0 (some eb))))
      p2 p3 (.inr (.keyDelivered (some { status := .compromised, completed := true }))) cache (by
      dsimp only [corruptRouter, routeNet, fpakeBundle, fpake, IdealFunctionality.toProtocol]
      rw [StateT.run_map]
      simp [StateT.run, fpakeOnBackdoor, p2, p3, p0C1, PAKEState.getRecord, PAKEState.setRecord,
        upsertAssoc, ProbOracleComp.sample_pure]))
  have h9 := localC1_party0_pure saltLen outLen keyLen kcLen κ (.poll ⟨[]⟩) s3 s3 (some (.key []))
    (localC1SubState outLen keyLen kcLen κ p3 cache) (by
      simp [s3, pakeToApakeLocalHybrid, pakeToApakeCore, StateT.run,
        PAKEtoAPAKEState.getServer, PAKEtoAPAKEState.setServer])
  erw [Machine.runFrom_query_bind_of_pure M h3, Machine.runFrom_query_bind_of_pure M h4,
    Machine.runFrom_query_bind_of_pure M
      (pakeToApakeLocal_C1_serverSession_handle saltLen outLen keyLen kcLen κ salt rw cache)]
  dsimp only
  erw [Machine.runFrom_query_bind_of_pure M h6, Machine.runFrom_query_bind_of_pure M h7,
    Machine.runFrom_query_bind_of_pure M
      (pakeToApakeLocal_C1_deliverClientConfirm_handle saltLen outLen keyLen kcLen κ salt rw cache),
    Machine.runFrom_query_bind_of_pure M h9, Machine.runFrom_pure, Machine.closeEval_pure,
    PMF.pure_map]
  simp

/-! ### Password-blind `C = {1}` `fapake` abstraction and ideal-world upper bound -/

/-- Abstract `C = {1}` state of `fapakeUniform` after `compromiseFile`: either no server session
is open (`none`), or server session `(0, ⟨[]⟩)` is open with flags `(interrupted, aborted)`. -/
abbrev BlindC1State : Type := Option (Bool × Bool)

/-- Concrete `fapakeUniform` state corresponding to `BlindC1State` for a hidden password `pw`. -/
@[expose] def fapakeC1StateOf (κ : ℕ) (pw : List Bool) : BlindC1State → APAKEState (List Bool)
  | none =>
    { secParam := κ
      serverCorrupt := false
      clientCorrupt := true
      files := [(⟨[]⟩, { password := pw, compromised := true })]
      sessions := [] }
  | some (interrupted, aborted) =>
    { secParam := κ
      serverCorrupt := false
      clientCorrupt := true
      files := [(⟨[]⟩, { password := pw, compromised := true })]
      sessions := [({ party := 0, sid := ⟨[]⟩ },
        { uid := ⟨[]⟩
          password := none
          status := if interrupted then .interrupted else .fresh
          outcome := if aborted then some .abort else none })] }

/-- Password-blind transition of `fapakeUniform` on `C = {1}` returning `(reply, nextState)` plus
an optional password guess extracted from `offlineTestPwd` or fresh server `testPwd`. -/
@[expose] def blindFapakeC1Step
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) (st : BlindC1State) :
    (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR × BlindC1State) × Option (List Bool) :=
  match q with
  | .inl _ => ((.inl none, st), none)
  | .inr .listFiles => ((.inr (.fileList [(⟨[]⟩, true)]), st), none)
  | .inr .listSessions =>
    let views := match st with
      | none => []
      | some (interrupted, aborted) =>
        [({ party := 0, sid := ⟨[]⟩ },
          { uid := ⟨[]⟩
            status := if interrupted then .interrupted else .fresh
            completed := aborted })]
    ((.inr (.sessionList views), st), none)
  | .inr (.readFile uid) =>
    ((.inr (.fileStatus (if uid = ⟨[]⟩ then some true else none)), st), none)
  | .inr (.readSession sid p) =>
    let mv := match st with
      | some (interrupted, aborted) =>
        if p = 0 ∧ sid = ⟨[]⟩ then
          some
            { uid := ⟨[]⟩
              status := if interrupted then .interrupted else .fresh
              completed := aborted }
        else none
      | none => none
    ((.inr (.sessionView mv), st), none)
  | .inr (.stealPwdFile _) => ((.inr (.fileStatus none), st), none)
  | .inr (.offlineTestPwd uid pwGuess) =>
    ((.inr (.testResult false), st), if uid = ⟨[]⟩ then some pwGuess else none)
  | .inr (.testPwd sid p pwGuess) =>
    match st with
    | some (false, false) =>
      if p = 0 ∧ sid = ⟨[]⟩ then
        ((.inr (.testResult false), some (true, false)), some pwGuess)
      else ((.inr (.testResult false), st), none)
    | _ => ((.inr (.testResult false), st), none)
  | .inr (.impersonate _ _) => ((.inr (.testResult false), st), none)
  | .inr (.abort sid p) =>
    match st with
    | some (interrupted, _) =>
      if p = 0 ∧ sid = ⟨[]⟩ then
        let v : APAKESessionView :=
          { uid := ⟨[]⟩
            status := if interrupted then .interrupted else .fresh
            completed := true }
        ((.inr (.keyDelivered (some v)), some (interrupted, true)), none)
      else ((.inr (.keyDelivered none), st), none)
    | none => ((.inr (.keyDelivered none), none), none)
  | .inr (.newKey sid p _) =>
    match st with
    | some (interrupted, _) =>
      if p = 0 ∧ sid = ⟨[]⟩ then
        let v : APAKESessionView :=
          { uid := ⟨[]⟩
            status := if interrupted then .interrupted else .fresh
            completed := true }
        ((.inr (.keyDelivered (some v)), some (interrupted, true)), none)
      else ((.inr (.keyDelivered none), st), none)
    | none => ((.inr (.keyDelivered none), none), none)

/-- On `C = {1}` after `compromiseFile`, every routed query whose extracted password guess misses
`pw` agrees deterministically with `blindFapakeC1Step` and preserves `fapakeC1StateOf κ pw`. -/
theorem handle_corruptRouter_fapake_C1_match (keyLen : ℕ → ℕ) (κ : ℕ) (pw : List Bool)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) (st : BlindC1State)
    (hno : (blindFapakeC1Step q st).2 ≠ some pw) :
    let ((r, st'), _) := blindFapakeC1Step q st
    Machine.closeEval (((corruptRouter ({1} : Finset (Fin 2))
        ((fapakeUniform keyLen).toProtocol κ {1})).handle (.inr q)).run (fapakeC1StateOf κ pw st)) =
      PMF.pure (r, fapakeC1StateOf κ pw st') := by
  have hkeyNe : ∀ {p : Fin 2} {sid : PAKESessionId}, ¬ (p = 0 ∧ sid = ⟨[]⟩) →
      ({ party := p, sid := sid } : PAKESessionKey) ≠ { party := 0, sid := ⟨[]⟩ } :=
    fun hp h => hp ⟨congrArg PAKESessionKey.party h, congrArg PAKESessionKey.sid h⟩
  rcases q with ⟨i, x⟩ | bq
  · fin_cases i
    · dsimp only [corruptRouter, routeNet, blindFapakeC1Step]
      rw [ite_eq_right (by decide)]
      exact Machine.closeEval_pure _
    · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fapakeUniform, fapake,
        blindFapakeC1Step]
      rw [ite_eq_left (by decide), StateT.run_map]
      rcases st with _ | ⟨i1, a1⟩ <;>
        simp [StateT.run, fapakeOnInput, fapakeC1StateOf, APAKEState.isCorrupt,
          ProbOracleComp.sample_pure, Machine.closeEval_pure]
  · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fapakeUniform, fapake]
    rw [StateT.run_map]
    cases bq with
    | listFiles | stealPwdFile _ | listSessions =>
      rcases st with _ | ⟨i1, _ | _⟩ <;>
        simp [StateT.run, fapakeOnBackdoor, fapakeC1StateOf, APAKEState.fileViews,
          APAKEState.sessionViews, APAKESessionRecord.toView, blindFapakeC1Step,
          ProbOracleComp.sample_pure, Machine.closeEval_pure]
    | readFile uid =>
      rcases st with _ | ⟨i1, a1⟩ <;> by_cases hu : uid = ⟨[]⟩ <;>
        simp [StateT.run, fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getFile,
          List.lookup_cons, beq_false_of_ne, blindFapakeC1Step, ProbOracleComp.sample_pure,
          Machine.closeEval_pure, hu]
    | readSession sid p =>
      rcases st with _ | ⟨i1, a1⟩ <;> try solve | simp [StateT.run, fapakeOnBackdoor,
        fapakeC1StateOf, APAKEState.getView, APAKEState.getRecord, blindFapakeC1Step,
        ProbOracleComp.sample_pure, Machine.closeEval_pure]
      by_cases hp : p = 0 ∧ sid = ⟨[]⟩
      · rcases hp with ⟨rfl, rfl⟩
        cases a1 <;>
          simp [StateT.run, fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getView,
            APAKEState.getRecord, APAKESessionRecord.toView, blindFapakeC1Step,
            ProbOracleComp.sample_pure, Machine.closeEval_pure]
      · simp [StateT.run, fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getView,
          APAKEState.getRecord, List.lookup_cons, beq_false_of_ne (hkeyNe hp), blindFapakeC1Step,
          ProbOracleComp.sample_pure, Machine.closeEval_pure, hp]
    | offlineTestPwd uid pwGuess =>
      by_cases hu : uid = ⟨[]⟩
      · subst hu
        have hne : pwGuess ≠ pw := fun he => hno (by simp [blindFapakeC1Step, he])
        rcases st with _ | ⟨i1, a1⟩ <;>
          simp [StateT.run, fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getFile,
            beq_false_of_ne hne, blindFapakeC1Step, ProbOracleComp.sample_pure,
            Machine.closeEval_pure]
      · rcases st with _ | ⟨i1, a1⟩ <;>
          simp [StateT.run, fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getFile,
            List.lookup_cons, beq_false_of_ne hu, blindFapakeC1Step, ProbOracleComp.sample_pure,
            Machine.closeEval_pure]
    | testPwd sid p pwGuess =>
      rcases st with _ | ⟨i1, a1⟩ <;> try solve | simp [StateT.run, fapakeOnBackdoor,
        fapakeC1StateOf, APAKEState.getRecord, blindFapakeC1Step, ProbOracleComp.sample_pure,
        Machine.closeEval_pure]
      by_cases hp : p = 0 ∧ sid = ⟨[]⟩
      · rcases hp with ⟨rfl, rfl⟩
        rcases i1 with _ | _ <;> rcases a1 with _ | _ <;>
          try solve | simp [StateT.run, fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getRecord,
            blindFapakeC1Step, ProbOracleComp.sample_pure, Machine.closeEval_pure]
        have hne : pwGuess ≠ pw := fun he => hno (by simp [blindFapakeC1Step, he])
        simp [StateT.run, fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getRecord,
          APAKEState.setRecord, APAKEState.sessionPassword, APAKEState.getFile, upsertAssoc,
          beq_false_of_ne hne, blindFapakeC1Step, ProbOracleComp.sample_pure,
          Machine.closeEval_pure]
      · cases i1 <;> cases a1 <;>
          simp [StateT.run, fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getRecord,
            List.lookup_cons, beq_false_of_ne (hkeyNe hp), blindFapakeC1Step,
            ProbOracleComp.sample_pure, Machine.closeEval_pure, hp]
    | impersonate sid _ =>
      rcases st with _ | ⟨i1, a1⟩ <;>
        simp [StateT.run, fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getRecord,
          List.lookup_cons, beq_false_of_ne (hkeyNe (p := 1) (sid := sid) (by simp)),
          blindFapakeC1Step, ProbOracleComp.sample_pure, Machine.closeEval_pure]
    | abort sid p | newKey sid p _ =>
      rcases st with _ | ⟨i1, a1⟩ <;> try solve | simp [StateT.run, fapakeOnBackdoor,
        fapakeC1StateOf, APAKEState.getRecord, blindFapakeC1Step, ProbOracleComp.sample_pure,
        Machine.closeEval_pure]
      by_cases hp : p = 0 ∧ sid = ⟨[]⟩
      · rcases hp with ⟨rfl, rfl⟩
        cases i1 <;> cases a1 <;>
          simp [StateT.run, fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getRecord,
            APAKEState.setRecord, APAKESessionRecord.toView, APAKEState.freshPartnerOutcome,
            APAKEState.isCorrupt, partner, upsertAssoc, blindFapakeC1Step,
            ProbOracleComp.sample_pure, Machine.closeEval_pure]
      · cases a1 <;>
          simp [StateT.run, fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getRecord,
            List.lookup_cons, beq_false_of_ne (hkeyNe hp), blindFapakeC1Step,
            ProbOracleComp.sample_pure, Machine.closeEval_pure, hp]

/-- Single-step routed network/backdoor transition of `fapakeUniform` on `C = {1}`. -/
@[expose] noncomputable def fapakeC1RealStep (keyLen : ℕ → ℕ) (κ : ℕ)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) (sF : APAKEState (List Bool)) :
    PMF (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
      (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) q × APAKEState (List Bool)) :=
  Machine.closeEval (((corruptRouter ({1} : Finset (Fin 2))
    ((fapakeUniform keyLen).toProtocol κ {1})).handle (.inr q)).run sF)

/-- Runs of `liftNet prog` against `fapakeUniform` on `C = {1}` evaluate via
`ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)`. -/
theorem closeEval_fapake_C1_liftNet {α : Type} (keyLen : ℕ → ℕ) (κ : ℕ)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
        (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR)) α)
    (sF : APAKEState (List Bool)) :
    let F := corruptRouter ({1} : Finset (Fin 2)) ((fapakeUniform keyLen).toProtocol κ {1})
    Machine.closeEval (F.runFrom
        (liftNet (n := 2) (In := APAKEInput) (Out := APAKEOutput (List Bool)) prog) sF) =
      ProbOracleComp.runWith (fapakeC1RealStep keyLen κ) prog sF := by
  intro F
  erw [Machine.closeEval_runFrom]
  induction prog using ProbOracleComp.induction generalizing sF with
  | pure a =>
    erw [show liftNet (n := 2) (In := APAKEInput) (Out := APAKEOutput (List Bool))
        (pure a) = pure a from rfl,
      ProbOracleComp.runWith_pure]
  | sample_bind n k ih =>
    erw [show liftNet (n := 2) (In := APAKEInput) (Out := APAKEOutput (List Bool))
        (ProbOracleComp.sample (ProbComp.unifFin n) >>= k) =
        ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i => liftNet (k i) from rfl,
      ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
    exact congrArg ((ProbComp.unifFin n).eval.bind ·) (funext fun i => ih i sF)
  | query_bind nq k ih =>
    erw [show liftNet (n := 2) (In := APAKEInput) (Out := APAKEOutput (List Bool))
        (ProbOracleComp.query nq >>= k) =
        ProbOracleComp.query (.inr nq) >>= fun r => liftNet (k r) from rfl,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    exact congrArg ((fapakeC1RealStep keyLen κ nq sF).bind ·) (funext fun ⟨r, s1⟩ => ih r s1)

/-- Ideal-world execution unfolding of `stolenVerifierImpersonateEnv` against `fapakeUniform` on
`C = {1}` into four sequential `ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)` activations. -/
theorem eval_exec_fapake_stolenVerifier_eq
    (keyLen : ℕ → ℕ)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    let qFile : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ := .inr (.outer (.readPwdFile ⟨[]⟩))
    let qTest : List Bool → RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      fun rw => .inr (.sub 0 (.inr (.testPwd ⟨[]⟩ 0 rw)))
    let qNewKey : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.sub 0 (.inr (.newKey ⟨[]⟩ 0 (some { key := [], kcS := [], kcC := [] }))))
    let qDeliv : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.outer (.deliverClientConfirm ⟨[]⟩ []))
    (exec (fapakeUniform keyLen).toProtocol S {1} stolenVerifierImpersonateEnv κ z).eval =
      (S κ {1}).init.eval.bind fun sS =>
        (BitString.uniformList κ).bind fun pw =>
          (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ) (((S κ {1}).handle qFile).run sS)
            (fapakeC1StateOf κ pw none)).bind fun ⟨⟨rFile, sS₁⟩, sF₁⟩ =>
            let sF₁' := (fapakeOnInput 0 (.serverSession ⟨[]⟩ ⟨[]⟩) sF₁).2
            match rFile with
            | .inr (.inl (.pwdFile (some (_, rw)))) =>
              (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)
                (((S κ {1}).handle (qTest rw)).run sS₁) sF₁').bind fun ⟨⟨_, sS₂⟩, sF₂⟩ =>
                (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)
                  (((S κ {1}).handle qNewKey).run sS₂) sF₂).bind fun ⟨⟨_, sS₃⟩, sF₃⟩ =>
                  (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)
                    (((S κ {1}).handle qDeliv).run sS₃) sF₃).map fun ⟨_, sF₄⟩ =>
                    decide ((fapakeOnInput 0 (.poll ⟨[]⟩) sF₄).1 = some (.key []))
            | _ => PMF.pure false := by
  intro qFile qTest qNewKey qDeliv
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  let F := corruptRouter ({1} : Finset (Fin 2)) ((fapakeUniform keyLen).toProtocol κ {1})
  let LA := liftAdversary (n := 2) (In := APAKEInput) (Out := APAKEOutput (List Bool)) (S κ {1})
  let M := execMachine (fapakeUniform keyLen).toProtocol S κ {1}
  let mkF (sF : APAKEState (List Bool)) : F.State := sF
  let mkLA (sS : (S κ {1}).State) : LA.State := sS
  let mkM (sS : (S κ {1}).State) (sF : APAKEState (List Bool)) : M.State := (mkLA sS, mkF sF)
  have hrunS : ∀ (q : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (sS : (S κ {1}).State) (sF : APAKEState (List Bool)),
      Machine.closeEval ((M.handle (.inr q)).run (mkM sS sF)) =
        (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)
          (((S κ {1}).handle q).run sS) sF).map fun x => (x.1.1, mkM x.1.2 x.2) := by
    intro q sS sF
    change Machine.closeEval
      (Equiv.prodAssoc _ _ _ <$> F.runFrom (liftNet (((S κ {1}).handle q).run sS)) (mkF sF)) = _
    erw [Machine.closeEval_map, closeEval_fapake_C1_liftNet]
    rfl
  have hparty : ∀ (x : APAKEInput) (sSi : (S κ {1}).State) (sF : APAKEState (List Bool)),
      (M.handle (.inl (0, x))).run (mkM sSi sF) =
      pure ((fapakeOnInput 0 x sF).1, mkM sSi (fapakeOnInput 0 x sF).2) := by
    intro x sSi sF
    have hl : (LA.handle (.inl (0, x))).run (mkLA sSi) =
        (fun a => (a, mkLA sSi)) <$> ProbOracleComp.query
          (spec := protocolSpec 2 APAKEInput (APAKEOutput (List Bool))
            (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
            (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR)) (.inl (0, x)) :=
      (StateT.run_lift _ _).trans (bind_pure_comp _ _)
    have hrc : (F.handle (.inl (0, x))).run (mkF sF) =
        pure ((fapakeOnInput 0 x sF).1, mkF (fapakeOnInput 0 x sF).2) := by
      simp [F, mkF, corruptRouter, IdealFunctionality.toProtocol, fapakeUniform, fapake,
        StateT.run, h01, ProbOracleComp.sample_pure]
    change Equiv.prodAssoc _ _ _ <$>
      F.runFrom ((LA.handle (.inl (0, x))).run (mkLA sSi)) (mkF sF) = _
    rw [hl, Machine.runFrom_map, Machine.runFrom_query, hrc]
    simp only [mkM, map_pure]
    rfl
  have hstepS : ∀ {α : Type} (q : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (k : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR →
        ProbOracleComp (execSpec 2 APAKEInput (APAKEOutput (List Bool))
          (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)) α)
      (sS : (S κ {1}).State) (sF : APAKEState (List Bool)),
      PMF.map Prod.fst (Machine.closeEval
        (M.runFrom (ProbOracleComp.query (.inr q) >>= k) (mkM sS sF))) =
        (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ) (((S κ {1}).handle q).run sS) sF).bind
          fun ⟨⟨r, sS'⟩, sF'⟩ =>
            PMF.map Prod.fst (Machine.closeEval (M.runFrom (k r) (mkM sS' sF'))) := by
    intro α q k sS sF
    rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hrunS q,
      PMF.map_bind, PMF.bind_map]
    rfl
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have hMinit : M.init.eval =
      (S κ {1}).init.eval.map fun sS =>
        mkM sS { secParam := κ, serverCorrupt := false, clientCorrupt := true } := by
    simp [M, mkM, mkLA, mkF, LA, F, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, IdealFunctionality.toProtocol, fapakeUniform, fapake, PMF.map]
  change M.init.eval.bind (fun st => PMF.map Prod.fst (Machine.closeEval
    (M.runFrom (stolenVerifierImpersonateEnv κ z) st))) = _
  rw [hMinit, PMF.bind_map]
  refine congrArg ((S κ {1}).init.eval.bind ·) (funext fun sS => ?_)
  dsimp only [Function.comp_def, stolenVerifierImpersonateEnv]
  rw [Machine.runFrom_sample_bind, Machine.closeEval_bind, Machine.closeEval_sample,
    BitString.eval_uniformBits, PMF.map_bind]
  refine congrArg ((BitString.uniformList κ).bind ·) (funext fun pw => ?_)
  have hstep23 : (fapakeOnInput 0 (.compromiseFile ⟨[]⟩)
      (fapakeOnInput 0 (.storePwdFile ⟨[]⟩ pw)
        { secParam := κ, serverCorrupt := false, clientCorrupt := true }).2).2 =
      fapakeC1StateOf κ pw none := by
    simp [fapakeOnInput, fapakeC1StateOf, APAKEState.isCorrupt, APAKEState.getFile,
      APAKEState.setFile, upsertAssoc]
  rw [Machine.runFrom_query_bind_of_pure M (hparty _ _ _),
    Machine.runFrom_query_bind_of_pure M (hparty _ _ _), hstep23, hstepS qFile]
  refine congrArg ((ProbOracleComp.runWith _ _ _).bind ·) (funext fun ⟨⟨rFile, sS₁⟩, sF₁⟩ => ?_)
  dsimp only
  rw [Machine.runFrom_query_bind_of_pure M (hparty _ _ _)]
  rcases rFile with _ | (nr | _) <;>
    try solve | simp [Machine.runFrom_pure, Machine.closeEval_pure]
  rcases nr with (_ | ⟨_, rw⟩) | _ | _ | _ <;>
    try solve | simp [Machine.runFrom_pure, Machine.closeEval_pure]
  rw [hstepS (qTest rw)]
  refine congrArg ((ProbOracleComp.runWith _ _ _).bind ·) (funext fun ⟨⟨_, sS₂⟩, sF₂⟩ => ?_)
  dsimp only
  rw [hstepS qNewKey]
  refine congrArg ((ProbOracleComp.runWith _ _ _).bind ·) (funext fun ⟨⟨_, sS₃⟩, sF₃⟩ => ?_)
  dsimp only
  rw [hstepS qDeliv]
  refine congrArg ((ProbOracleComp.runWith _ _ _).bind ·) (funext fun ⟨⟨_, sS₄⟩, sF₄⟩ => ?_)
  dsimp only
  rw [Machine.runFrom_query_bind_of_pure M (hparty _ _ _)]
  simp [Machine.runFrom_pure, Machine.closeEval_pure]

/-- Password-blind transition kernel for `fapakeUniform` on `C = {1}` tracking extracted password
guesses in a watched list. -/
@[expose] noncomputable def fapakeC1BlindStep
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
    (st : BlindC1State × List (List Bool)) :
    PMF (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
      (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) q ×
      (BlindC1State × List (List Bool))) :=
  let ((r, st'), mw) := blindFapakeC1Step q st.1
  PMF.pure (r, (st', match mw with | some w => w :: st.2 | none => st.2))

/-- Support characterization of `fapakeC1BlindStep`: each step adds at most one watched password and
preserves all previously watched passwords. -/
theorem mem_support_fapakeC1BlindStep
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
    (st : BlindC1State) (ws : List (List Bool))
    (r : netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
      (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) q)
    (st' : BlindC1State) (ws' : List (List Bool))
    (hm : (r, (st', ws')) ∈ (fapakeC1BlindStep q (st, ws)).support) :
    ws'.length ≤ ws.length + 1 ∧ (∀ pw, pw ∈ ws → pw ∈ ws') := by
  dsimp only [fapakeC1BlindStep] at hm
  supp_cases hm
  cases (blindFapakeC1Step q st).2 with
  | none => exact ⟨Nat.le_succ _, fun _ h => h⟩
  | some w => exact ⟨le_rfl, fun _ h => List.mem_cons_of_mem w h⟩

/-- Single-activation identical-until-bad coupling between `fapakeC1RealStep` and
`fapakeC1BlindStep` for any `fapakeUniform` adversary program on `C = {1}`. -/
theorem runWith_fapakeC1_le_blind {α : Type} (keyLen : ℕ → ℕ) (κ : ℕ) (pw : List Bool)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
        (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR)) α)
    (st : BlindC1State) (ws : List (List Bool))
    (contR : α × APAKEState (List Bool) → PMF Bool)
    (contB : α × (BlindC1State × List (List Bool)) → PMF Bool)
    (hcont : ∀ a st' ws', pw ∉ ws' →
      contR (a, fapakeC1StateOf κ pw st') true ≤ contB (a, (st', ws')) true)
    (hone : ∀ a st' ws', pw ∈ ws' → contB (a, (st', ws')) true = 1) :
    ((ProbOracleComp.runWith (fapakeC1RealStep keyLen κ) prog (fapakeC1StateOf κ pw st)).bind
        contR) true ≤
      ((ProbOracleComp.runWith fapakeC1BlindStep prog (st, ws)).bind contB) true := by
  refine runWith_le_blind_with_watched pw (fapakeC1RealStep keyLen κ) fapakeC1BlindStep
    (fun sR st0 => sR = fapakeC1StateOf κ pw st0)
    (fun nq st0 ws0 r st1 ws1 hm hmem => (mem_support_fapakeC1BlindStep nq st0 ws0 r st1 ws1 hm).2
      pw hmem)
    (fun nq sR st0 ws0 hrel _ => by
      subst hrel
      by_cases hhit : (blindFapakeC1Step nq st0).2 = some pw
      · exact .inl fun r st1 ws1 hm => by
          dsimp only [fapakeC1BlindStep] at hm
          supp_cases hm
          rw [hhit]
          exact List.mem_cons_self
      · refine .inr ⟨fun _ => ((blindFapakeC1Step nq st0).1.2,
            match (blindFapakeC1Step nq st0).2 with | some w => w :: ws0 | none => ws0),
          fun r sR' hm => ?_, ?_⟩
        · have hst := handle_corruptRouter_fapake_C1_match keyLen κ pw nq st0 hhit
          have hm' : (r, sR') ∈ (PMF.pure
              ((blindFapakeC1Step nq st0).1.1,
                fapakeC1StateOf κ pw (blindFapakeC1Step nq st0).1.2)).support :=
            hst ▸ hm
          supp_cases hm'
          rfl
        · have hst := handle_corruptRouter_fapake_C1_match keyLen κ pw nq st0 hhit
          dsimp only [fapakeC1RealStep, fapakeC1BlindStep] at hst ⊢
          erw [hst, PMF.pure_map])
    prog contR contB
    (fun a sR st0 ws0 hrel hnot => by subst hrel; exact hcont a st0 ws0 hnot) hone
    (fapakeC1StateOf κ pw st) st ws rfl

/-- Password-blind transition of `BlindC1State` when honest server `0` opens session `⟨[]⟩`. -/
@[expose] def openBlindServerC1 : BlindC1State → BlindC1State
  | none => some (false, false)
  | some x => some x

/-- Password-blind four-activation tail of `stolenVerifierImpersonateEnv` against `fapakeUniform`
on `C = {1}`, returning the final watched-password list. -/
@[expose] noncomputable def fapakeC1BlindTail
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (rFile : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)
    (sS₁ : (S κ {1}).State) (st₁ : BlindC1State) (ws₁ : List (List Bool)) :
    PMF (Unit × List (List Bool)) :=
  match rFile with
  | .inr (.inl (.pwdFile (some (_, rw)))) =>
    let qTest : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.sub 0 (.inr (.testPwd ⟨[]⟩ 0 rw)))
    let qNewKey : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.sub 0 (.inr (.newKey ⟨[]⟩ 0 (some { key := [], kcS := [], kcC := [] }))))
    let qDeliv : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.outer (.deliverClientConfirm ⟨[]⟩ []))
    (ProbOracleComp.runWith fapakeC1BlindStep (((S κ {1}).handle qTest).run sS₁)
      (openBlindServerC1 st₁, ws₁)).bind fun ⟨⟨_, sS₂⟩, st₂, ws₂⟩ =>
      (ProbOracleComp.runWith fapakeC1BlindStep (((S κ {1}).handle qNewKey).run sS₂)
        (st₂, ws₂)).bind fun ⟨⟨_, sS₃⟩, st₃, ws₃⟩ =>
        (ProbOracleComp.runWith fapakeC1BlindStep (((S κ {1}).handle qDeliv).run sS₃)
          (st₃, ws₃)).map fun ⟨_, _, ws₄⟩ => ((), ws₄)
  | _ => PMF.pure ((), ws₁)

/-- Password-blind four-activation chain of `stolenVerifierImpersonateEnv` against `fapakeUniform`
on `C = {1}`, collecting all offline and online password guesses made by `S`. -/
@[expose] noncomputable def fapakeC1BlindChain
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (sS : (S κ {1}).State) : PMF (Unit × List (List Bool)) :=
  let qFile : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ := .inr (.outer (.readPwdFile ⟨[]⟩))
  (ProbOracleComp.runWith fapakeC1BlindStep (((S κ {1}).handle qFile).run sS)
    (none, [])).bind fun ⟨⟨rFile, sS₁⟩, st₁, ws₁⟩ => fapakeC1BlindTail S κ rFile sS₁ st₁ ws₁

/-- Every watched-password list emitted by `fapakeC1BlindChain` for a `pS`-bounded simulator `S`
has length at most `4 * pS.eval κ`. -/
theorem fapakeC1BlindChain_watched_length_le
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) (κ : ℕ) (sS : (S κ {1}).State)
    (u : Unit) (wsF : List (List Bool))
    (hm : (u, wsF) ∈ (fapakeC1BlindChain S κ sS).support) :
    wsF.length ≤ 4 * pS.eval κ := by
  dsimp only [fapakeC1BlindChain] at hm
  supp_cases hm with ⟨⟨⟨rFile, sS₁⟩, st₁, ws₁⟩, hm₁, hrest⟩
  have hlStep := fun q st0 w0 r st1 w1 h =>
    (mem_support_fapakeC1BlindStep q st0 w0 r st1 w1 h).1
  have hl₁ : ws₁.length ≤ pS.eval κ := by
    simpa using runWith_watched_length_le fapakeC1BlindStep hlStep
      (((S κ {1}).handle _).run sS) ((hS κ {1}).2 _ sS) none [] hm₁
  rcases rFile with _ | (nr | _)
  · dsimp only [fapakeC1BlindTail] at hrest
    supp_cases hrest
    omega
  · rcases nr with (_ | ⟨_, rw⟩) | _ | _ | _
    · dsimp only [fapakeC1BlindTail] at hrest
      supp_cases hrest
      omega
    · dsimp only [fapakeC1BlindTail] at hrest
      supp_cases hrest with ⟨⟨⟨_, sS₂⟩, st₂, ws₂⟩, hm₂, hrest₂⟩
      rcases hrest₂ with ⟨⟨⟨_, sS₃⟩, st₃, ws₃⟩, hm₃, ⟨⟨_, sS₄⟩, st₄, ws₄⟩, hm₄, rfl⟩
      have hl₂ := runWith_watched_length_le fapakeC1BlindStep hlStep
        (((S κ {1}).handle _).run sS₁) ((hS κ {1}).2 _ sS₁) (openBlindServerC1 st₁) ws₁ hm₂
      have hl₃ := runWith_watched_length_le fapakeC1BlindStep hlStep
        (((S κ {1}).handle _).run sS₂) ((hS κ {1}).2 _ sS₂) st₂ ws₂ hm₃
      have hl₄ := runWith_watched_length_le fapakeC1BlindStep hlStep
        (((S κ {1}).handle _).run sS₃) ((hS κ {1}).2 _ sS₃) st₃ ws₃ hm₄
      dsimp only
      omega
    · dsimp only [fapakeC1BlindTail] at hrest
      supp_cases hrest
      omega
    · dsimp only [fapakeC1BlindTail] at hrest
      supp_cases hrest
      omega
    · dsimp only [fapakeC1BlindTail] at hrest
      supp_cases hrest
      omega
  · dsimp only [fapakeC1BlindTail] at hrest
    supp_cases hrest
    omega

/-- Per-password coupling: for every fixed password `pw`, the four-activation real execution of
`stolenVerifierImpersonateEnv` against `fapakeUniform` on `C = {1}` outputs `true` with probability
at most the probability that `pw` appears in the watched list of `fapakeC1BlindChain`. -/
theorem fapakeC1_real_le_blindChain
    (keyLen : ℕ → ℕ)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (sS : (S κ {1}).State) (pw : List Bool) :
    let qFile : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ := .inr (.outer (.readPwdFile ⟨[]⟩))
    let qTest : List Bool → RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      fun rw => .inr (.sub 0 (.inr (.testPwd ⟨[]⟩ 0 rw)))
    let qNewKey : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.sub 0 (.inr (.newKey ⟨[]⟩ 0 (some { key := [], kcS := [], kcC := [] }))))
    let qDeliv : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.outer (.deliverClientConfirm ⟨[]⟩ []))
    ((ProbOracleComp.runWith (fapakeC1RealStep keyLen κ) (((S κ {1}).handle qFile).run sS)
      (fapakeC1StateOf κ pw none)).bind fun ⟨⟨rFile, sS₁⟩, sF₁⟩ =>
      let sF₁' := (fapakeOnInput 0 (.serverSession ⟨[]⟩ ⟨[]⟩) sF₁).2
      match rFile with
      | .inr (.inl (.pwdFile (some (_, rw)))) =>
        (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)
          (((S κ {1}).handle (qTest rw)).run sS₁) sF₁').bind fun ⟨⟨_, sS₂⟩, sF₂⟩ =>
          (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)
            (((S κ {1}).handle qNewKey).run sS₂) sF₂).bind fun ⟨⟨_, sS₃⟩, sF₃⟩ =>
            (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)
              (((S κ {1}).handle qDeliv).run sS₃) sF₃).map fun ⟨_, sF₄⟩ =>
              decide ((fapakeOnInput 0 (.poll ⟨[]⟩) sF₄).1 = some (.key []))
      | _ => PMF.pure false) true ≤
    ((fapakeC1BlindChain S κ sS).bind fun x =>
      if pw ∈ x.2 then PMF.pure true else PMF.pure false) true := by
  intro qFile qTest qNewKey qDeliv
  let chk (ws : List (List Bool)) : PMF Bool :=
    if pw ∈ ws then PMF.pure true else PMF.pure false
  have honeStep : ∀ q' sS' st' ws' (cB : _ → PMF Bool),
      (∀ a st1 ws1, pw ∈ ws1 → cB (a, (st1, ws1)) true = 1) → pw ∈ ws' →
      ((ProbOracleComp.runWith fapakeC1BlindStep
        (((S κ {1}).handle q').run sS') (st', ws')).bind cB) true = 1 :=
    fun q' sS' st' ws' cB hc hmem =>
      runWith_bind_eq_one_of_mem pw fapakeC1BlindStep
        (fun nq s0 w0 r s1 w1 hm h =>
          (mem_support_fapakeC1BlindStep nq s0 w0 r s1 w1 hm).2 pw h)
        cB hc _ st' ws' hmem
  let r4 (sS₃ : (S κ {1}).State) (sF₃ : APAKEState (List Bool)) : PMF Bool :=
    (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ) (((S κ {1}).handle qDeliv).run sS₃)
      sF₃).map fun ⟨_, sF₄⟩ => decide ((fapakeOnInput 0 (.poll ⟨[]⟩) sF₄).1 = some (.key []))
  let b4 (sS₃ : (S κ {1}).State) (st₃ : BlindC1State) (ws₃ : List (List Bool)) : PMF Bool :=
    (ProbOracleComp.runWith fapakeC1BlindStep (((S κ {1}).handle qDeliv).run sS₃)
      (st₃, ws₃)).bind fun x => chk x.2.2
  let r3 (sS₂ : (S κ {1}).State) (sF₂ : APAKEState (List Bool)) : PMF Bool :=
    (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ) (((S κ {1}).handle qNewKey).run sS₂)
      sF₂).bind fun ⟨⟨_, sS₃⟩, sF₃⟩ => r4 sS₃ sF₃
  let b3 (sS₂ : (S κ {1}).State) (st₂ : BlindC1State) (ws₂ : List (List Bool)) : PMF Bool :=
    (ProbOracleComp.runWith fapakeC1BlindStep (((S κ {1}).handle qNewKey).run sS₂)
      (st₂, ws₂)).bind fun ⟨⟨_, sS₃⟩, st₃, ws₃⟩ => b4 sS₃ st₃ ws₃
  have h8 : ∀ sS₃ st₃ ws₃, r4 sS₃ (fapakeC1StateOf κ pw st₃) true ≤ b4 sS₃ st₃ ws₃ true :=
    fun sS₃ st₃ ws₃ => runWith_fapakeC1_le_blind keyLen κ pw _ st₃ ws₃ _ _ (fun _ st₄ _ _ => by
      rcases st₄ with _ | ⟨_, _ | _⟩ <;>
        simp [fapakeC1StateOf, fapakeOnInput, APAKEState.isCorrupt, APAKEState.getRecord])
      (fun _ _ _ hmem => by simp [chk, hmem])
  have h7 : ∀ sS₂ st₂ ws₂, r3 sS₂ (fapakeC1StateOf κ pw st₂) true ≤ b3 sS₂ st₂ ws₂ true :=
    fun sS₂ st₂ ws₂ =>
      runWith_fapakeC1_le_blind keyLen κ pw _ st₂ ws₂ _ _ (fun ⟨_, sS₃⟩ st₃ ws₃ _ => h8 sS₃ st₃ ws₃)
        (fun ⟨_, sS₃⟩ st₃ ws₃ hmem =>
          honeStep qDeliv sS₃ st₃ ws₃ _ (fun _ _ _ h => by simp [chk, h]) hmem)
  have h6 : ∀ sS₁ rw st₁ ws₁,
      ((ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)
        (((S κ {1}).handle (qTest rw)).run sS₁) (fapakeC1StateOf κ pw st₁)).bind
        fun ⟨⟨_, sS₂⟩, sF₂⟩ => r3 sS₂ sF₂) true ≤
      ((ProbOracleComp.runWith fapakeC1BlindStep
        (((S κ {1}).handle (qTest rw)).run sS₁) (st₁, ws₁)).bind
        fun ⟨⟨_, sS₂⟩, st₂, ws₂⟩ => b3 sS₂ st₂ ws₂) true := fun sS₁ rw st₁ ws₁ =>
    runWith_fapakeC1_le_blind keyLen κ pw _ st₁ ws₁ _ _ (fun ⟨_, sS₂⟩ st₂ ws₂ _ => h7 sS₂ st₂ ws₂)
      (fun ⟨_, sS₂⟩ st₂ ws₂ hmem => honeStep qNewKey sS₂ st₂ ws₂ _
        (fun ⟨_, sS₃⟩ st₃ ws₃ h => honeStep qDeliv sS₃ st₃ ws₃ _
          (fun _ _ _ h' => by simp [chk, h']) h) hmem)
  have hserver : ∀ st₁, (fapakeOnInput 0 (.serverSession ⟨[]⟩ ⟨[]⟩)
      (fapakeC1StateOf κ pw st₁)).2 = fapakeC1StateOf κ pw (openBlindServerC1 st₁) := fun st₁ => by
    rcases st₁ with _ | ⟨i1, a1⟩ <;>
      simp [openBlindServerC1, fapakeOnInput, fapakeC1StateOf, APAKEState.isCorrupt,
        APAKEState.getFile, APAKEState.getRecord, APAKEState.setRecord, upsertAssoc]
  simpa only [fapakeC1BlindChain, PMF.bind_bind] using
    runWith_fapakeC1_le_blind keyLen κ pw (((S κ {1}).handle qFile).run sS) none [] _
      (fun ⟨⟨rFile, sS₁⟩, st₁, ws₁⟩ => (fapakeC1BlindTail S κ rFile sS₁ st₁ ws₁).bind fun x =>
        chk x.2)
      (fun ⟨rFile, sS₁⟩ st₁ ws₁ _ => by
        rcases rFile with _ | (nr | _) <;> try solve | simp
        rcases nr with (_ | ⟨_, rw⟩) | _ | _ | _ <;> try solve | simp
        dsimp only [fapakeC1BlindTail]
        rw [hserver st₁]
        simp only [pmf_norm]
        exact h6 sS₁ rw (openBlindServerC1 st₁) ws₁)
      (fun ⟨rFile, sS₁⟩ st₁ ws₁ hmem => by
        rcases rFile with _ | (nr | _) <;> try solve | simp [fapakeC1BlindTail, chk, hmem]
        rcases nr with (_ | ⟨_, rw⟩) | _ | _ | _ <;>
          try solve | simp [fapakeC1BlindTail, chk, hmem]
        dsimp only [fapakeC1BlindTail]
        simp only [pmf_norm]
        exact honeStep (qTest rw) sS₁ (openBlindServerC1 st₁) ws₁ _
          (fun ⟨_, sS₂⟩ st₂ ws₂ h => honeStep qNewKey sS₂ st₂ ws₂ _
            (fun ⟨_, sS₃⟩ st₃ ws₃ h' => honeStep qDeliv sS₃ st₃ ws₃ _
              (fun _ _ _ h'' => by simp [chk, h'']) h') h) hmem)

/-- Ideal-world upper bound for `stolenVerifierImpersonateEnv`: against `fapakeUniform` on
`C = {1}`, every `pS`-bounded simulator causes honest server `0` to output `key []` with
probability at most `4 * pS.eval κ / 2 ^ κ`. -/
theorem eval_exec_fapake_stolenVerifier_le
    (keyLen : ℕ → ℕ)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) (κ : ℕ) (z : List Bool) :
    (exec (fapakeUniform keyLen).toProtocol S {1} stolenVerifierImpersonateEnv κ z).eval true ≤
      (((4 * pS.eval κ : ℕ) : ℝ≥0∞) / 2 ^ κ) := by
  rw [eval_exec_fapake_stolenVerifier_eq keyLen S κ z, PMF.bind_apply]
  refine (tsum_le_tsum
      (g := fun sS => (S κ {1}).init.eval sS * (((4 * pS.eval κ : ℕ) : ℝ≥0∞) / 2 ^ κ))
      fun sS => mul_le_mul_right ?_ _).trans ?_
  · refine (?_ : _ ≤ ((BitString.uniformList κ).bind fun pw =>
        (fapakeC1BlindChain S κ sS).bind fun x =>
          if pw ∈ x.2 then PMF.pure true else PMF.pure false) true).trans ?_
    · rw [PMF.bind_apply, PMF.bind_apply]
      exact tsum_le_tsum fun pw =>
        mul_le_mul_right (by simpa only using fapakeC1_real_le_blindChain keyLen S κ sS pw) _
    · have hfin := bind_uniformList_blind_le κ (4 * pS.eval κ) 0 (fapakeC1BlindChain S κ sS)
        (fun _ _ => PMF.pure false) (fapakeC1BlindChain_watched_length_le S hS κ sS)
        (fun _ _ _ _ _ => by simp)
      rw [add_zero] at hfin
      exact hfin
  · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Quantitative lower bound on the stolen-verifier distinguishing advantage of
`stolenVerifierImpersonateEnv`: `1 ≤ advantage + 4 * pS.eval κ / 2 ^ κ`. -/
theorem advantage_pakeToApakeLocal_stolenVerifier_ge
    (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) (κ : ℕ) (z : List Bool) :
    (1 : ℝ≥0) ≤
      advantage (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
        (fapakeUniform keyLen).toProtocol (dummyAdversary 2 _ _) S {1}
        stolenVerifierImpersonateEnv κ z +
      ((4 * pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  simpa only [advantage, add_zero] using one_le_advantage_add_div_pow (c := 0)
    (eval_exec_pakeToApakeLocal_stolenVerifier saltLen outLen keyLen kcLen κ z)
    (by simpa only [ENNReal.coe_zero, add_zero] using
      eval_exec_fapake_stolenVerifier_le keyLen S hS κ z)

/-- **Stolen-verifier client-to-server separation:** bare salted-hash `pakeToApakeLocalProtocol`
without asymmetric client authentication does not UC-realize unmodified `fapakeUniform`. -/
theorem not_realizes_pakeToApakeLocal_fapake
    (saltLen outLen keyLen kcLen : ℕ → ℕ) :
    ¬ Realizes (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
        (fapakeUniform keyLen) := by
  intro hreal
  obtain ⟨S, pS, hS, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν, hadv⟩ := hsim 9
  refine not_negligible_of_eventually_one_le (p := 4 * pS) (c := (0 : ℝ≥0)) (by norm_num)
    (Filter.Eventually.of_forall fun κ => ?_) hν
  calc
    (1 : ℝ≥0) ≤
        advantage (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
          (fapakeUniform keyLen).toProtocol (dummyAdversary 2 _ _) S {1}
          stolenVerifierImpersonateEnv κ [] +
        ((4 * pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ :=
      advantage_pakeToApakeLocal_stolenVerifier_ge saltLen outLen keyLen kcLen S hS κ []
    _ ≤ ν κ + (((4 * pS).eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ + 0 := by
      simp only [add_zero, Polynomial.eval_mul, Polynomial.eval_ofNat]
      have ha := hadv {1} stolenVerifierImpersonateEnv stolenVerifierImpersonateEnv_polyBounded
        κ []
      gcongr

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

end
