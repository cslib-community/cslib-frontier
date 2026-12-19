/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC
public import CslibFrontier.Crypto.Game.MultiUser.Schemes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Tight Multi-User Authenticated Encryption Composition for Encrypt-then-MAC

This module proves the **tight** multi-user AEAD composition theorem for generic Encrypt-then-MAC
(`encryptThenMAC E M hctLen`), showing that composing a multi-user IND-CPA symmetric cipher `E`
with a multi-user SUF-CMA MAC `M` yields multi-user authenticated encryption (`AEAD-MU`) with
**no additional `users n` security loss** beyond the component multi-user security bounds:

$$\mathrm{Adv}_{\mathrm{IND\text{-}CPA\text{-}MU}}(\mathrm{EtM}, A) +
  \Pr[\mathrm{INT\text{-}CTXT\text{-}MU}(\mathrm{EtM}, B)] \le
  \mathrm{Adv}_{\mathrm{IND\text{-}CPA\text{-}MU}}(E, R_{\mathrm{CPA}}(A)) +
  \Pr[\mathrm{SUF\text{-}CMA\text{-}MU}(M, R_{\mathrm{MAC}}(B))].$$

Both multi-user reductions (`etmMUToCPAMUAdversary` and `etmMUToMACMUForger`) are stateless open
handlers (`ProbOracleComp.simulate`) with explicit `1:1` external query preservation and explicit
strict oracle-PPT certificates.

## Main definitions

* `Cslib.Crypto.etmMUToCPAMUHandler`, `Cslib.Crypto.etmMUToCPAMUAdversary`: tight multi-user
  IND-CPA reduction from `encryptThenMAC E M hctLen` to `E`.
* `Cslib.Crypto.etmMUToMACMUHandler`, `Cslib.Crypto.etmMUToMACMUForger`: tight multi-user
  INT-CTXT reduction from `encryptThenMAC E M hctLen` to `M`.

## Main results

* `Cslib.Crypto.isQueryBounded_etmMUToCPAMUAdversary`,
  `Cslib.Crypto.isOraclePPT_etmMUToCPAMUAdversary`,
  `Cslib.Crypto.eval_cpaMUGame_encryptThenMAC`,
  `Cslib.Crypto.advantage_cpaMUGame_encryptThenMAC_eq`: exact factor-1 multi-user IND-CPA
  reduction for `encryptThenMAC`.
* `Cslib.Crypto.isQueryBounded_etmMUToMACMUForger`,
  `Cslib.Crypto.isOraclePPT_etmMUToMACMUForger`,
  `Cslib.Crypto.succProbability_ciMUGame_encryptThenMAC_le`: exact factor-1 multi-user
  INT-CTXT-to-SUF-CMA reduction for `encryptThenMAC`.
* `Cslib.Crypto.aeadMU_encryptThenMAC_le`: combined tight `ℝ≥0` multi-user AEAD composition bound
  with zero extra `users n` factor.
* `Cslib.Crypto.indcpaMU_encryptThenMAC`, `Cslib.Crypto.ciphertextIntegrityMU_encryptThenMAC`,
  `Cslib.Crypto.authenticatedEncryptionMU_encryptThenMAC`,
  `Cslib.Crypto.authenticatedEncryptionMU_encryptThenMAC_of_single`: asymptotic multi-user AEAD
  composition theorems from both multi-user and single-user component assumptions.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Independent Key-Pair Replication Helper -/

private theorem eval_replicate_pair {α β γ : Type} (p : ProbComp α) (q : ProbComp β)
    (combine : α → β → γ) (m : ℕ) :
    ProbComp.eval (OracleComp.replicate m (do
        let a ← p
        let b ← q
        return combine a b)) =
      (ProbComp.eval (OracleComp.replicate m p)).bind fun xs =>
        (ProbComp.eval (OracleComp.replicate m q)).map fun ys =>
          List.zipWith combine xs ys := by
  induction m with
  | zero =>
    simp [OracleComp.replicate_zero, pmf_norm]
  | succ m ih =>
    simp only [OracleComp.replicate_succ, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, ih, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.bind_map,
      Function.comp_def]
    congr 1 with a : 1
    rw [PMF.bind_comm]
    congr 1 with xs : 1
    simp only [PMF.map_comp, Function.comp_def, List.zipWith_cons_cons]

private theorem list_getD_zipWith {α β γ : Type*} (f : α → β → γ) (xs : List α) (ys : List β)
    (da : α) (db : β) (dc : γ) (hxy : xs.length = ys.length) {u : ℕ} (hu : u < xs.length) :
    (List.zipWith f xs ys).getD u dc = f (xs.getD u da) (ys.getD u db) := by
  have hy : u < ys.length := hxy ▸ hu
  simp [List.getD_eq_getElem?_getD, hu, hy]

/-! ### 1. Tight Multi-User IND-CPA Reduction for `encryptThenMAC` -/

/-- Open oracle handler for the tight multi-user IND-CPA reduction of `encryptThenMAC`: given
independent MAC keys `macKeys` for all `users n` users, forwards each admitted framed query
`(u, encPair m₀ m₁)` to `E`'s multi-user CPA oracle, truncates the reply `c` to `ctBound n`,
authenticates `c` under user `u`'s MAC key, and returns `encProd encBits encBits (c, tag)`. -/
@[expose] noncomputable def etmMUToCPAMUHandler (M : MACScheme) (users ctBound : ℕ → ℕ) (n : ℕ)
    (macKeys : List (List Bool)) (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let decoded := decodeMURequest req.2
  let m0 := undelimit decoded.2
  let m1 := dropDelimited decoded.2
  if decoded.1 < users n && SymmetricCipher.cpaPairValid n m0 m1 then do
    let c ← List.take (ctBound n) <$> ProbOracleComp.query ((), encMURequest decoded)
    let tag ← ProbOracleComp.sample (M.sign (macKeys.getD decoded.1 []) c)
    return encProd encBits encBits (c, tag)
  else
    pure []

/-- Tight multi-user IND-CPA reduction `etmMUToCPAMUAdversary`: samples `users n` independent MAC
keys and runs `adversary n []` against `etmMUToCPAMUHandler`. -/
@[expose] noncomputable def etmMUToCPAMUAdversary (M : MACScheme) (users ctBound : ℕ → ℕ)
    (adversary : OracleDistinguisher) : OracleDistinguisher :=
  fun n _ => do
    let macKeys ← ProbOracleComp.sample (OracleComp.replicate (users n) (M.keyGen n))
    ProbOracleComp.simulate (etmMUToCPAMUHandler M users ctBound n macKeys) (adversary n [])

/-- `etmMUToCPAMUAdversary` preserves external query budgets `1:1`. -/
theorem isQueryBounded_etmMUToCPAMUAdversary (M : MACScheme) (users ctBound : ℕ → ℕ)
    {adversary : OracleDistinguisher} {n budget : ℕ} {aux : List Bool}
    (hA : (adversary n []).IsQueryBounded budget) :
    (etmMUToCPAMUAdversary M users ctBound adversary n aux).IsQueryBounded budget := by
  refine ProbOracleComp.isCostBounded_sample_bind fun macKeys => ?_
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) hA
  cases q with
  | inl m =>
    exact ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin m)
  | inr req =>
    simp only [OracleComp.sumHandler, Sum.elim_inr, etmMUToCPAMUHandler]
    split_ifs
    · have h1 : (List.take (ctBound n) <$>
          ProbOracleComp.query ((), encMURequest (decodeMURequest req.2)) :
            FunctionOracleComp Unit (List Bool)).IsQueryBounded 1 :=
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
      have h2 : ∀ c, (do
          let tag ← ProbOracleComp.sample (M.sign (macKeys.getD (decodeMURequest req.2).1 []) c)
          return encProd encBits encBits (c, tag) :
            FunctionOracleComp Unit (List Bool)).IsQueryBounded 0 := fun c =>
        ProbOracleComp.isCostBounded_sample_bind fun _ => OracleComp.IsCostBounded.pure _ 0
      simpa only [Nat.add_zero] using OracleComp.IsCostBounded.bind h1 h2
    · exact OracleComp.IsCostBounded.pure _ 1

private structure EtMCPAMUCaller where
  secParam : ℕ
  macKeys : List (List Bool)

private enc_structure encEtMCPAMUCaller : EtMCPAMUCaller where
  secParam : encUnary,
  macKeys : (encList encBits)

private structure EtMCPAMUCall where
  caller : EtMCPAMUCaller
  word : List Bool

private enc_structure encEtMCPAMUCall : EtMCPAMUCall where
  caller : encEtMCPAMUCaller,
  word : encBits

/-- Explicit strict oracle-PPT certificate for `etmMUToCPAMUAdversary`. -/
theorem isOraclePPT_etmMUToCPAMUAdversary (M : MACScheme) {users ctBound : ℕ → ℕ}
    {adversary : OracleDistinguisher}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary)
    (hA : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (etmMUToCPAMUAdversary M users ctBound adversary) := by
  have hquery : IsOraclePPTOn (Operation := Unit) encEtMCPAMUCall encBits
      (fun c : EtMCPAMUCall =>
        List.take (ctBound c.caller.secParam) <$>
          ProbOracleComp.query ((), encMURequest (decodeMURequest c.word))) :=
    IsOraclePPTOn.query_take ()
      (by realize_ppt [encMURequest, decodeMURequest])
      (by realize_ppt)
  have hcont : IsOraclePPTOn (Operation := Unit) (encProd encEtMCPAMUCall encBits) encBits
      (fun p : EtMCPAMUCall × List Bool => do
        let tag ← ProbOracleComp.sample
          (M.sign (p.1.caller.macKeys.getD (decodeMURequest p.1.word).1 []) p.2)
        return encProd encBits encBits (p.2, tag)) := by
    have hsign : IsPPTOn (encProd encEtMCPAMUCall encBits) encBits
        (fun p : EtMCPAMUCall × List Bool =>
          M.sign (p.1.caller.macKeys.getD (decodeMURequest p.1.word).1 []) p.2) := by
      realize_ppt [decodeMURequest]
    have hret : ComputableInPolyTime
        (fun q : (EtMCPAMUCall × List Bool) × List Bool =>
          encProd encBits encBits (q.1.2, q.2))
        (encProd (encProd encEtMCPAMUCall encBits) encBits) encBits := by
      realize_ppt
    exact (hsign.isOraclePPTOn (Operation := Unit)).bind_with hret.isOraclePPTOn
  have hbranch : IsOraclePPTOn (Operation := Unit) encEtMCPAMUCall encBits
      (fun c : EtMCPAMUCall => do
        let c' ← List.take (ctBound c.caller.secParam) <$>
          ProbOracleComp.query ((), encMURequest (decodeMURequest c.word))
        let tag ← ProbOracleComp.sample
          (M.sign (c.caller.macKeys.getD (decodeMURequest c.word).1 []) c')
        return encProd encBits encBits (c', tag)) :=
    hquery.bind_with hcont
  have hhandlerCall : IsOraclePPTOn (Operation := Unit) encEtMCPAMUCall encBits
      (fun c : EtMCPAMUCall =>
        etmMUToCPAMUHandler M users ctBound c.caller.secParam c.caller.macKeys ((), c.word)) := by
    realize_ppt [etmMUToCPAMUHandler, decodeMURequest, SymmetricCipher.cpaPairValid]
  have hhandler : IsOraclePPTOn (encStatelessHandlerCall encEtMCPAMUCaller (encFinEnum Unit))
      encBits
      (fun p => etmMUToCPAMUHandler M users ctBound p.1.secParam p.1.macKeys p.2) :=
    hhandlerCall.preprocess (input := encStatelessHandlerCall encEtMCPAMUCaller (encFinEnum Unit))
      (prepare := fun p : EtMCPAMUCaller × (Unit × List Bool) => ⟨p.1, p.2.2⟩)
      (by realize_ppt)
  have hsim : IsOraclePPTOn encEtMCPAMUCaller encBool (fun caller =>
      ProbOracleComp.simulate
        (etmMUToCPAMUHandler M users ctBound caller.secParam caller.macKeys)
        (adversary caller.secParam [])) :=
    hA.isOraclePPTOn_simulate (input := encEtMCPAMUCaller) (operationEncoding := encFinEnum Unit)
      (prepare := fun caller => (caller.secParam, ([] : List Bool))) (by realize_ppt) hhandler
  have hkeys : IsPPTOn (encProd encUnary encBits) (encList encBits)
      (fun p : ℕ × List Bool => OracleComp.replicate (users p.1) (M.keyGen p.1)) :=
    (M.keyGen_ppt.preprocess (by realize_ppt)).replicate (by realize_ppt)
  have hbody : IsOraclePPTOn (encProd (encProd encUnary encBits) (encList encBits)) encBool
      (fun q : (ℕ × List Bool) × List (List Bool) =>
        ProbOracleComp.simulate (etmMUToCPAMUHandler M users ctBound q.1.1 q.2)
          (adversary q.1.1 [])) :=
    hsim.preprocess (prepare := fun q : (ℕ × List Bool) × List (List Bool) => ⟨q.1.1, q.2⟩)
      (by realize_ppt)
  exact IsOraclePPTOn.isOraclePPT ((hkeys.isOraclePPTOn (Operation := Unit)).bind_with hbody)

/-- Exact distribution equivalence between `(encryptThenMAC E M hctLen).cpaMUGame` and `E.cpaMUGame`
against `etmMUToCPAMUAdversary` (zero security loss). -/
theorem eval_cpaMUGame_encryptThenMAC (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (users ctBound : ℕ → ℕ)
    (adversary : OracleDistinguisher) (bit : Bool) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval ((encryptThenMAC E M hctLen).cpaMUGame users adversary bit n) =
      ProbComp.eval (E.cpaMUGame users
        (etmMUToCPAMUAdversary M users ctBound adversary) bit n) := by
  have hct : E.CiphertextLengthLE n (ctBound n) := hctBound
  simp only [SymmetricCipher.cpaMUGame, muOracleGame, etmMUToCPAMUAdversary, encryptThenMAC,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
    ProbOracleComp.eval_run, ProbOracleComp.interpret_simulate]
  rw [eval_replicate_pair (E.keyGen n) (M.keyGen n)
    (fun ke km => encProd encBits encBits (ke, km))]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun encKeys henc => ?_
  have ⟨hencLen, hencMem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp henc
  refine PMF.bind_congr_on_support _ _ _ fun macKeys hmac => ?_
  have ⟨hmacLen, _⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hmac
  congr 2 with req : 1
  simp only [SymmetricCipher.cpaOracle, symmetricCPAReplyOn, etmMUToCPAMUHandler]
  by_cases hu : (decodeMURequest req.2).1 < users n
  · have hzip : (List.zipWith (fun ke km => encProd encBits encBits (ke, km)) encKeys macKeys).getD
        (decodeMURequest req.2).1 [] =
        encProd encBits encBits (encKeys.getD (decodeMURequest req.2).1 [],
          macKeys.getD (decodeMURequest req.2).1 []) :=
      list_getD_zipWith _ encKeys macKeys [] [] [] (hencLen.trans hmacLen.symm)
        (hencLen.symm ▸ hu)
    by_cases hv : SymmetricCipher.cpaPairValid n (undelimit (decodeMURequest req.2).2)
        (dropDelimited (decodeMURequest req.2).2) = true
    · simp only [hu, decide_true, hv, Bool.and_self, ↓reduceIte, hzip, undelimit_encProd_encBits,
        dropDelimited_encProd_encBits, ProbComp.eval_bind, ProbComp.eval_pure,
        OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_pure,
        ProbOracleComp.interpret_query, ProbOracleComp.interpret_sample,
        decodeMURequest_encode, PMF.monad_bind_eq_bind, PMF.monad_map_eq_map,
        PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def]
      have hkeMem : encKeys.getD (decodeMURequest req.2).1 [] ∈
          (ProbComp.eval (E.keyGen n)).support := by
        have hlt : (decodeMURequest req.2).1 < encKeys.length := hencLen.symm ▸ hu
        have hget : encKeys.getD (decodeMURequest req.2).1 [] =
            encKeys[(decodeMURequest req.2).1] := by
          simp [List.getD_eq_getElem?_getD, hlt]
        rw [hget]
        exact hencMem _ (List.getElem_mem hlt)
      simp only [SymmetricCipher.cpaPairValid, Bool.and_eq_true, beq_iff_eq] at hv
      refine PMF.bind_congr_on_support _ _ _ fun c hc => ?_
      have hcLe : c.length ≤ ctBound n := by
        cases bit
        · exact hct _ hkeMem _ hv.1 c hc
        · exact hct _ hkeMem _ hv.2 c hc
      rw [List.take_of_length_le hcLe, ProbComp.eval, OracleComp.evalWith_eq_interpret]
    · simp only [hu, decide_true, hv, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        OracleComp.interpret_pure, ProbComp.eval_pure, PMF.monad_pure_eq_pure]
  · simp only [hu, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      OracleComp.interpret_pure, ProbComp.eval_pure, PMF.monad_pure_eq_pure]

/-- **Tight multi-user IND-CPA composition equality**: `encryptThenMAC E M hctLen` has the exact
same multi-user IND-CPA advantage as `E` (factor 1, no extra `users n` loss). -/
theorem advantage_cpaMUGame_encryptThenMAC_eq (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (users ctBound : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    Game.advantage
        (ProbComp.eval ((encryptThenMAC E M hctLen).cpaMUGame users adversary false n))
        (ProbComp.eval ((encryptThenMAC E M hctLen).cpaMUGame users adversary true n)) =
      Game.advantage
        (ProbComp.eval (E.cpaMUGame users
          (etmMUToCPAMUAdversary M users ctBound adversary) false n))
        (ProbComp.eval (E.cpaMUGame users
          (etmMUToCPAMUAdversary M users ctBound adversary) true n)) := by
  rw [eval_cpaMUGame_encryptThenMAC E M hctLen users ctBound adversary false n hctBound,
    eval_cpaMUGame_encryptThenMAC E M hctLen users ctBound adversary true n hctBound]

/-! ### 2. Tight Multi-User INT-CTXT-to-SUF-CMA Reduction for `encryptThenMAC` -/

/-- Open oracle handler for the tight multi-user INT-CTXT-to-SUF-CMA reduction of `encryptThenMAC`:
given independent encryption keys `encKeys` for all `users n` users, encrypts each admitted `n`-bit
message locally under user `u`'s encryption key, queries `M`'s multi-user MAC oracle on
`encMURequest (u, c)` (truncating the tag to `tagBound n`), and returns
`encProd encBits encBits (c, tag)`. -/
@[expose] noncomputable def etmMUToMACMUHandler (E : SymmetricCipher) (users tagBound : ℕ → ℕ)
    (n : ℕ) (encKeys : List (List Bool)) (req : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  let decoded := decodeMURequest req.2
  if decoded.1 < users n && (decoded.2.length == n) then do
    let c ← ProbOracleComp.sample (E.encrypt n (encKeys.getD decoded.1 []) decoded.2)
    let tag ← List.take (tagBound n) <$> ProbOracleComp.query ((), encMURequest (decoded.1, c))
    return encProd encBits encBits (c, tag)
  else
    pure []

/-- Tight multi-user INT-CTXT-to-SUF-CMA reduction `etmMUToMACMUForger`: samples `users n`
independent encryption keys, runs `adversary n []` against `etmMUToMACMUHandler`, and parses its
candidate `(target, ct)` into `(target, (undelimit ct, dropDelimited ct))`. -/
@[expose] noncomputable def etmMUToMACMUForger (E : SymmetricCipher) (users tagBound : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × List Bool)) :
    ℕ → List Bool → FunctionOracleComp Unit (ℕ × (List Bool × List Bool)) :=
  fun n _ => do
    let encKeys ← ProbOracleComp.sample (OracleComp.replicate (users n) (E.keyGen n))
    let out ← ProbOracleComp.simulate (etmMUToMACMUHandler E users tagBound n encKeys)
      (adversary n [])
    return (out.1, (undelimit out.2, dropDelimited out.2))

/-- `etmMUToMACMUForger` preserves external query budgets `1:1`. -/
theorem isQueryBounded_etmMUToMACMUForger (E : SymmetricCipher) (users tagBound : ℕ → ℕ)
    {adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × List Bool)}
    {n budget : ℕ} {aux : List Bool}
    (hA : (adversary n []).IsQueryBounded budget) :
    (etmMUToMACMUForger E users tagBound adversary n aux).IsQueryBounded budget := by
  refine ProbOracleComp.isCostBounded_sample_bind fun encKeys =>
    OracleComp.IsCostBounded.bind_pure ?_
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) hA
  cases q with
  | inl m =>
    exact ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin m)
  | inr req =>
    simp only [OracleComp.sumHandler, Sum.elim_inr, etmMUToMACMUHandler]
    split_ifs
    · refine ProbOracleComp.isCostBounded_sample_bind fun c => ?_
      have h1 : (List.take (tagBound n) <$>
          ProbOracleComp.query ((), encMURequest ((decodeMURequest req.2).1, c)) :
            FunctionOracleComp Unit (List Bool)).IsQueryBounded 1 :=
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
      exact OracleComp.IsCostBounded.bind_pure h1
    · exact OracleComp.IsCostBounded.pure _ 1

private structure EtMMACMUCaller where
  secParam : ℕ
  encKeys : List (List Bool)

private enc_structure encEtMMACMUCaller : EtMMACMUCaller where
  secParam : encUnary,
  encKeys : (encList encBits)

private structure EtMMACMUCall where
  caller : EtMMACMUCaller
  word : List Bool

private enc_structure encEtMMACMUCall : EtMMACMUCall where
  caller : encEtMMACMUCaller,
  word : encBits

/-- Explicit strict oracle-PPT certificate for `etmMUToMACMUForger`. -/
theorem isOraclePPT_etmMUToMACMUForger (E : SymmetricCipher) {users tagBound : ℕ → ℕ}
    {adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × List Bool)}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (htagBound : ComputableInPolyTime tagBound encUnary encUnary)
    (hA : IsOraclePPT (encProd encUnary encBits) adversary) :
    IsOraclePPT encMUPairForgery
      (etmMUToMACMUForger E users tagBound adversary) := by
  have henc : IsPPTOn encEtMMACMUCall encBits
      (fun c : EtMMACMUCall =>
        E.encrypt c.caller.secParam
          (c.caller.encKeys.getD (decodeMURequest c.word).1 [])
          (decodeMURequest c.word).2) := by
    realize_ppt [decodeMURequest]
  have hquery : IsOraclePPTOn (Operation := Unit) (encProd encEtMMACMUCall encBits) encBits
      (fun p : EtMMACMUCall × List Bool =>
        List.take (tagBound p.1.caller.secParam) <$>
          ProbOracleComp.query ((), encMURequest ((decodeMURequest p.1.word).1, p.2))) :=
    IsOraclePPTOn.query_take ()
      (by realize_ppt [encMURequest, decodeMURequest])
      (by realize_ppt)
  have hcont : IsOraclePPTOn (Operation := Unit) (encProd encEtMMACMUCall encBits) encBits
      (fun p : EtMMACMUCall × List Bool => do
        let tag ← List.take (tagBound p.1.caller.secParam) <$>
          ProbOracleComp.query ((), encMURequest ((decodeMURequest p.1.word).1, p.2))
        return encProd encBits encBits (p.2, tag)) :=
    hquery.bind_with (by
      have hret : ComputableInPolyTime
          (fun q : (EtMMACMUCall × List Bool) × List Bool =>
            encProd encBits encBits (q.1.2, q.2))
          (encProd (encProd encEtMMACMUCall encBits) encBits) encBits := by
        realize_ppt
      exact hret.isOraclePPTOn)
  have hbranch : IsOraclePPTOn (Operation := Unit) encEtMMACMUCall encBits
      (fun c : EtMMACMUCall => do
        let ct ← ProbOracleComp.sample
          (E.encrypt c.caller.secParam
            (c.caller.encKeys.getD (decodeMURequest c.word).1 [])
            (decodeMURequest c.word).2)
        let tag ← List.take (tagBound c.caller.secParam) <$>
          ProbOracleComp.query ((), encMURequest ((decodeMURequest c.word).1, ct))
        return encProd encBits encBits (ct, tag)) :=
    (henc.isOraclePPTOn (Operation := Unit)).bind_with hcont
  have hhandlerCall : IsOraclePPTOn (Operation := Unit) encEtMMACMUCall encBits
      (fun c : EtMMACMUCall =>
        etmMUToMACMUHandler E users tagBound c.caller.secParam c.caller.encKeys ((), c.word)) := by
    realize_ppt [etmMUToMACMUHandler, decodeMURequest]
  have hhandler : IsOraclePPTOn (encStatelessHandlerCall encEtMMACMUCaller (encFinEnum Unit))
      encBits
      (fun p => etmMUToMACMUHandler E users tagBound p.1.secParam p.1.encKeys p.2) :=
    hhandlerCall.preprocess (input := encStatelessHandlerCall encEtMMACMUCaller (encFinEnum Unit))
      (prepare := fun p : EtMMACMUCaller × (Unit × List Bool) => ⟨p.1, p.2.2⟩)
      (by realize_ppt)
  have hsim : IsOraclePPTOn encEtMMACMUCaller (encProd encUnary encBits) (fun caller =>
      ProbOracleComp.simulate
        (etmMUToMACMUHandler E users tagBound caller.secParam caller.encKeys)
        (adversary caller.secParam [])) :=
    hA.isOraclePPTOn_simulate (input := encEtMMACMUCaller) (operationEncoding := encFinEnum Unit)
      (prepare := fun caller => (caller.secParam, ([] : List Bool))) (by realize_ppt) hhandler
  have hpost : ComputableInPolyTime
      (fun out : ℕ × List Bool => (out.1, (undelimit out.2, dropDelimited out.2)))
      (encProd encUnary encBits) (encProd encUnary (encProd encBits encBits)) := by
    realize_ppt
  have hsimPost : IsOraclePPTOn encEtMMACMUCaller (encProd encUnary (encProd encBits encBits))
      (fun caller => do
        let out ← ProbOracleComp.simulate
          (etmMUToMACMUHandler E users tagBound caller.secParam caller.encKeys)
          (adversary caller.secParam [])
        return (out.1, (undelimit out.2, dropDelimited out.2))) := by
    simpa only [bind_pure_comp] using hsim.map hpost
  have hkeys : IsPPTOn (encProd encUnary encBits) (encList encBits)
      (fun p : ℕ × List Bool => OracleComp.replicate (users p.1) (E.keyGen p.1)) :=
    (E.keyGen_ppt.preprocess (by realize_ppt)).replicate (by realize_ppt)
  have hbody : IsOraclePPTOn (encProd (encProd encUnary encBits) (encList encBits))
      (encProd encUnary (encProd encBits encBits))
      (fun q : (ℕ × List Bool) × List (List Bool) => do
        let out ← ProbOracleComp.simulate (etmMUToMACMUHandler E users tagBound q.1.1 q.2)
          (adversary q.1.1 [])
        return (out.1, (undelimit out.2, dropDelimited out.2))) :=
    hsimPost.preprocess (prepare := fun q : (ℕ × List Bool) × List (List Bool) => ⟨q.1.1, q.2⟩)
      (by realize_ppt)
  exact IsOraclePPTOn.isOraclePPT ((hkeys.isOraclePPTOn (Operation := Unit)).bind_with hbody)

private def macLogToEtMLog (logs : List (ℕ × (List Bool × List Bool))) :
    List (ℕ × List Bool) :=
  logs.map fun entry => (entry.1, encProd encBits encBits entry.2)

private theorem projectUserLog_macLogToEtMLog (target : ℕ)
    (logs : List (ℕ × (List Bool × List Bool))) :
    projectUserLog target (macLogToEtMLog logs) =
      (projectUserLog target logs).map (encProd encBits encBits) := by
  induction logs with
  | nil => rfl
  | cons entry rest ih =>
    simp only [macLogToEtMLog, projectUserLog, List.map_cons, List.filterMap_cons]
    split_ifs
    · exact congrArg (encProd encBits encBits entry.2 :: ·) ih
    · exact ih

private theorem contains_projectUserLog_macLogToEtMLog {target : ℕ}
    {logs : List (ℕ × (List Bool × List Bool))} {ct : List Bool}
    (hframe : encProd encBits encBits (undelimit ct, dropDelimited ct) = ct) :
    (projectUserLog target (macLogToEtMLog logs)).contains ct =
      (projectUserLog target logs).contains (undelimit ct, dropDelimited ct) := by
  rw [projectUserLog_macLogToEtMLog]
  induction projectUserLog target logs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.contains_cons, ih]
    congr 1
    by_cases h : p = (undelimit ct, dropDelimited ct)
    · subst h
      simp [hframe]
    · have hne : encProd encBits encBits p ≠ ct := by
        intro heq
        exact h ((encProd encBits encBits).injective (heq.trans hframe.symm))
      have h1 : (ct == encProd encBits encBits p) = false := beq_eq_false_iff_ne.mpr hne.symm
      have h2 : ((undelimit ct, dropDelimited ct) == p) = false :=
        beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp only [h1, h2]

private theorem runWith_etmMUToMACMUHandler (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (users tagBound : ℕ → ℕ) {n : ℕ}
    (encKeys macKeys : List (List Bool))
    (hencLen : encKeys.length = users n)
    (hmacLen : macKeys.length = users n)
    (hencMem : ∀ ke ∈ encKeys, ke ∈ (ProbComp.eval (E.keyGen n)).support)
    (hmacMem : ∀ km ∈ macKeys, km ∈ (ProbComp.eval (M.keyGen n)).support)
    (htagBound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ msg, msg.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ tagBound n)
    (program : FunctionOracleComp Unit (ℕ × List Bool)) :
    (ProbOracleComp.runWith
        (fun q s => ProbComp.eval
          (M.sufForgeSpec.muForgeOracle users n (macKeys.map fun km => ([], km)) q s))
        (ProbOracleComp.simulate (etmMUToMACMUHandler E users tagBound n encKeys) program) []).map
        (fun (out, logs) => (out, macLogToEtMLog logs)) =
      ProbOracleComp.runWith
        (fun q s => ProbComp.eval
          ((encryptThenMAC E M hctLen).ciForgeSpec.muForgeOracle users n
            (List.zipWith (fun ke km => ([], encProd encBits encBits (ke, km))) encKeys macKeys)
            q s))
        program [] := by
  rw [ProbOracleComp.runWith_simulate]
  have hsim := ProbOracleComp.runWith_map_state
    (oracle := fun q =>
      ProbOracleComp.runWith
        (fun q' s => ProbComp.eval
          (M.sufForgeSpec.muForgeOracle users n (macKeys.map fun km => ([], km)) q' s))
        (etmMUToMACMUHandler E users tagBound n encKeys q))
    (oracle' := fun q s => ProbComp.eval
      ((encryptThenMAC E M hctLen).ciForgeSpec.muForgeOracle users n
        (List.zipWith (fun ke km => ([], encProd encBits encBits (ke, km))) encKeys macKeys)
        q s))
    (represent := macLogToEtMLog) (fun req logs => ?_) program []
  · simpa only [macLogToEtMLog, List.map_nil] using hsim
  simp only [etmMUToMACMUHandler, MUForgeSpec.muForgeOracle, SymmetricCipher.ciForgeSpec,
    MACScheme.sufForgeSpec, encryptThenMAC]
  by_cases hu : (decodeMURequest req.2).1 < users n
  · have hzip : (List.zipWith (fun ke km => (([] : List Bool), encProd encBits encBits (ke, km)))
        encKeys macKeys).getD (decodeMURequest req.2).1 ([], []) =
        ([], encProd encBits encBits (encKeys.getD (decodeMURequest req.2).1 [],
          macKeys.getD (decodeMURequest req.2).1 [])) :=
      list_getD_zipWith _ encKeys macKeys [] [] ([], []) (hencLen.trans hmacLen.symm)
        (hencLen.symm ▸ hu)
    have hkeMem : encKeys.getD (decodeMURequest req.2).1 [] ∈
        (ProbComp.eval (E.keyGen n)).support := by
      have hlt : (decodeMURequest req.2).1 < encKeys.length := hencLen.symm ▸ hu
      have hget : encKeys.getD (decodeMURequest req.2).1 [] =
          encKeys[(decodeMURequest req.2).1] := by
        simp [List.getD_eq_getElem?_getD, hlt]
      rw [hget]
      exact hencMem _ (List.getElem_mem hlt)
    have hkmMem : macKeys.getD (decodeMURequest req.2).1 [] ∈
        (ProbComp.eval (M.keyGen n)).support := by
      have hlt : (decodeMURequest req.2).1 < macKeys.length := hmacLen.symm ▸ hu
      have hget : macKeys.getD (decodeMURequest req.2).1 [] =
          macKeys[(decodeMURequest req.2).1] := by
        simp [List.getD_eq_getElem?_getD, hlt]
      rw [hget]
      exact hmacMem _ (List.getElem_mem hlt)
    have hkmGet : (List.map (fun km => (([] : List Bool), km)) macKeys).getD
        (decodeMURequest req.2).1 ([], []) =
        ([], macKeys.getD (decodeMURequest req.2).1 []) := by
      have hlt : (decodeMURequest req.2).1 < macKeys.length := hmacLen.symm ▸ hu
      simp [List.getD_eq_getElem?_getD, hlt]
    by_cases hlen : ((decodeMURequest req.2).2.length == n) = true
    · simp only [hu, decide_true, hlen, Bool.and_self, ↓reduceIte, hzip, undelimit_encProd_encBits,
        dropDelimited_encProd_encBits, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
        decodeMURequest_encode, hkmGet, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
        PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, PMF.pure_map, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun c hc => ?_
      have hcLen : c.length = M.msgLen n :=
        hctLen n _ hkeMem _ (beq_iff_eq.mp hlen) c hc
      simp only [hcLen, beq_self_eq_true, ↓reduceIte, ProbComp.eval_map,
        PMF.bind_map, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun tag htag => ?_
      have htake := List.take_of_length_le (htagBound _ hkmMem c hcLen tag htag)
      simp [htake, macLogToEtMLog]
    · simp only [hu, decide_true, hlen, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runWith_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        PMF.pure_map]
      rfl
  · simp only [hu, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.runWith_pure, ProbComp.eval_pure, PMF.pure_map]

/-- **Tight multi-user INT-CTXT-to-SUF-CMA reduction**: the multi-user ciphertext-integrity
success probability of `encryptThenMAC E M hctLen` is at most the multi-user SUF-CMA forgery
probability of `M` against `etmMUToMACMUForger` (factor 1, no extra `users n` loss). -/
theorem succProbability_ciMUGame_encryptThenMAC_le (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (users tagBound : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × List Bool)) (n : ℕ)
    (htagBound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ msg, msg.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ tagBound n) :
    Game.succProbability
        (ProbComp.eval ((encryptThenMAC E M hctLen).ciMUGame users adversary n)) ≤
      Game.succProbability
        (ProbComp.eval (M.sufCmaMUGame users
          (etmMUToMACMUForger E users tagBound adversary) n)) := by
  have hrepEtM :
      ProbComp.eval (OracleComp.replicate (users n)
          ((encryptThenMAC E M hctLen).ciForgeSpec.keyGen n)) =
        (ProbComp.eval (OracleComp.replicate (users n) (E.keyGen n))).bind fun encKeys =>
          (ProbComp.eval (OracleComp.replicate (users n) (M.keyGen n))).map fun macKeys =>
            List.zipWith (fun ke km => (([] : List Bool), encProd encBits encBits (ke, km)))
              encKeys macKeys := by
    have hkey : (encryptThenMAC E M hctLen).ciForgeSpec.keyGen n = do
        let ke ← E.keyGen n
        let km ← M.keyGen n
        return (([] : List Bool), encProd encBits encBits (ke, km)) := by
      simp [SymmetricCipher.ciForgeSpec, encryptThenMAC, map_eq_bind_pure_comp, bind_assoc,
        pure_bind]
    rw [hkey]
    exact eval_replicate_pair (E.keyGen n) (M.keyGen n)
      (fun ke km => (([] : List Bool), encProd encBits encBits (ke, km))) (users n)
  have hrepMAC :
      ProbComp.eval (OracleComp.replicate (users n) (M.sufForgeSpec.keyGen n)) =
        (ProbComp.eval (OracleComp.replicate (users n) (M.keyGen n))).map
          (List.map fun km => (([] : List Bool), km)) := by
    have h1 : ∀ k, ProbComp.eval (OracleComp.replicate k (M.sufForgeSpec.keyGen n)) =
        (ProbComp.eval (OracleComp.replicate k (M.keyGen n))).map
          (List.map fun km => (([] : List Bool), km)) := by
      intro k
      induction k with
      | zero => simp [OracleComp.replicate_zero]
      | succ k ih =>
        rw [OracleComp.replicate_succ, OracleComp.replicate_succ]
        simp only [ProbComp.eval_bind, ProbComp.eval_map, ih, PMF.map_bind, PMF.map_comp,
          Function.comp_def, List.map_cons]
        simp only [MACScheme.sufForgeSpec, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    exact h1 (users n)
  have hEx1 : (encryptThenMAC E M hctLen).ciForgeSpec.exposePK = false := rfl
  simp only [SymmetricCipher.ciMUGame, MACScheme.sufCmaMUGame, MUForgeSpec.muForgeGame,
    ProbComp.eval_bind, ProbOracleComp.eval_runState, hrepEtM, hrepMAC, hEx1,
    Bool.false_eq_true, ↓reduceIte, etmMUToMACMUForger, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, PMF.bind_map, PMF.bind_bind,
    PMF.pure_bind, Function.comp_def]
  conv_rhs => rw [PMF.bind_comm]
  refine Game.succProbability_bind_mono_on_support _ fun encKeys henc => ?_
  have ⟨hencLen, hencMem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp henc
  refine Game.succProbability_bind_mono_on_support _ fun macKeys hmac => ?_
  have ⟨hmacLen, hmacMem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hmac
  rw [← runWith_etmMUToMACMUHandler E M hctLen users tagBound encKeys macKeys hencLen hmacLen
    hencMem hmacMem htagBound (adversary n [])]
  simp only [SymmetricCipher.ciForgeSpec, MACScheme.sufForgeSpec, PMF.bind_map, Function.comp_def]
  refine Game.succProbability_bind_mono_on_support _ fun ⟨⟨target, ct⟩, logs⟩ _ => ?_
  by_cases ht : target < users n
  · have hzip : (List.zipWith (fun ke km => (([] : List Bool), encProd encBits encBits (ke, km)))
        encKeys macKeys).getD target ([], []) =
        ([], encProd encBits encBits (encKeys.getD target [], macKeys.getD target [])) :=
      list_getD_zipWith _ encKeys macKeys [] [] ([], []) (hencLen.trans hmacLen.symm)
        (hencLen.symm ▸ ht)
    have hkmGet : (List.map (fun km => (([] : List Bool), km)) macKeys).getD target ([], []) =
        ([], macKeys.getD target []) := by
      have hlt : target < macKeys.length := hmacLen.symm ▸ ht
      simp [List.getD_eq_getElem?_getD, hlt]
    simp only [ht, ↓reduceIte, hzip, hkmGet, encryptThenMAC, undelimit_encProd_encBits,
      dropDelimited_encProd_encBits, ProbComp.eval_pure]
    cases hframe : (encProd encBits encBits (undelimit ct, dropDelimited ct) == ct)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.isSome_none,
        Bool.and_false, Game.succProbability, PMF.pure_apply, Bool.true_eq_false,
        ENNReal.toNNReal_zero, zero_le]
    · have hframeEq : encProd encBits encBits (undelimit ct, dropDelimited ct) = ct :=
        beq_iff_eq.mp hframe
      rw [contains_projectUserLog_macLogToEtMLog hframeEq]
      cases hlen : ((undelimit ct).length == M.msgLen n)
      · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Option.isSome_none, Game.succProbability, PMF.pure_apply, Bool.true_eq_false,
          ENNReal.toNNReal_zero, zero_le]
      · cases hver : M.verify (macKeys.getD target []) (undelimit ct) (dropDelimited ct)
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.isSome_none,
            Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ENNReal.toNNReal_zero,
            zero_le]
        · simp only [Bool.true_and, Bool.and_true, ↓reduceIte]
          cases (projectUserLog target logs).contains (undelimit ct, dropDelimited ct)
          · cases E.decrypt n (encKeys.getD target []) (undelimit ct) <;>
              simp [Game.succProbability]
          · simp [Game.succProbability]
  · simp [ht]

/-! ### 3. Combined Tight Multi-User AEAD Composition Bounds and Asymptotic Theorems -/

/-- **Combined tight `ℝ≥0` multi-user AEAD composition bound** for `encryptThenMAC`: the sum of
multi-user IND-CPA advantage and multi-user INT-CTXT probability is bounded with **factor 1** (no
extra `users n` loss) by the sum of `E`'s multi-user IND-CPA advantage and `M`'s multi-user
SUF-CMA forgery probability. -/
theorem aeadMU_encryptThenMAC_le (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (users ctBound tagBound : ℕ → ℕ)
    (cpaAdv : OracleDistinguisher)
    (ciAdv : ℕ → List Bool → FunctionOracleComp Unit (ℕ × List Bool)) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (htagBound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ msg, msg.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ tagBound n) :
    Game.advantage
        (ProbComp.eval ((encryptThenMAC E M hctLen).cpaMUGame users cpaAdv false n))
        (ProbComp.eval ((encryptThenMAC E M hctLen).cpaMUGame users cpaAdv true n)) +
      Game.succProbability
        (ProbComp.eval ((encryptThenMAC E M hctLen).ciMUGame users ciAdv n)) ≤
      Game.advantage
        (ProbComp.eval (E.cpaMUGame users
          (etmMUToCPAMUAdversary M users ctBound cpaAdv) false n))
        (ProbComp.eval (E.cpaMUGame users
          (etmMUToCPAMUAdversary M users ctBound cpaAdv) true n)) +
      Game.succProbability
        (ProbComp.eval (M.sufCmaMUGame users
          (etmMUToMACMUForger E users tagBound ciAdv) n)) := by
  rw [advantage_cpaMUGame_encryptThenMAC_eq E M hctLen users ctBound cpaAdv n hctBound]
  exact add_le_add le_rfl
    (succProbability_ciMUGame_encryptThenMAC_le E M hctLen users tagBound ciAdv n htagBound)

/-- **Asymptotic tight `IND-CPA-MU` for `encryptThenMAC`**: multi-user IND-CPA of `E` implies
multi-user IND-CPA of `encryptThenMAC E M hctLen`. -/
theorem indcpaMU_encryptThenMAC (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) {users : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hE : Game.Indistinguishable
      (fun adversary n => ProbComp.eval (E.cpaMUGame users adversary false n))
      (fun adversary n => ProbComp.eval (E.cpaMUGame users adversary true n))
      (IsOraclePPT encBool)) :
    (encryptThenMAC E M hctLen).INDCPAMU users := by
  obtain ⟨ctBound, hctPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  intro adversary hadversary
  have hred := hE _ (isOraclePPT_etmMUToCPAMUAdversary M husers hctPoly hadversary)
  refine negligible_of_le hred fun n => le_of_eq ?_
  exact advantage_cpaMUGame_encryptThenMAC_eq E M hctLen users ctBound adversary n (hctBound n)

/-- **Asymptotic tight `INT-CTXT-MU` for `encryptThenMAC`**: multi-user SUF-CMA of `M` implies
multi-user ciphertext integrity of `encryptThenMAC E M hctLen`. -/
theorem ciphertextIntegrityMU_encryptThenMAC (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) {users : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hM : Game.Indistinguishable
      (fun adversary n => ProbComp.eval (M.sufCmaMUGame users adversary n))
      (fun _ _ => PMF.pure false)
      (IsOraclePPT encMUPairForgery)) :
    (encryptThenMAC E M hctLen).CiphertextIntegrityMU users := by
  obtain ⟨tagBound, htagPoly, htagBound⟩ := M.exists_tag_length_bound_of_length_eq
  intro adversary hadversary
  have hred := hM _ (isOraclePPT_etmMUToMACMUForger E husers htagPoly hadversary)
  refine negligible_of_le hred fun n => ?_
  simpa only [Game.advantage_pure_false] using
    succProbability_ciMUGame_encryptThenMAC_le E M hctLen users tagBound adversary n (htagBound n)

/-- **Asymptotic tight `AEAD-MU` composition theorem for `encryptThenMAC`**: composing a
multi-user IND-CPA symmetric cipher `E` with a multi-user SUF-CMA MAC `M` yields a multi-user
authenticated encryption scheme. -/
theorem authenticatedEncryptionMU_encryptThenMAC (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) {users : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hE : Game.Indistinguishable
      (fun adversary n => ProbComp.eval (E.cpaMUGame users adversary false n))
      (fun adversary n => ProbComp.eval (E.cpaMUGame users adversary true n))
      (IsOraclePPT encBool))
    (hM : Game.Indistinguishable
      (fun adversary n => ProbComp.eval (M.sufCmaMUGame users adversary n))
      (fun _ _ => PMF.pure false)
      (IsOraclePPT encMUPairForgery)) :
    (encryptThenMAC E M hctLen).AuthenticatedEncryptionMU users :=
  ⟨indcpaMU_encryptThenMAC E M hctLen husers hE,
    ciphertextIntegrityMU_encryptThenMAC E M hctLen husers hM⟩

/-- **End-to-end `AEAD-MU` for `encryptThenMAC` from single-user assumptions**: single-user
`E.INDCPA` and `M.SUFCMA` imply `(encryptThenMAC E M hctLen).AuthenticatedEncryptionMU users` for
every unary polynomial-time user count `users : ℕ → ℕ`. -/
theorem authenticatedEncryptionMU_encryptThenMAC_of_single (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) {users : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hE : E.INDCPA) (hM : M.SUFCMA) :
    (encryptThenMAC E M hctLen).AuthenticatedEncryptionMU users :=
  authenticatedEncryptionMU_encryptThenMAC E M hctLen husers (hE.indcpaMU husers)
    (hM.sufCmaMU husers)

end Cslib.Crypto
