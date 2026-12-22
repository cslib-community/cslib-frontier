/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWProtocol
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Vector

/-!
# Three-Party `UC.exec` CPS Step Infrastructure for `authGMWProtocol 3 cap`

Provides shared environment query builders, CPS probability/unit combinators (`AuthGMWRunsProb`,
`AuthGMWRunsUnit`), `fMultiHCom` / pairwise `fHComMul` single-step bank lemmas, and cross-party
multiplication runners (`runs_authGMWRunMul`) shared by the sync runners (`AuthGMWSyncExec.lean`),
the honest `C = ∅` completeness witness (`AuthGMWHonest.lean`), and the `C = {1, 2}`
collusion-catching regression witness (`AuthGMWCollusion.lean`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWExecSpec3`, `authGMWEnvP`, `authGMWEnvN`, `authGMWEnvMHIn`,
  `authGMWEnvMHBack`, `authGMWEnvPairIn`, `authGMWEnvPairBack`, `authGMWEnvRunMul`:
  shared three-party environment query builders.
* `Cslib.Crypto.Protocols.UC.AuthGMWRunsProb`, `AuthGMWRunsUnit`, `AuthGMWSubWF`: CPS probability
  engine and subroutine well-formedness predicate.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_of_authGMWRunsProb`: bridges `AuthGMWRunsProb` to `UC.exec`.
* `Cslib.Crypto.Protocols.UC.runs_authGMWRunMul`: pairwise `fHComMul` session runner.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

/-! ### Shared three-party environment query builders -/

/-- Environment oracle spec for three-party `authGMWProtocol 3 cap` with `dummyAdversary`. -/
abbrev AuthGMWExecSpec3 :=
  execSpec 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWRealQ 3) (AuthGMWRealR 3)

/-- Three-party edge index for unordered pair `{0, 1}`. -/
def authGMWE01 : Fin (pairCount 3) := findPair (0 : Fin 3) 1 (by decide)
/-- Three-party edge index for unordered pair `{0, 2}`. -/
def authGMWE02 : Fin (pairCount 3) := findPair (0 : Fin 3) 2 (by decide)
/-- Three-party edge index for unordered pair `{1, 2}`. -/
def authGMWE12 : Fin (pairCount 3) := findPair (1 : Fin 3) 2 (by decide)

/-- Submit party input `x` to party `i : Fin 3`. -/
def authGMWEnvP (i : Fin 3) (x : AuthGMWInput 3) :
    ProbOracleComp AuthGMWExecSpec3 (Option AuthGMWOutput) :=
  ProbOracleComp.query (spec := AuthGMWExecSpec3) (.inl (i, x))

/-- Issue outer-network scheduling query `q`. -/
def authGMWEnvN (q : AuthGMWNetQ 3) : ProbOracleComp AuthGMWExecSpec3 (AuthGMWRealR 3) :=
  ProbOracleComp.query (spec := AuthGMWExecSpec3) (.inr (.inr (.outer q)))

/-- Issue corrupt party input `x` directly to `fMultiHCom 3` (session `0`). -/
def authGMWEnvMHIn (i : Fin 3) (x : MultiHComInput 3) :
    ProbOracleComp AuthGMWExecSpec3 (AuthGMWRealR 3) :=
  ProbOracleComp.query (spec := AuthGMWExecSpec3) (.inr (.inr (.sub 0 (.inl (i, x)))))

/-- Issue backdoor query `q` directly to `fMultiHCom 3` (session `0`). -/
def authGMWEnvMHBack (q : MultiHComBackdoor 3) :
    ProbOracleComp AuthGMWExecSpec3 (AuthGMWRealR 3) :=
  ProbOracleComp.query (spec := AuthGMWExecSpec3) (.inr (.inr (.sub 0 (.inr q))))

/-- Issue corrupt party input `x` directly to pairwise `fHComMul` session `e.succ`. -/
def authGMWEnvPairIn (e : Fin (pairCount 3)) (i : Fin 3) (x : HComMulInput) :
    ProbOracleComp AuthGMWExecSpec3 (AuthGMWRealR 3) :=
  ProbOracleComp.query (spec := AuthGMWExecSpec3) (.inr (.inr (.sub e.succ (.inl (i, x)))))

/-- Issue backdoor query `q` directly to pairwise `fHComMul` session `e.succ`. -/
def authGMWEnvPairBack (e : Fin (pairCount 3)) (q : HComMulBackdoor) :
    ProbOracleComp AuthGMWExecSpec3 (AuthGMWRealR 3) :=
  ProbOracleComp.query (spec := AuthGMWExecSpec3) (.inr (.inr (.sub e.succ (.inr q))))

/-- Extract the Boolean bit from an outer-network `pubBit (some b)` reply. -/
def authGMWExtractNetPubBit : AuthGMWRealR 3 → Bool
  | .inr (.inl (.pubBit (some b))) => b
  | _ => false

/-- Extract the opened bit from an `fMultiHCom` backdoor `queryOpen` reply. -/
def authGMWExtractBackMHOpen (s : Fin 3) (ids : List ℕ) : AuthGMWRealR 3 → Bool
  | .inr (.inr ⟨j, r⟩) =>
    if hj : j = 0 then
      match hj ▸ r with
      | .inr (some (.openedLin s' ids' b)) =>
        if decide (s' = s) && decide (ids' = ids) then b else false
      | _ => false
    else false
  | _ => false

/-- Commit and deliver both parties' shares of multiplication session `mId` on edge `e`. -/
def authGMWEnvRunMulFinish (e : Fin (pairCount 3)) (mId : ℕ) :
    ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvPairBack e (.commitMulOut mId 0)
  let _ ← authGMWEnvPairBack e (.commitMulOut mId 1)
  let _ ← authGMWEnvPairBack e (.deliverMul mId 0)
  let _ ← authGMWEnvPairBack e (.deliverMul mId 1)
  pure ()

/-- Drive one pairwise `fHComMul` multiplication session `mId` on edge `e` to completion. -/
def authGMWEnvRunMul (e : Fin (pairCount 3)) (mId : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvPairBack e (.computeMul mId false)
  authGMWEnvRunMulFinish e mId

/-- Deliver a pairwise `fHComMul` commitment receipt for `(e, role, slot)`. -/
def authGMWEnvDelivPairCom (e : Fin (pairCount 3)) (role : Fin 2) (slot : ℕ) :
    ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvPairBack e (.hcomAnd (.hcom ⟨role, .deliverCommit slot⟩))
  pure ()

/-- Deliver a pairwise `fHComMul` linear opening for `(e, role, ids)`. -/
def authGMWEnvDelivPairOpen (e : Fin (pairCount 3)) (role : Fin 2) (ids : List ℕ) :
    ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvPairBack e (.hcomAnd (.hcom ⟨role, .deliverOpen ids⟩))
  pure ()

/-- Schedule one sync round `sk` with corrupt `sk.sender` (mask `false`, bit `bit`) and honest
`sk.verifier`. -/
def authGMWEnvSyncCorrupt (κ : ℕ) (sk : AuthGMWSyncKey 3) (hne : sk.sender ≠ sk.verifier)
    (bit : Bool) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let e := findPair sk.sender sk.verifier hne
  let sRole := pairRoleOf sk.sender sk.verifier
  let mMask := mpGMWMultiSlot 3 κ sk.wire (.mask sk.verifier sk.kind sk.round)
  let mData := mpGMWMultiSlot 3 κ sk.wire (sk.kind.multiSlot sk.verifier)
  let pMask := mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)
  let pData := mpGMWPairSlot κ sk.wire sk.kind.pairSlot
  let _ ← authGMWEnvMHIn sk.sender (.commit mMask false)
  let _ ← authGMWEnvPairIn e sk.sender (.commit pMask false)
  let _ ← authGMWEnvMHBack (.deliverCommit sk.sender mData sk.verifier)
  let _ ← authGMWEnvMHBack (.deliverCommit sk.sender mMask sk.verifier)
  let _ ← authGMWEnvDelivPairCom e sRole pData
  let _ ← authGMWEnvDelivPairCom e sRole pMask
  let rCh ← authGMWEnvN (.syncChallenge sk false)
  let ch := authGMWExtractNetPubBit rCh
  let mIds := mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch
  let pIds := mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch
  let _ ← authGMWEnvMHIn sk.sender (.openLin mIds)
  let _ ← authGMWEnvPairIn e sk.sender (.openLin pIds)
  let _ ← authGMWEnvN (.syncRespond sk (ch && bit))
  let _ ← authGMWEnvMHBack (.deliverOpen sk.sender mIds sk.verifier)
  let _ ← authGMWEnvDelivPairOpen e sRole pIds
  let _ ← authGMWEnvN (.syncVerify sk)
  pure ()

/-- Schedule all `κ + 1` sync rounds for corrupt `sender` and honest `verifier`. -/
def authGMWEnvSyncCorruptAll (κ : ℕ) (sender verifier : Fin 3) (hne : sender ≠ verifier)
    (k : AuthGMWSyncKind) (w : ℕ) (bit : Bool) : ProbOracleComp AuthGMWExecSpec3 Unit :=
  (List.range (κ + 1)).foldlM (fun _ r =>
    authGMWEnvSyncCorrupt κ ⟨sender, verifier, k, w, r⟩ hne bit) ()

/-- Schedule one sync round `sk` with both `sk.sender` and `sk.verifier` honest. -/
def authGMWEnvSyncHonest (κ : ℕ) (sk : AuthGMWSyncKey 3) (hne : sk.sender ≠ sk.verifier) :
    ProbOracleComp AuthGMWExecSpec3 Unit := do
  let e := findPair sk.sender sk.verifier hne
  let sRole := pairRoleOf sk.sender sk.verifier
  let mMask := mpGMWMultiSlot 3 κ sk.wire (.mask sk.verifier sk.kind sk.round)
  let mData := mpGMWMultiSlot 3 κ sk.wire (sk.kind.multiSlot sk.verifier)
  let pMask := mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)
  let pData := mpGMWPairSlot κ sk.wire sk.kind.pairSlot
  let _ ← authGMWEnvN (.syncCommitMask sk)
  let _ ← authGMWEnvMHBack (.deliverCommit sk.sender mData sk.verifier)
  let _ ← authGMWEnvMHBack (.deliverCommit sk.sender mMask sk.verifier)
  let _ ← authGMWEnvDelivPairCom e sRole pData
  let _ ← authGMWEnvDelivPairCom e sRole pMask
  let rCh ← authGMWEnvN (.syncChallenge sk false)
  let ch := authGMWExtractNetPubBit rCh
  let mIds := mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch
  let pIds := mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch
  let _ ← authGMWEnvN (.syncRespond sk false)
  let _ ← authGMWEnvMHBack (.deliverOpen sk.sender mIds sk.verifier)
  let _ ← authGMWEnvDelivPairOpen e sRole pIds
  let _ ← authGMWEnvN (.syncVerify sk)
  pure ()

/-- Schedule all `κ + 1` sync rounds with both `sender` and `verifier` honest. -/
def authGMWEnvSyncHonestAll (κ : ℕ) (sender verifier : Fin 3) (hne : sender ≠ verifier)
    (k : AuthGMWSyncKind) (w : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit :=
  (List.range (κ + 1)).foldlM (fun _ r =>
    authGMWEnvSyncHonest κ ⟨sender, verifier, k, w, r⟩ hne) ()

/-! ### CPS probability and unit-program engines -/

/-- Three-party routed protocol machine `corruptRouter C (authGMWProtocol 3 cap κ C)`. -/
abbrev AuthGMWR3 (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 3)) :=
  corruptRouter C (authGMWProtocol 3 cap κ C)

/-- Three-party subroutine router machine `hetSessionRouter C (authGMWSubFamily 3 cap · κ C)`. -/
abbrev AuthGMWRSub3 (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 3)) :=
  hetSessionRouter C fun j => authGMWSubFamily 3 cap j κ C

/-- Package `(st, sub)` at the exact `State` type of `AuthGMWR3`. -/
def authGMWMkSt {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ C) : (AuthGMWR3 cap κ C).State :=
  (st, sub)

/-- Package `sub` at the exact `State` type of `AuthGMWRSub3`. -/
def authGMWMkSub {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) : (AuthGMWRSub3 cap κ C).State :=
  sub

/-- Exact probability that running `prog` from `(st, sub)` outputs `true`. -/
def AuthGMWRunsProb (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 3))
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ C)
    (prog : ProbOracleComp AuthGMWExecSpec3 Bool) (p : ℝ≥0∞) : Prop :=
  ((Machine.closeEval ((AuthGMWR3 cap κ C).runFrom prog (authGMWMkSt st sub))).map Prod.fst) true =
    p

/-- Continuation-passing Hoare triple for unit-returning environment schedules. -/
def AuthGMWRunsUnit (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 3))
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ C)
    (prog : ProbOracleComp AuthGMWExecSpec3 Unit)
    (P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop) : Prop :=
  ∀ (k : Unit → ProbOracleComp AuthGMWExecSpec3 Bool) (p : ℝ≥0∞),
    (∀ st' sub', P st' sub' → AuthGMWRunsProb cap κ C st' sub' (k ()) p) →
    AuthGMWRunsProb cap κ C st sub (prog >>= k) p

/-- Pure return law for `AuthGMWRunsProb`. -/
theorem AuthGMWRunsProb.pure_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C} (b : Bool) :
    AuthGMWRunsProb cap κ C st sub (pure b) (if b then 1 else 0) := by
  unfold AuthGMWRunsProb
  rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  cases b <;> simp

/-- Deterministic single-step law for `AuthGMWRunsProb`. -/
theorem AuthGMWRunsProb.step_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {q : _} {st st' : AuthGMWHybridState 3} {sub sub' : AuthGMWSubState 3 cap κ C} {r : _}
    {k : _ → ProbOracleComp AuthGMWExecSpec3 Bool} {p : ℝ≥0∞}
    (hq : Machine.closeEval (((AuthGMWR3 cap κ C).handle q).run (authGMWMkSt st sub)) =
      PMF.pure (r, authGMWMkSt st' sub'))
    (hk : AuthGMWRunsProb cap κ C st' sub' (k r) p) :
    AuthGMWRunsProb cap κ C st sub
      (ProbOracleComp.query (spec := AuthGMWExecSpec3) q >>= k) p := by
  unfold AuthGMWRunsProb at hk ⊢
  rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hq, PMF.pure_bind]
  exact hk

/-- Fair-coin single-step law for `AuthGMWRunsProb`. -/
theorem AuthGMWRunsProb.step_unifBool {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {q : _} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    {r : Bool → _} {st' : Bool → AuthGMWHybridState 3}
    {sub' : Bool → AuthGMWSubState 3 cap κ C}
    {k : _ → ProbOracleComp AuthGMWExecSpec3 Bool} {p₀ p₁ : ℝ≥0∞}
    (hq : Machine.closeEval (((AuthGMWR3 cap κ C).handle q).run (authGMWMkSt st sub)) =
      unifBool.eval.map fun b => (r b, authGMWMkSt (st' b) (sub' b)))
    (h0 : AuthGMWRunsProb cap κ C (st' false) (sub' false) (k (r false)) p₀)
    (h1 : AuthGMWRunsProb cap κ C (st' true) (sub' true) (k (r true)) p₁) :
    AuthGMWRunsProb cap κ C st sub (ProbOracleComp.query (spec := AuthGMWExecSpec3) q >>= k)
      (2⁻¹ * p₀ + 2⁻¹ * p₁) := by
  unfold AuthGMWRunsProb at h0 h1 ⊢
  rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hq, PMF.bind_map,
    PMF.map_bind]
  simp only [Function.comp_apply, PMF.bind_apply, eval_unifBool, PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat, tsum_bool]
  rw [h0, h1, add_comm]

/-- Coin-independent fair-coin step law for `AuthGMWRunsProb`. -/
theorem AuthGMWRunsProb.step_unifBool_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {q : _} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    {r : Bool → _} {st' : Bool → AuthGMWHybridState 3}
    {sub' : Bool → AuthGMWSubState 3 cap κ C}
    {k : _ → ProbOracleComp AuthGMWExecSpec3 Bool} {p : ℝ≥0∞}
    (hq : Machine.closeEval (((AuthGMWR3 cap κ C).handle q).run (authGMWMkSt st sub)) =
      unifBool.eval.map fun b => (r b, authGMWMkSt (st' b) (sub' b)))
    (hb : ∀ b : Bool, AuthGMWRunsProb cap κ C (st' b) (sub' b) (k (r b)) p) :
    AuthGMWRunsProb cap κ C st sub
      (ProbOracleComp.query (spec := AuthGMWExecSpec3) q >>= k) p := by
  have h := AuthGMWRunsProb.step_unifBool hq (hb false) (hb true)
  rwa [← add_mul, ENNReal.inv_two_add_inv_two, one_mul] at h

/-- Half-surviving fair-coin step law for `AuthGMWRunsProb`. -/
theorem AuthGMWRunsProb.step_unifBool_half {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {q : _} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    {r : Bool → _} {st' : Bool → AuthGMWHybridState 3}
    {sub' : Bool → AuthGMWSubState 3 cap κ C}
    {k : _ → ProbOracleComp AuthGMWExecSpec3 Bool} {p : ℝ≥0∞} (target : Bool)
    (hq : Machine.closeEval (((AuthGMWR3 cap κ C).handle q).run (authGMWMkSt st sub)) =
      unifBool.eval.map fun b => (r b, authGMWMkSt (st' b) (sub' b)))
    (ht : AuthGMWRunsProb cap κ C (st' target) (sub' target) (k (r target)) p)
    (hf : AuthGMWRunsProb cap κ C (st' (!target)) (sub' (!target)) (k (r (!target))) 0) :
    AuthGMWRunsProb cap κ C st sub
      (ProbOracleComp.query (spec := AuthGMWExecSpec3) q >>= k) (2⁻¹ * p) := by
  cases target
  · simpa using AuthGMWRunsProb.step_unifBool hq ht hf
  · simpa using AuthGMWRunsProb.step_unifBool hq hf ht

/-- Pure return law for `AuthGMWRunsUnit`. -/
theorem AuthGMWRunsUnit.pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop} (hs : P st sub) :
    AuthGMWRunsUnit cap κ C st sub (pure ()) P := fun _ _ hk => by
  rw [pure_bind]
  exact hk st sub hs

/-- Sequential composition law for `AuthGMWRunsUnit`. -/
theorem AuthGMWRunsUnit.bind {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    {m : ProbOracleComp AuthGMWExecSpec3 Unit} {f : Unit → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P Q : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop}
    (hm : AuthGMWRunsUnit cap κ C st sub m P)
    (hf : ∀ st' sub', P st' sub' → AuthGMWRunsUnit cap κ C st' sub' (f ()) Q) :
    AuthGMWRunsUnit cap κ C st sub (m >>= f) Q := fun k p hk => by
  rw [bind_assoc]
  exact hm _ p fun st' sub' hs' => hf st' sub' hs' k p hk

/-- Deterministic single-step law for `AuthGMWRunsUnit`. -/
theorem AuthGMWRunsUnit.step_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {q : _} {st st' : AuthGMWHybridState 3} {sub sub' : AuthGMWSubState 3 cap κ C} {r : _}
    {f : _ → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop}
    (hq : Machine.closeEval (((AuthGMWR3 cap κ C).handle q).run (authGMWMkSt st sub)) =
      PMF.pure (r, authGMWMkSt st' sub'))
    (hf : AuthGMWRunsUnit cap κ C st' sub' (f r) P) :
    AuthGMWRunsUnit cap κ C st sub
      (ProbOracleComp.query (spec := AuthGMWExecSpec3) q >>= f) P := fun k p hk => by
  rw [bind_assoc]
  exact AuthGMWRunsProb.step_pure hq (hf k p hk)

/-- Fair-coin single-step law for `AuthGMWRunsUnit`. -/
theorem AuthGMWRunsUnit.step_unifBool {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {q : _} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    {r : Bool → _} {st' : Bool → AuthGMWHybridState 3}
    {sub' : Bool → AuthGMWSubState 3 cap κ C}
    {f : _ → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop}
    (hq : Machine.closeEval (((AuthGMWR3 cap κ C).handle q).run (authGMWMkSt st sub)) =
      unifBool.eval.map fun b => (r b, authGMWMkSt (st' b) (sub' b)))
    (hf : ∀ b : Bool, AuthGMWRunsUnit cap κ C (st' b) (sub' b) (f (r b)) P) :
    AuthGMWRunsUnit cap κ C st sub
      (ProbOracleComp.query (spec := AuthGMWExecSpec3) q >>= f) P := fun k p hk => by
  rw [bind_assoc]
  exact AuthGMWRunsProb.step_unifBool_eq hq fun b => hf b k p hk

/-- Support-preservation single-step law for `AuthGMWRunsUnit`. -/
theorem AuthGMWRunsUnit.of_support {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {q : _} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    {f : _ → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P Q : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop}
    (hsupp : ∀ x ∈ (Machine.closeEval (((AuthGMWR3 cap κ C).handle q).run
        (authGMWMkSt st sub))).support, let (_, (st', sub')) := x; P st' sub')
    (hf : ∀ r st' sub', P st' sub' → AuthGMWRunsUnit cap κ C st' sub' (f r) Q) :
    AuthGMWRunsUnit cap κ C st sub
      (ProbOracleComp.query (spec := AuthGMWExecSpec3) q >>= f) Q := by
  intro k p hk
  unfold AuthGMWRunsProb
  rw [bind_assoc, Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
    PMF.map_bind, PMF.bind_apply]
  have hts : ∀ x, (Machine.closeEval (((AuthGMWR3 cap κ C).handle q).run (authGMWMkSt st sub))) x *
      ((Machine.closeEval ((AuthGMWR3 cap κ C).runFrom (f x.1 >>= k) x.2)).map Prod.fst) true =
      (Machine.closeEval (((AuthGMWR3 cap κ C).handle q).run (authGMWMkSt st sub))) x * p := by
    intro x
    by_cases hx : x ∈ (Machine.closeEval (((AuthGMWR3 cap κ C).handle q).run
        (authGMWMkSt st sub))).support
    · exact congrArg _ (hf x.1 x.2.1 x.2.2 (hsupp x hx) k p hk)
    · rw [PMF.mem_support_iff, not_not] at hx
      rw [hx, zero_mul, zero_mul]
  simp_rw [hts]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Range-induction law for `AuthGMWRunsUnit` over `List.range m`. -/
theorem AuthGMWRunsUnit.foldlM_range {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (f : ℕ → ProbOracleComp AuthGMWExecSpec3 Unit)
    (I : ℕ → AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop)
    (hstep : ∀ m st sub, I m st sub → AuthGMWRunsUnit cap κ C st sub (f m) (I (m + 1))) :
    ∀ m st sub, I 0 st sub →
      AuthGMWRunsUnit cap κ C st sub ((List.range m).foldlM (fun _ r => f r) ()) (I m) := by
  intro m
  induction m with
  | zero => intro st sub hs; exact AuthGMWRunsUnit.pure hs
  | succ m ih =>
    intro st sub hs
    rw [List.range_succ, List.foldlM_append]
    refine AuthGMWRunsUnit.bind (ih st sub hs) fun st' sub' hs' => ?_
    simp only [List.foldlM_cons, List.foldlM_nil]
    exact AuthGMWRunsUnit.bind (hstep m st' sub' hs') fun st'' sub'' hs'' =>
      AuthGMWRunsUnit.pure hs''

private theorem authGMWInit_eval_eq (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 3)) :
    let sub0 : AuthGMWSubState 3 cap κ C :=
      Fin.cases (MultiHComState.init 3 (authGMWMultiCap 3 cap κ))
        (fun e => HComMulState.init (authGMWPairCap cap κ)
          (pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C))
    (AuthGMWR3 cap κ C).init.eval = PMF.pure (authGMWMkSt {} sub0) := by
  intro sub0
  have hsubInit : (AuthGMWRSub3 cap κ C).init = pure (authGMWMkSub sub0) := by
    have hf : ∀ j : Fin (pairCount 3 + 1),
        (corruptRouter C (authGMWSubFamily 3 cap j κ C)).init = pure (sub0 j) := fun j =>
      Fin.cases rfl (fun _ => rfl) j
    change OracleComp.pi (fun j => (corruptRouter C (authGMWSubFamily 3 cap j κ C)).init) =
      pure (authGMWMkSub sub0)
    exact (congrArg OracleComp.pi (funext hf)).trans (OracleComp.pi_pure (authGMWMkSub sub0))
  have hcomp : (AuthGMWR3 cap κ C).init = pure (authGMWMkSt {} sub0) := by
    change ((AuthGMWRSub3 cap κ C).init >>= fun s2 =>
      pure (({} : AuthGMWHybridState 3) : (authGMWHybrid 3 cap κ C).State) >>= fun s1 =>
        pure (s1, s2)) = pure (authGMWMkSt {} sub0)
    refine (congrArg (· >>= _) hsubInit).trans ?_
    rw [pure_bind, pure_bind]
    rfl
  exact (congrArg ProbComp.eval hcomp).trans (ProbComp.eval_pure _)

/-- Bridge `AuthGMWRunsProb` from the initial state to `(exec ...).eval true`. -/
theorem eval_exec_of_authGMWRunsProb (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 3))
    (env : Environment 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWRealQ 3) (AuthGMWRealR 3))
    (z : List Bool) (p : ℝ≥0∞)
    (h : AuthGMWRunsProb cap κ C {}
      (Fin.cases (MultiHComState.init 3 (authGMWMultiCap 3 cap κ))
        (fun e => HComMulState.init (authGMWPairCap cap κ)
          (pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C)))
      (env κ z) p) :
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) C env κ z).eval true = p := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  change ((AuthGMWR3 cap κ C).init.eval.bind fun s =>
    (Machine.closeEval ((AuthGMWR3 cap κ C).runFrom (env κ z) s)).map Prod.fst) true = p
  rw [authGMWInit_eval_eq cap κ C, PMF.pure_bind]
  exact h

/-! ### Subroutine evaluation laws for `AuthGMWRSub3` and `AuthGMWR3` -/

/-- Pure return law for `AuthGMWRSub3.runFrom (liftHetMultiParty _)`. -/
theorem authGMWRunSub_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)} {α : Type} (a : α)
    (sub : AuthGMWSubState 3 cap κ C) :
    (AuthGMWRSub3 cap κ C).runFrom (liftHetMultiParty (pure a)) (authGMWMkSub sub) =
      pure (a, authGMWMkSub sub) := by
  have hp : liftHetMultiParty (m := pairCount 3 + 1) (n := 3)
      (SubIn := AuthGMWSubIn 3) (SubOut := AuthGMWSubOut 3)
      (NQ := fun j => RoutedNetQ 3 (AuthGMWSubIn 3 j) (AuthGMWSubBackQ 3 j))
      (NR := fun j => RoutedNetR (AuthGMWSubOut 3 j) (AuthGMWSubBackR 3 j))
      (pure a) = pure a := OracleComp.interpret_pure _ a
  rw [hp, Machine.runFrom_pure]

/-- Bind law for `AuthGMWRSub3.runFrom (liftHetMultiParty _)`. -/
theorem authGMWRunSub_bind {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)} {α β : Type}
    (m : ProbOracleComp (AuthGMWSubSpec 3) α) (k : α → ProbOracleComp (AuthGMWSubSpec 3) β)
    (sub : AuthGMWSubState 3 cap κ C) :
    (AuthGMWRSub3 cap κ C).runFrom (liftHetMultiParty (m >>= k)) (authGMWMkSub sub) =
      (AuthGMWRSub3 cap κ C).runFrom (liftHetMultiParty m) (authGMWMkSub sub) >>= fun x =>
        (AuthGMWRSub3 cap κ C).runFrom (liftHetMultiParty (k x.1)) x.2 := by
  rw [liftHetMultiParty_bind, Machine.runFrom_bind]

/-- Honest `fMultiHCom` query-bind law for `AuthGMWRSub3`. -/
theorem authGMWRunSub_qMH_bind {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)} {α : Type}
    {i : Fin 3} (hi : i ∉ C) (x : MultiHComInput 3)
    (k : Option (MultiHComOutput 3) → ProbOracleComp (AuthGMWSubSpec 3) α)
    (sub : AuthGMWSubState 3 cap κ C) :
    (AuthGMWRSub3 cap κ C).runFrom (liftHetMultiParty (authGMWQueryMH i x >>= k))
        (authGMWMkSub sub) =
      let res := (sub 0).stepInput i x
      (AuthGMWRSub3 cap κ C).runFrom (liftHetMultiParty (k res.1))
        (authGMWMkSub (Function.update sub 0 res.2)) := by
  rw [authGMWRunSub_bind]
  have h0 : (AuthGMWRSub3 cap κ C).runFrom (liftHetMultiParty (authGMWQueryMH i x))
      (authGMWMkSub sub) =
      pure (((sub 0).stepInput i x).1, authGMWMkSub (Function.update sub 0
        ((sub 0).stepInput i x).2)) :=
    runFrom_authGMWSub_qMH cap κ C i hi x sub
  rw [h0, pure_bind]

/-- Honest pairwise `fHComMul` query-bind law for `AuthGMWRSub3`. -/
theorem authGMWRunSub_qPair_bind {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)} {α : Type}
    {i j : Fin 3} (hne : i ≠ j) (hi : i ∉ C) (x : HComMulInput)
    (k : Option HComMulOutput → ProbOracleComp (AuthGMWSubSpec 3) α)
    (sub : AuthGMWSubState 3 cap κ C) :
    let e := findPair i j hne
    (AuthGMWRSub3 cap κ C).runFrom (liftHetMultiParty (authGMWQueryPair i j hne x >>= k))
        (authGMWMkSub sub) =
      let res := (sub e.succ).stepInput (pairRoleOf i j) x
      (AuthGMWRSub3 cap κ C).runFrom (liftHetMultiParty (k res.1))
        (authGMWMkSub (Function.update sub e.succ res.2)) := by
  intro e
  rw [authGMWRunSub_bind]
  have he : (AuthGMWRSub3 cap κ C).runFrom (liftHetMultiParty (authGMWQueryPair i j hne x))
      (authGMWMkSub sub) =
      pure (((sub e.succ).stepInput (pairRoleOf i j) x).1,
        authGMWMkSub (Function.update sub e.succ ((sub e.succ).stepInput (pairRoleOf i j) x).2)) :=
    runFrom_authGMWSub_qPair cap κ C i j hne hi x sub
  rw [he, pure_bind]

/-- Private-sample bind law for `AuthGMWRSub3`. -/
theorem authGMWRunSub_sample_bind {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)} {α β : Type}
    (p : ProbComp α) (k : α → ProbOracleComp (AuthGMWSubSpec 3) β)
    (sub : AuthGMWSubState 3 cap κ C) :
    (AuthGMWRSub3 cap κ C).runFrom (liftHetMultiParty (ProbOracleComp.sample p >>= k))
        (authGMWMkSub sub) =
      ProbOracleComp.sample p >>= fun a =>
        (AuthGMWRSub3 cap κ C).runFrom (liftHetMultiParty (k a)) (authGMWMkSub sub) := by
  rw [authGMWRunSub_bind, liftHetMultiParty_sample, Machine.runFrom_sample,
    map_eq_bind_pure_comp, bind_assoc]
  simp only [Function.comp_apply, pure_bind]

/-- Deterministic outer-network step law for `AuthGMWR3`. -/
theorem closeEval_authGMWNet_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {q : AuthGMWNetQ 3} {st st' : AuthGMWHybridState 3} {sub sub' : AuthGMWSubState 3 cap κ C}
    {r : AuthGMWNetR}
    (h : (AuthGMWRSub3 cap κ C).runFrom (liftHetMultiParty (authGMWNetHandle κ (cap κ) C q st))
        (authGMWMkSub sub) = pure ((r, st'), authGMWMkSub sub')) :
    Machine.closeEval (((AuthGMWR3 cap κ C).handle (.inr (.inr (.outer q)))).run
        (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl r), authGMWMkSt st' sub') := by
  refine (closeEval_authGMWReal_net_eq 3 cap κ C q st sub).trans ?_
  change (Machine.closeEval ((AuthGMWRSub3 cap κ C).runFrom
    (liftHetMultiParty (authGMWNetHandle κ (cap κ) C q st)) (authGMWMkSub sub))).map _ = _
  rw [h, Machine.closeEval_pure, PMF.pure_map]
  rfl

/-- Fair-coin outer-network step law for `AuthGMWR3`. -/
theorem closeEval_authGMWNet_unifBool {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {q : AuthGMWNetQ 3} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    {r : Bool → AuthGMWNetR} {st' : Bool → AuthGMWHybridState 3}
    {sub' : Bool → AuthGMWSubState 3 cap κ C}
    (h : (AuthGMWRSub3 cap κ C).runFrom (liftHetMultiParty (authGMWNetHandle κ (cap κ) C q st))
        (authGMWMkSub sub) =
      ProbOracleComp.sample unifBool >>= fun b => pure ((r b, st' b), authGMWMkSub (sub' b))) :
    Machine.closeEval (((AuthGMWR3 cap κ C).handle (.inr (.inr (.outer q)))).run
        (authGMWMkSt st sub)) =
      unifBool.eval.map fun b => (.inr (.inl (r b)), authGMWMkSt (st' b) (sub' b)) := by
  refine (closeEval_authGMWReal_net_eq 3 cap κ C q st sub).trans ?_
  change (Machine.closeEval ((AuthGMWRSub3 cap κ C).runFrom
    (liftHetMultiParty (authGMWNetHandle κ (cap κ) C q st)) (authGMWMkSub sub))).map _ = _
  rw [h, Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind]
  change (unifBool.eval.bind fun b => _) = unifBool.eval.bind _
  congr 1
  funext b
  rw [Machine.closeEval_pure, PMF.pure_map]
  rfl

/-- Honest party-input step law for `AuthGMWR3`. -/
theorem closeEval_authGMWEnvP_honest {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {i : Fin 3} (hi : i ∉ C) (x : AuthGMWInput 3)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ C) :
    Machine.closeEval (((AuthGMWR3 cap κ C).handle (.inl (i, x))).run (authGMWMkSt st sub)) =
      let res := (st.party i).onInput (cap κ) i x
      PMF.pure (res.1, authGMWMkSt (st.updParty i res.2) sub) := by
  have h := closeEval_authGMWReal_party 3 cap κ C i x st sub
  rw [ite_eq_right hi] at h
  exact h

/-- Corrupt `fMultiHCom` party-input step law for `AuthGMWR3`. -/
theorem closeEval_authGMWEnvMHIn_corrupt {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {i : Fin 3} (hi : i ∈ C) (x : MultiHComInput 3)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ C) :
    Machine.closeEval (((AuthGMWR3 cap κ C).handle (.inr (.inr (.sub 0 (.inl (i, x)))))).run
        (authGMWMkSt st sub)) =
      let res := (sub 0).stepInput i x
      PMF.pure (.inr (.inr ⟨0, .inl res.1⟩), authGMWMkSt st (Function.update sub 0 res.2)) := by
  have h := closeEval_authGMWReal_subNet_multiHCom 3 cap κ C (.inl (i, x)) st sub
  refine h.trans ?_
  simp only [routedPure, routeNet, hi, ↓reduceIte, authGMWMkSt]
  rfl

/-- Direct `fMultiHCom` backdoor step law for `AuthGMWR3`. -/
theorem closeEval_authGMWEnvMHBack {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (q : MultiHComBackdoor 3) (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ C) :
    Machine.closeEval (((AuthGMWR3 cap κ C).handle (.inr (.inr (.sub 0 (.inr q))))).run
        (authGMWMkSt st sub)) =
      let res := (sub 0).stepBackdoor q
      PMF.pure (.inr (.inr ⟨0, .inr res.1⟩), authGMWMkSt st (Function.update sub 0 res.2)) := by
  have h := closeEval_authGMWReal_subNet_multiHCom 3 cap κ C (.inr q) st sub
  refine h.trans ?_
  simp only [routedPure, routeNet, authGMWMkSt]
  rfl

/-- Corrupt pairwise `fHComMul` party-input step law for `AuthGMWR3`. -/
theorem closeEval_authGMWEnvPairIn_corrupt {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (e : Fin (pairCount 3)) {i : Fin 3} (hi : i ∈ C) {role : Fin 2}
    (hidx : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i = some role) (x : HComMulInput)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ C) :
    Machine.closeEval (((AuthGMWR3 cap κ C).handle (.inr (.inr (.sub e.succ (.inl (i, x)))))).run
        (authGMWMkSt st sub)) =
      let res := (sub e.succ).stepInput role x
      PMF.pure (.inr (.inr ⟨e.succ, .inl res.1⟩),
        authGMWMkSt st (Function.update sub e.succ res.2)) := by
  have h := closeEval_authGMWReal_subNet_pairMul 3 cap κ C e (.inl (i, x)) st sub
  refine h.trans ?_
  simp only [IdealFunctionality.routedStep, routeNet, hi, ↓reduceIte, IdealFunctionality.embedPair,
    hidx, fHComMul, Functor.map, StateT.map, StateT.run, pure_bind, ProbComp.eval_pure,
    PMF.pure_map, authGMWMkSt]
  rfl

/-- Deterministic pairwise `fHComMul` backdoor step law for `AuthGMWR3`. -/
theorem closeEval_authGMWEnvPairBack_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (e : Fin (pairCount 3)) (q : HComMulBackdoor)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ C)
    {r : HComMulBackR} {hm' : HComMulState}
    (hq : (sub e.succ).stepBackdoor q = pure (r, hm')) :
    Machine.closeEval (((AuthGMWR3 cap κ C).handle (.inr (.inr (.sub e.succ (.inr q))))).run
        (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inr ⟨e.succ, .inr r⟩), authGMWMkSt st (Function.update sub e.succ hm')) := by
  have h := closeEval_authGMWReal_subNet_pairMul 3 cap κ C e (.inr q) st sub
  refine h.trans ?_
  simp only [IdealFunctionality.routedStep, routeNet, IdealFunctionality.embedPair, fHComMul,
    Functor.map, StateT.map, StateT.run, hq, pure_bind, ProbComp.eval_pure, PMF.pure_map,
    authGMWMkSt]
  rfl

/-- Fair-coin pairwise `fHComMul` backdoor step law for `AuthGMWR3`. -/
theorem closeEval_authGMWEnvPairBack_unifBool {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (e : Fin (pairCount 3)) (q : HComMulBackdoor)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ C)
    {r : Bool → HComMulBackR} {hm' : Bool → HComMulState}
    (hq : (sub e.succ).stepBackdoor q = (unifBool >>= fun b => pure (r b, hm' b))) :
    Machine.closeEval (((AuthGMWR3 cap κ C).handle (.inr (.inr (.sub e.succ (.inr q))))).run
        (authGMWMkSt st sub)) =
      unifBool.eval.map fun b =>
        (.inr (.inr ⟨e.succ, .inr (r b)⟩),
          authGMWMkSt st (Function.update sub e.succ (hm' b))) := by
  have h := closeEval_authGMWReal_subNet_pairMul 3 cap κ C e (.inr q) st sub
  refine h.trans ?_
  simp only [IdealFunctionality.routedStep, routeNet, IdealFunctionality.embedPair, fHComMul,
    Functor.map, StateT.map, StateT.run, hq, bind_assoc, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, authGMWMkSt]
  rfl

/-! ### Well-formedness and pairwise `fHComMul` multiplication runners -/

/-- Well-formedness invariant on `AuthGMWSubState 3 cap κ C`: capacities match, no bank is aborted,
and each pairwise `fHComMul` holds `pairCorrupt` of `C`. -/
structure AuthGMWSubWF (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 3))
    (sub : AuthGMWSubState 3 cap κ C) : Prop where
  /-- Every `fMultiHCom 3` bank has capacity `authGMWMultiCap 3 cap κ`. -/
  mhCap : ∀ i : Fin 3, ((sub 0).bank i).cap = authGMWMultiCap 3 cap κ
  /-- No `fMultiHCom 3` bank is aborted. -/
  mhNab : ∀ i : Fin 3, ((sub 0).bank i).aborted = false
  /-- Every pairwise `fHComMul` bank has capacity `authGMWPairCap cap κ`. -/
  pairCap : ∀ (e : Fin (pairCount 3)) (r : Fin 2),
    ((sub e.succ).hcomAnd.hcom.bank r).cap = authGMWPairCap cap κ
  /-- No pairwise `fHComMul` bank is aborted. -/
  pairNab : ∀ (e : Fin (pairCount 3)) (r : Fin 2),
    ((sub e.succ).hcomAnd.hcom.bank r).aborted = false
  /-- Every pairwise `fHComMul` corruption set equals `pairCorrupt` of `C`. -/
  pairCor : ∀ e : Fin (pairCount 3),
    (sub e.succ).corrupt = pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C

/-- Initial subroutine state satisfies `AuthGMWSubWF`. -/
theorem authGMWSubWF_init (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 3)) :
    AuthGMWSubWF cap κ C
      (Fin.cases (MultiHComState.init 3 (authGMWMultiCap 3 cap κ))
        (fun e => HComMulState.init (authGMWPairCap cap κ)
          (pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C))) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- Updating session `0` (`fMultiHCom`) returns the new state at `0`. -/
theorem authGMWUpdSub0_zero {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (mh : MultiHComState 3) :
    Function.update sub 0 mh 0 = mh :=
  Function.update_self (0 : Fin (pairCount 3 + 1)) (mh : (authGMWSubFamily 3 cap 0 κ C).State) sub

/-- Updating session `0` (`fMultiHCom`) preserves every pairwise session `e.succ`. -/
theorem authGMWUpdSub0_succ {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (mh : MultiHComState 3) (e : Fin (pairCount 3)) :
    Function.update sub 0 mh e.succ = sub e.succ :=
  Function.update_of_ne (Fin.succ_ne_zero e) (mh : (authGMWSubFamily 3 cap 0 κ C).State) sub

/-- Updating pairwise session `e.succ` preserves session `0`. -/
theorem authGMWUpdSubPair_zero {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (e : Fin (pairCount 3)) (hm : HComMulState) :
    Function.update sub e.succ hm 0 = sub 0 :=
  Function.update_of_ne (Fin.succ_ne_zero e).symm
    (hm : (authGMWSubFamily 3 cap e.succ κ C).State) sub

/-- Updating pairwise session `e.succ` returns the new state at `e.succ`. -/
theorem authGMWUpdSubPair_self {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (e : Fin (pairCount 3)) (hm : HComMulState) :
    Function.update sub e.succ hm e.succ = hm :=
  Function.update_self e.succ (hm : (authGMWSubFamily 3 cap e.succ κ C).State) sub

/-- Updating pairwise session `e.succ` preserves every distinct pairwise session `e'.succ`. -/
theorem authGMWUpdSubPair_ne {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) {e e' : Fin (pairCount 3)} (hne : e' ≠ e)
    (hm : HComMulState) : Function.update sub e.succ hm e'.succ = sub e'.succ :=
  Function.update_of_ne (fun h => hne (Fin.succ_inj.mp h))
    (hm : (authGMWSubFamily 3 cap e.succ κ C).State) sub

/-- Updating session `0` twice collapses to the second update. -/
theorem authGMWUpdSub0_idem {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (mh₁ mh₂ : MultiHComState 3) :
    Function.update (Function.update sub 0 mh₁) 0 mh₂ = Function.update sub 0 mh₂ := by
  funext j
  refine Fin.cases ?_ (fun e => ?_) j
  · rw [authGMWUpdSub0_zero, authGMWUpdSub0_zero]
  · rw [authGMWUpdSub0_succ, authGMWUpdSub0_succ, authGMWUpdSub0_succ]

/-- Updating pairwise session `e.succ` twice collapses to the second update. -/
theorem authGMWUpdSubPair_idem {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (e : Fin (pairCount 3)) (hm₁ hm₂ : HComMulState) :
    Function.update (Function.update sub e.succ hm₁) e.succ hm₂ =
      Function.update sub e.succ hm₂ := by
  funext j
  refine Fin.cases ?_ (fun e' => ?_) j
  · rw [authGMWUpdSubPair_zero, authGMWUpdSubPair_zero, authGMWUpdSubPair_zero]
  · by_cases he : e' = e
    · subst he; rw [authGMWUpdSubPair_self, authGMWUpdSubPair_self]
    · rw [authGMWUpdSubPair_ne _ he, authGMWUpdSubPair_ne _ he, authGMWUpdSubPair_ne _ he]

/-- `AuthGMWSubWF` preservation when updating session `0`. -/
theorem authGMWSubWF_upd0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {sub : AuthGMWSubState 3 cap κ C} (hwf : AuthGMWSubWF cap κ C sub) {mh : MultiHComState 3}
    (hcap : ∀ i, (mh.bank i).cap = authGMWMultiCap 3 cap κ)
    (hnab : ∀ i, (mh.bank i).aborted = false) :
    AuthGMWSubWF cap κ C (Function.update sub 0 mh) :=
  ⟨fun i => by rw [authGMWUpdSub0_zero]; exact hcap i,
    fun i => by rw [authGMWUpdSub0_zero]; exact hnab i,
    fun e r => by rw [authGMWUpdSub0_succ]; exact hwf.pairCap e r,
    fun e r => by rw [authGMWUpdSub0_succ]; exact hwf.pairNab e r,
    fun e => by rw [authGMWUpdSub0_succ]; exact hwf.pairCor e⟩

/-- `AuthGMWSubWF` preservation when updating pairwise session `e.succ`. -/
theorem authGMWSubWF_updPair {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {sub : AuthGMWSubState 3 cap κ C} (hwf : AuthGMWSubWF cap κ C sub) (e : Fin (pairCount 3))
    {hm : HComMulState} (hcap : ∀ r, (hm.hcomAnd.hcom.bank r).cap = authGMWPairCap cap κ)
    (hnab : ∀ r, (hm.hcomAnd.hcom.bank r).aborted = false)
    (hcor : hm.corrupt = pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C) :
    AuthGMWSubWF cap κ C (Function.update sub e.succ hm) :=
  ⟨fun i => by rw [authGMWUpdSubPair_zero]; exact hwf.mhCap i,
    fun i => by rw [authGMWUpdSubPair_zero]; exact hwf.mhNab i,
    fun e' r => by
      by_cases he : e' = e
      · subst he; rw [authGMWUpdSubPair_self]; exact hcap r
      · rw [authGMWUpdSubPair_ne _ he]; exact hwf.pairCap e' r,
    fun e' r => by
      by_cases he : e' = e
      · subst he; rw [authGMWUpdSubPair_self]; exact hnab r
      · rw [authGMWUpdSubPair_ne _ he]; exact hwf.pairNab e' r,
    fun e' => by
      by_cases he : e' = e
      · subst he; rw [authGMWUpdSubPair_self]; exact hcor
      · rw [authGMWUpdSubPair_ne _ he]; exact hwf.pairCor e'⟩

private theorem runs_authGMWRunMul_finish {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (e : Fin (pairCount 3)) (mId : ℕ) (sp : MulSpec) (u v : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hmId : mId < authGMWPairCap cap κ)
    (hreq0 : ((sub e.succ).mulSlots mId).req 0 = some sp)
    (hd0 : ((sub e.succ).mulSlots mId).delivered 0 = false)
    (hd1 : ((sub e.succ).mulSlots mId).delivered 1 = false)
    (ha0 : ((sub e.succ).mulSlots mId).aborted 0 = false)
    (ha1 : ((sub e.succ).mulSlots mId).aborted 1 = false)
    (hU : ((sub e.succ).hcomAnd.hcom.bank 0).bits sp.idU = none)
    (hV : ((sub e.succ).hcomAnd.hcom.bank 1).bits sp.idV = none) :
    let hm1 : HComMulState :=
      (sub e.succ).setMul mId { (sub e.succ).mulSlots mId with shares := some (u, v) }
    let sl' : MulSlot :=
      { (sub e.succ).mulSlots mId with
        shares := some (u, v)
        outCommitted := fun _ => true
        delivered := fun _ => true }
    let hmF : HComMulState :=
      (((sub e.succ).setMul mId sl').setBankBit 0 sp.idU u).setBankBit 1 sp.idV v
    AuthGMWRunsUnit cap κ C st (Function.update sub e.succ hm1) (authGMWEnvRunMulFinish e mId)
      fun st' sub' => st' = st ∧ sub' = Function.update sub e.succ hmF := by
  intro hm1 sl' hmF
  let sl2 : MulSlot :=
    { (sub e.succ).mulSlots mId with
      shares := some (u, v)
      outCommitted := Function.update ((sub e.succ).mulSlots mId).outCommitted 0 true }
  let hm2 : HComMulState := ((sub e.succ).setMul mId sl2).setBankBit 0 sp.idU u
  have hst2 : hm1.stepBackdoor (.commitMulOut mId 0) = pure (.ack, hm2) := by
    simp [HComMulState.stepBackdoor, HComMulState.cap, hwf.pairCap e 0, hmId, hm1,
      HComMulState.setMul, hreq0, hU, hm2, sl2]
  let sl3 : MulSlot := { sl2 with outCommitted := Function.update sl2.outCommitted 1 true }
  let hm3 : HComMulState := (hm2.setMul mId sl3).setBankBit 1 sp.idV v
  have hst3 : hm2.stepBackdoor (.commitMulOut mId 1) = pure (.ack, hm3) := by
    simp [HComMulState.stepBackdoor, HComMulState.cap, hwf.pairCap e 0, hmId, hm2,
      HComMulState.setMul, HComMulState.setBankBit, hreq0, hV, hm3, sl3, sl2]
  let sl4 : MulSlot := { sl3 with delivered := Function.update sl3.delivered 0 true }
  let hm4 : HComMulState := hm3.setMul mId sl4
  have hst4 : hm3.stepBackdoor (.deliverMul mId 0) = pure (.ack, hm4) := by
    simp [HComMulState.stepBackdoor, HComMulState.cap, hwf.pairCap e 0, hmId, hm3, hm2,
      HComMulState.setMul, HComMulState.setBankBit, hreq0, ha0, hd0, sl3, sl2, hm4, sl4]
  let sl5 : MulSlot := { sl4 with delivered := Function.update sl4.delivered 1 true }
  let hm5 : HComMulState := hm4.setMul mId sl5
  have hst5 : hm4.stepBackdoor (.deliverMul mId 1) = pure (.ack, hm5) := by
    simp [HComMulState.stepBackdoor, HComMulState.cap, hwf.pairCap e 0, hmId, hm4, hm3, hm2,
      HComMulState.setMul, HComMulState.setBankBit, hreq0, ha1, hd1, sl4, sl3, sl2, hm5, sl5]
  have hhm5 : hm5 = hmF := by
    have hout : sl5.outCommitted = fun _ => true := by
      funext r; fin_cases r <;> simp [sl5, sl4, sl3, sl2]
    have hdel : sl5.delivered = fun _ => true := by
      funext r; fin_cases r <;> simp [sl5, sl4, sl3, sl2]
    have hsl : sl5 = sl' := by
      cases h0 : (sub e.succ).mulSlots mId
      simp only [sl5, sl4, sl3, sl2, h0] at hout hdel ⊢
      simp only [sl', h0, MulSlot.mk.injEq, true_and, and_true]
      exact ⟨hout, hdel⟩
    simp only [hm5, hm4, hm3, hm2, hmF, HComMulState.setMul, HComMulState.setBankBit,
      Function.update_idem, hsl]
  unfold authGMWEnvRunMulFinish
  refine AuthGMWRunsUnit.step_pure
    (closeEval_authGMWEnvPairBack_pure e _ st _ (by rw [authGMWUpdSubPair_self]; exact hst2)) ?_
  rw [authGMWUpdSubPair_idem]
  refine AuthGMWRunsUnit.step_pure
    (closeEval_authGMWEnvPairBack_pure e _ st _ (by rw [authGMWUpdSubPair_self]; exact hst3)) ?_
  rw [authGMWUpdSubPair_idem]
  refine AuthGMWRunsUnit.step_pure
    (closeEval_authGMWEnvPairBack_pure e _ st _ (by rw [authGMWUpdSubPair_self]; exact hst4)) ?_
  rw [authGMWUpdSubPair_idem]
  refine AuthGMWRunsUnit.step_pure
    (closeEval_authGMWEnvPairBack_pure e _ st _ (by rw [authGMWUpdSubPair_self]; exact hst5)) ?_
  rw [authGMWUpdSubPair_idem, hhm5]
  exact AuthGMWRunsUnit.pure ⟨rfl, rfl⟩

private theorem hm_stepBackdoor_computeMul_honest (hm : HComMulState) {mId : ℕ} {sp : MulSpec}
    {vA vB : Bool} (hlt : mId < hm.cap) (hsh : (hm.mulSlots mId).shares = none)
    (hreq0 : (hm.mulSlots mId).req 0 = some sp) (hreq1 : (hm.mulSlots mId).req 1 = some sp)
    (hA : (hm.hcomAnd.hcom.bank 0).bits sp.idA = some vA)
    (hB : (hm.hcomAnd.hcom.bank 1).bits sp.idB = some vB) (hcor : hm.corrupt = ∅) :
    hm.stepBackdoor (.computeMul mId false) =
      (unifBool >>= fun u => pure (.ack, hm.setMul mId
        { hm.mulSlots mId with shares := some (u, u ^^ (vA && vB)) })) := by
  dsimp only [HComMulState.stepBackdoor]
  rw [ite_eq_left hlt, hsh, Option.isNone_none, ite_eq_left rfl, hreq0, hreq1]
  dsimp only
  rw [ite_eq_left rfl, hA, hB]
  dsimp only
  rw [ite_eq_left hcor]

private theorem hm_stepBackdoor_computeMul_corrupt (hm : HComMulState) {mId : ℕ} {sp : MulSpec}
    {vA vB : Bool} (hlt : mId < hm.cap) (hsh : (hm.mulSlots mId).shares = none)
    (hreq0 : (hm.mulSlots mId).req 0 = some sp) (hreq1 : (hm.mulSlots mId).req 1 = some sp)
    (hA : (hm.hcomAnd.hcom.bank 0).bits sp.idA = some vA)
    (hB : (hm.hcomAnd.hcom.bank 1).bits sp.idB = some vB) (hcor : hm.corrupt ≠ ∅) :
    hm.stepBackdoor (.computeMul mId false) =
      pure (.ack, hm.setMul mId
        { hm.mulSlots mId with shares := some (hm.corruptMulShares vA vB false) }) := by
  dsimp only [HComMulState.stepBackdoor]
  rw [ite_eq_left hlt, hsh, Option.isNone_none, ite_eq_left rfl, hreq0, hreq1]
  dsimp only
  rw [ite_eq_left rfl, hA, hB]
  dsimp only
  rw [ite_eq_right hcor]

/-- Execute `authGMWEnvRunMul e mId` on a pairwise `fHComMul` session with fixed deterministic
shares `(u, v)` (when `corrupt ≠ ∅` and `corruptShare = false`) or uniform additive shares
`(u, u ^^ (vA && vB))` (when `corrupt = ∅`). -/
theorem runs_authGMWRunMul {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (e : Fin (pairCount 3)) (mId : ℕ) (sp : MulSpec) (vA vB : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hmId : mId < authGMWPairCap cap κ)
    (hreq0 : ((sub e.succ).mulSlots mId).req 0 = some sp)
    (hreq1 : ((sub e.succ).mulSlots mId).req 1 = some sp)
    (hsh : ((sub e.succ).mulSlots mId).shares = none)
    (hd0 : ((sub e.succ).mulSlots mId).delivered 0 = false)
    (hd1 : ((sub e.succ).mulSlots mId).delivered 1 = false)
    (ha0 : ((sub e.succ).mulSlots mId).aborted 0 = false)
    (ha1 : ((sub e.succ).mulSlots mId).aborted 1 = false)
    (hA : ((sub e.succ).hcomAnd.hcom.bank 0).bits sp.idA = some vA)
    (hB : ((sub e.succ).hcomAnd.hcom.bank 1).bits sp.idB = some vB)
    (hU : ((sub e.succ).hcomAnd.hcom.bank 0).bits sp.idU = none)
    (hV : ((sub e.succ).hcomAnd.hcom.bank 1).bits sp.idV = none) :
    AuthGMWRunsUnit cap κ C st sub (authGMWEnvRunMul e mId) fun st' sub' =>
      st' = st ∧ AuthGMWSubWF cap κ C sub' ∧
      (∀ j : Fin (pairCount 3 + 1), j ≠ e.succ → sub' j = sub j) ∧
      ∃ u v : Bool, (u ^^ v) = (vA && vB) ∧
        ((sub e.succ).corrupt = {1} → u = (vA && vB) ∧ v = false) ∧
        sub' e.succ =
          let sl := (sub e.succ).mulSlots mId
          let sl' : MulSlot :=
            { sl with
              shares := some (u, v)
              outCommitted := fun _ => true
              delivered := fun _ => true }
          (((sub e.succ).setMul mId sl').setBankBit 0 sp.idU u).setBankBit 1 sp.idV v := by
  have hwfF : ∀ u v : Bool, AuthGMWSubWF cap κ C (Function.update sub e.succ
      ((((sub e.succ).setMul mId { (sub e.succ).mulSlots mId with
          shares := some (u, v), outCommitted := fun _ => true, delivered := fun _ => true }
        ).setBankBit 0 sp.idU u).setBankBit 1 sp.idV v)) := fun u v =>
    authGMWSubWF_updPair hwf e
      (fun r => by fin_cases r <;> simp [HComMulState.setBankBit, HComMulState.setMul, hwf.pairCap])
      (fun r => by fin_cases r <;> simp [HComMulState.setBankBit, HComMulState.setMul, hwf.pairNab])
      (hwf.pairCor e)
  have hlt0 : mId < (sub e.succ).cap := by
    change mId < ((sub e.succ).hcomAnd.hcom.bank 0).cap
    rw [hwf.pairCap e 0]; exact hmId
  unfold authGMWEnvRunMul
  by_cases hcor : (sub e.succ).corrupt = ∅
  · have hcm := hm_stepBackdoor_computeMul_honest (sub e.succ) hlt0 hsh hreq0 hreq1 hA hB hcor
    refine AuthGMWRunsUnit.step_unifBool
      (closeEval_authGMWEnvPairBack_unifBool e _ st sub hcm) fun u => ?_
    intro k p hk
    refine runs_authGMWRunMul_finish e mId sp u (u ^^ (vA && vB)) hwf hmId hreq0 hd0 hd1 ha0 ha1
      hU hV k p fun st' sub' ⟨hst', hsub'⟩ => ?_
    subst hst'; subst hsub'
    refine hk st' _ ⟨rfl, hwfF u (u ^^ (vA && vB)),
      fun j hj => Function.update_of_ne hj _ _, u, u ^^ (vA && vB),
      by cases u <;> cases (vA && vB) <;> rfl, fun h1 => ?_, authGMWUpdSubPair_self _ _ _⟩
    rw [hcor] at h1
    exact absurd (Finset.mem_singleton_self 1) (h1 ▸ Finset.notMem_empty 1)
  · let uv := (sub e.succ).corruptMulShares vA vB false
    have hcm := hm_stepBackdoor_computeMul_corrupt (sub e.succ) hlt0 hsh hreq0 hreq1 hA hB hcor
    refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvPairBack_pure e _ st sub hcm) ?_
    intro k p hk
    refine runs_authGMWRunMul_finish e mId sp uv.1 uv.2 hwf hmId hreq0 hd0 hd1 ha0 ha1
      hU hV k p fun st' sub' ⟨hst', hsub'⟩ => ?_
    subst hst'; subst hsub'
    refine hk st' _ ⟨rfl, hwfF uv.1 uv.2,
      fun j hj => Function.update_of_ne hj _ _, uv.1, uv.2, ?_, fun h1 => ?_,
      authGMWUpdSubPair_self _ _ _⟩
    · dsimp only [uv, HComMulState.corruptMulShares]
      split_ifs <;> cases (vA && vB) <;> rfl
    · have h0 : (0 : Fin 2) ∉ (sub e.succ).corrupt := by rw [h1]; decide
      exact ⟨by simp [uv, HComMulState.corruptMulShares, h0],
        by simp [uv, HComMulState.corruptMulShares, h0]⟩

/-! ### Reusable `fMultiHCom` and `fHComMul` single-bank lemmas -/

/-- Apply a bank update function to sender `i`'s bank in `MultiHComState 3`. -/
def mhUpdBank (mh : MultiHComState 3) (i : Fin 3) (f : MultiHComBank 3 → MultiHComBank 3) :
    MultiHComState 3 :=
  { bank := Function.update mh.bank i (f (mh.bank i)) }

/-- Apply a bank update function to role `r`'s bank in `HComMulState`. -/
def hmUpdBank (hm : HComMulState) (r : Fin 2) (f : HComState → HComState) : HComMulState :=
  { hm with hcomAnd := { hm.hcomAnd with hcom :=
      { bank := Function.update hm.hcomAnd.hcom.bank r (f (hm.hcomAnd.hcom.bank r)) } } }

/-- Composing two `mhUpdBank` updates on the same sender collapses into one. -/
theorem mhUpdBank_idem (mh : MultiHComState 3) (i : Fin 3)
    (f g : MultiHComBank 3 → MultiHComBank 3) :
    mhUpdBank (mhUpdBank mh i f) i g = mhUpdBank mh i (fun bk => g (f bk)) := by
  simp [mhUpdBank]

/-- Composing two `hmUpdBank` updates on the same role collapses into one. -/
theorem hmUpdBank_idem (hm : HComMulState) (r : Fin 2) (f g : HComState → HComState) :
    hmUpdBank (hmUpdBank hm r f) r g = hmUpdBank hm r (fun bk => g (f bk)) := by
  simp [hmUpdBank]

/-- Committing an unused in-bounds slot in `MultiHComState` updates only `bits` in `bank i`. -/
theorem mh_stepInput_commit (mh : MultiHComState 3) (i : Fin 3) (id : ℕ) (b : Bool)
    (hlt : id < (mh.bank i).cap) (hnone : (mh.bank i).bits id = none) :
    mh.stepInput i (.commit id b) =
      (none, mhUpdBank mh i fun bk => { bk with bits := Function.update bk.bits id (some b) }) := by
  simp [MultiHComState.stepInput, mhUpdBank, hlt, hnone]

/-- Opening committed `ids` in `MultiHComState` updates only `opened` in `bank i`. -/
theorem mh_stepInput_openLin (mh : MultiHComState 3) (i : Fin 3) (ids : List ℕ)
    (hall : (mh.bank i).allCommitted ids = true) :
    mh.stepInput i (.openLin ids) =
      (none, mhUpdBank mh i fun bk =>
        { bk with opened := Function.update bk.opened ids (some (xorBits bk.bits ids)) }) := by
  simp [MultiHComState.stepInput, mhUpdBank, hall]

/-- Opening committed `ids` in `MultiHComState` with known XOR `v`. -/
theorem mh_stepInput_openLin_eq (mh : MultiHComState 3) (i : Fin 3) (ids : List ℕ) (v : Bool)
    (hall : (mh.bank i).allCommitted ids = true) (hv : xorBits (mh.bank i).bits ids = v) :
    mh.stepInput i (.openLin ids) =
      (none, mhUpdBank mh i fun bk =>
        { bk with opened := Function.update bk.opened ids (some v) }) := by
  rw [mh_stepInput_openLin mh i ids hall, mhUpdBank, mhUpdBank, hv]

/-- Delivering a committed slot in `MultiHComState` updates only `comDelivered` in `bank s`. -/
theorem mh_stepBackdoor_deliverCommit (mh : MultiHComState 3) (s r : Fin 3) (id : ℕ)
    (hne : r ≠ s) (hnab : (mh.bank s).aborted = false)
    (hsome : ((mh.bank s).bits id).isSome = true) :
    mh.stepBackdoor (.deliverCommit s id r) =
      (none, mhUpdBank mh s fun bk =>
        { bk with comDelivered := Function.update bk.comDelivered (id, r) true }) := by
  simp [MultiHComState.stepBackdoor, mhUpdBank, hne, hnab, hsome]

/-- Delivering an opened combination in `MultiHComState` updates `openDelivered` in `bank s`. -/
theorem mh_stepBackdoor_deliverOpen (mh : MultiHComState 3) (s r : Fin 3) (ids : List ℕ)
    (hne : r ≠ s) (hnab : (mh.bank s).aborted = false)
    (hsome : ((mh.bank s).opened ids).isSome = true) :
    mh.stepBackdoor (.deliverOpen s ids r) =
      (none, mhUpdBank mh s fun bk =>
        { bk with openDelivered := Function.update bk.openDelivered (ids, r) true }) := by
  simp [MultiHComState.stepBackdoor, mhUpdBank, hne, hnab, hsome]

/-- Committing an unused in-bounds slot in `HComMulState` updates only `bits` in `bank role`. -/
theorem hm_stepInput_commit (hm : HComMulState) (role : Fin 2) (id : ℕ) (b : Bool)
    (hlt : id < (hm.hcomAnd.hcom.bank role).cap)
    (hnone : (hm.hcomAnd.hcom.bank role).bits id = none) :
    hm.stepInput role (.commit id b) =
      (none, hmUpdBank hm role fun bk =>
        { bk with bits := Function.update bk.bits id (some b) }) := by
  simp [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepSender, hmUpdBank, hlt, hnone]

/-- Opening committed `ids` in `HComMulState` updates only `opened` in `bank role`. -/
theorem hm_stepInput_openLin (hm : HComMulState) (role : Fin 2) (ids : List ℕ)
    (hall : (hm.hcomAnd.hcom.bank role).allCommitted ids = true) :
    hm.stepInput role (.openLin ids) =
      (none, hmUpdBank hm role fun bk =>
        { bk with opened := Function.update bk.opened ids (some (xorBits bk.bits ids)) }) := by
  simp [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepSender, hmUpdBank, hall]

/-- Opening committed `ids` in `HComMulState` with known XOR `v`. -/
theorem hm_stepInput_openLin_eq (hm : HComMulState) (role : Fin 2) (ids : List ℕ) (v : Bool)
    (hall : (hm.hcomAnd.hcom.bank role).allCommitted ids = true)
    (hv : xorBits (hm.hcomAnd.hcom.bank role).bits ids = v) :
    hm.stepInput role (.openLin ids) =
      (none, hmUpdBank hm role fun bk =>
        { bk with opened := Function.update bk.opened ids (some v) }) := by
  rw [hm_stepInput_openLin hm role ids hall, hmUpdBank, hmUpdBank, hv]

/-- Delivering a committed slot in `HComMulState` updates only `comDelivered` in `bank role`. -/
theorem hm_stepBackdoor_deliverCommit (hm : HComMulState) (role : Fin 2) (id : ℕ)
    (hnab : (hm.hcomAnd.hcom.bank role).aborted = false)
    (hsome : ((hm.hcomAnd.hcom.bank role).bits id).isSome = true) :
    hm.stepBackdoor (.hcomAnd (.hcom ⟨role, .deliverCommit id⟩)) =
      pure (.hcomAnd none, hmUpdBank hm role fun bk =>
        { bk with comDelivered := Function.update bk.comDelivered id true }) := by
  simp [HComMulState.stepBackdoor, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
    HComState.stepBackdoor, hmUpdBank, hnab, hsome]

/-- Delivering an opening in `HComMulState` updates only `openDelivered` in `bank role`. -/
theorem hm_stepBackdoor_deliverOpen (hm : HComMulState) (role : Fin 2) (ids : List ℕ)
    (hnab : (hm.hcomAnd.hcom.bank role).aborted = false)
    (hsome : ((hm.hcomAnd.hcom.bank role).opened ids).isSome = true) :
    hm.stepBackdoor (.hcomAnd (.hcom ⟨role, .deliverOpen ids⟩)) =
      pure (.hcomAnd none, hmUpdBank hm role fun bk =>
        { bk with openDelivered := Function.update bk.openDelivered ids true }) := by
  simp [HComMulState.stepBackdoor, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
    HComState.stepBackdoor, hmUpdBank, hnab, hsome]

end Cslib.Crypto.Protocols.UC

end
