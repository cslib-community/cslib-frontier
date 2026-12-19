/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.APAKE
public import CslibFrontier.Crypto.Protocols.UC.Functionality.PAKE
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete negative attack witnesses: UC `fpake`, `fapake`, and `UC.Computational.EmulatesOn`

Concrete, non-vacuous negative UC attack witnesses certifying that both call-bounded statistical
`UC.Realizes` (for `fpake` and `fapake`) and strict-PPT computational `UC.Computational.EmulatesOn`
catch password- and secret-leaking protocols with explicit non-negligible distinguishing advantage
against **every** simulator:

7. **`fpake` / `fapake` (offline password-leaking & raw-verifier-leaking protocols):**
   - `pakeLeakProto` leaks party `0`'s `newSession` password directly on the network port. A
     call-bounded environment `pakeLeakEnv` (`PolyBounded (Polynomial.C 3)`) draws a uniform
     password from 4 distinct passwords (`Fin 4`), starts party `0`'s session, reads the adversary
     port, and checks recovery. In the real world (`dummyAdversary`) recovery succeeds with
     probability `1`; in `fpake` under `C = ∅`, at most one online `testPwd` guess can inspect the
     password, bounding every simulator's recovery probability by `2 / 4 = 1 / 2` and yielding
     `advantage ≥ 1 / 2` for every simulator `S` and every `κ`, proving
     `¬ Realizes (pakeLeakProto Key) (fpake sampleKey)`.
   - `apakeLeakProto` transmits the raw unmasked verifier on `storePwdFile` (and client password on
     `clientSession`) directly on the network port. A call-bounded environment `apakeLeakEnv`
     (`PolyBounded (Polynomial.C 3)`) draws a uniform password from `Fin 4`, registers it via
     `storePwdFile` under `C = ∅`, reads the adversary port, and checks recovery. Because `fapake`
     keeps uncompromised files hidden from every backdoor query under `C = ∅`, every simulator
     recovers the password with probability at most `1 / 4`, yielding `advantage ≥ 3 / 4 ≥ 1 / 2`
     for every simulator `S` and every `κ`, proving
     `¬ Realizes (apakeLeakProto Key) (fapake sampleKey)`.
8. **UC Computational Non-Realization (`UC.Computational.EmulatesOn`):**
   - `bitLeakProto` is a word-interface protocol where honest party `0` leaks its secret
     input bit `b : Bool` directly on the network port, contrasted with the silent ideal
     protocol `bitIdealProto`. Using `dummyAdversary` (`Adversary.isPPT_dummyAdversary`), an
     explicit strict-PPT environment `bitLeakEnv` (`bitLeakEnv.IsPPT`), and a uniform 1-bit
     strict-PPT auxiliary-input sampler `bitLeakSampler`, every simulator `S` incurs distinguishing
     advantage `≥ 1 / 2` at every `κ`, proving
     `¬ EmulatesOn leakPartyPort realBitLeakNetPort (Profile.all realBitLeakNetPort)
       (Profile.all idealBitSilentNetPort) bitLeakProto bitIdealProto`.
-/

public section

namespace CslibFrontierTests.Crypto.GameAttackWitnesses

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.PAKE
  Cslib.Crypto.Protocols.UC.APAKE Cslib.Crypto.Protocols.UC.Computational
  Cslib.Probability Turing.MultiTapeTM Polynomial
open scoped NNReal ENNReal

/-! ### Shared finite password alphabet and probability sum helper -/

/-- Four distinct 2-bit passwords for finite-domain PAKE/aPAKE attack witnesses. -/
private def pwOfFin4 : Fin 4 → List Bool
  | ⟨0, _⟩ => [false, false]
  | ⟨1, _⟩ => [false, true]
  | ⟨2, _⟩ => [true, false]
  | ⟨3, _⟩ => [true, true]

/-- `pwOfFin4` is injective. -/
private theorem pwOfFin4_injective : Function.Injective pwOfFin4 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [pwOfFin4]

/-- Fixed session identifier for the PAKE attack witness. -/
private def leakSid : PAKESessionId := ⟨[]⟩

/-- Fixed user identifier for the aPAKE attack witness. -/
private def leakUid : APAKEUserId := ⟨[]⟩

/-- Computable check whether a routed network reply equals `.inr (some pw)` without requiring
`DecidableEq Out`. -/
private def isLeakedPw {Out : Type} (pw : List Bool) :
    RoutedNetR Out (Option (List Bool)) → Bool
  | .inr (some w) => w == pw
  | _ => false

/-- If `f a` holds for at most one `i : Fin 4` per outcome `a`, then summing the `true`
probabilities of `μ.map (fun a => f a i)` over `i : Fin 4` is at most `1`. -/
private theorem sum_map_eq_true_le_one {α : Type} (μ : PMF α) (f : α → Fin 4 → Bool)
    (hf : ∀ a, ∑ i : Fin 4, (if f a i = true then (1 : ℝ≥0∞) else 0) ≤ 1) :
    ∑ i : Fin 4, (μ.map fun a => f a i) true ≤ 1 := by
  have hrew : ∀ i : Fin 4, (μ.map fun a => f a i) true =
      ∑' a : α, μ a * (if f a i = true then (1 : ℝ≥0∞) else 0) := by
    intro i
    rw [PMF.map_apply]
    refine tsum_congr fun a => ?_
    cases f a i <;> simp
  simp_rw [hrew]
  have hswap : ∑ i : Fin 4, ∑' a : α, μ a * (if f a i = true then (1 : ℝ≥0∞) else 0) =
      ∑' a : α, μ a * ∑ i : Fin 4, (if f a i = true then (1 : ℝ≥0∞) else 0) := by
    simp only [Fin.sum_univ_four, ← tsum_add, mul_add]
  rw [hswap]
  calc
    ∑' a : α, μ a * ∑ i : Fin 4, (if f a i = true then (1 : ℝ≥0∞) else 0)
        ≤ ∑' a : α, μ a * 1 := tsum_le_tsum fun a => by gcongr; exact hf a
    _ = 1 := by simp [PMF.tsum_coe]

/-- For `isLeakedPw (pwOfFin4 i)`, at most one `i : Fin 4` matches any fixed routed reply `rep`. -/
private theorem sum_indicator_isLeakedPw_le_one {Out : Type}
    (rep : RoutedNetR Out (Option (List Bool))) :
    ∑ i : Fin 4, (if isLeakedPw (pwOfFin4 i) rep = true then (1 : ℝ≥0∞) else 0) ≤ 1 := by
  cases rep with
  | inl _ => simp [isLeakedPw]
  | inr o =>
    cases o with
    | none => simp [isLeakedPw]
    | some w =>
      by_cases h : ∃ j : Fin 4, w = pwOfFin4 j
      · rcases h with ⟨j, rfl⟩
        rw [Finset.sum_eq_single j]
        · simp [isLeakedPw]
        · intro i _ hij
          have hne : pwOfFin4 j ≠ pwOfFin4 i := fun heq => hij (pwOfFin4_injective heq).symm
          simp [isLeakedPw, beq_eq_false_iff_ne.mpr hne]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · push Not at h
        have hzero : ∀ i : Fin 4,
            (if isLeakedPw (pwOfFin4 i) (Sum.inr (some w) : RoutedNetR Out _) = true then
              (1 : ℝ≥0∞) else 0) = 0 := fun i => by
          simp [isLeakedPw, beq_eq_false_iff_ne.mpr (h i)]
        simp [hzero]

/-! ### 7a. `fpake` offline password-leaking protocol (`¬ UC.Realizes`) -/

/-- Insecure PAKE protocol that leaks party `0`'s password directly on the network port. -/
def pakeLeakProto (Key : Type) :
    Protocol 2 PAKEInput (PAKEOutput Key) Unit (Option (List Bool)) := fun _ _ =>
  { State := Option (List Bool)
    init := pure none
    handle
      | .inl (i, .newSession _ pw), s =>
        if i = 0 then pure (none, some pw) else pure (none, s)
      | .inl _, s => pure (none, s)
      | .inr (), s => pure (s, s) }

/-- Call-bounded environment distinguishing `pakeLeakProto` from `fpake` under `C = ∅`: samples a
uniform password from `pwOfFin4`, opens party `0`'s session, queries the adversary port once, and
checks whether the adversary recovered the password. -/
def pakeLeakEnv (Key : Type) :
    Environment 2 PAKEInput (PAKEOutput Key)
      (RoutedNetQ 2 PAKEInput Unit) (RoutedNetR (PAKEOutput Key) (Option (List Bool))) :=
  fun _ _ => do
    let idx ← ProbOracleComp.sample (ProbComp.unifFin 3)
    let _ ← queryParty (0 : Fin 2) (.newSession leakSid (pwOfFin4 idx))
    let rep ← queryAdv (.inr ())
    return isLeakedPw (pwOfFin4 idx) rep

/-- `pakeLeakEnv` uses at most 3 calls in total (1 coin sample + 2 queries). -/
theorem pakeLeakEnv_polyBounded (Key : Type) :
    (pakeLeakEnv Key).PolyBounded (Polynomial.C 3) := by
  intro κ z
  rw [Polynomial.eval_C, show (3 : ℕ) = 1 + (1 + (1 + 0)) by norm_num]
  refine (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query 3)).bind fun idx => ?_
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1)
    (Sum.inr (Sum.inl (0, PAKEInput.newSession leakSid (pwOfFin4 idx))))).bind fun _ => ?_
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1)
    (Sum.inr (Sum.inr (Sum.inr ())))).bind fun rep => ?_
  exact OracleComp.IsCostBounded.pure _ 0

/-- In the real execution `(pakeLeakProto, dummyAdversary)`, `pakeLeakEnv` outputs `true` with
probability `1`. -/
private theorem eval_exec_pakeLeakProto (Key : Type) (κ : ℕ) :
    (exec (pakeLeakProto Key)
      (dummyAdversary 2 (RoutedNetQ 2 PAKEInput Unit)
        (RoutedNetR (PAKEOutput Key) (Option (List Bool))))
      ∅ (pakeLeakEnv Key) κ []).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, pakeLeakEnv]
  uc_norm
  simp only [corruptRouter, pakeLeakProto, routeNet, Finset.notMem_empty, ↓reduceIte,
    StateT.run, Functor.map, StateT.map, pure_bind, Machine.closeProgram_pure, ProbComp.eval_pure,
    PMF.pure_bind, isLeakedPw, beq_self_eq_true, PMF.bind_const]

/-- Single-session `fpake` state under `C = ∅` with party `0` registered on `leakSid`. -/
private def pakeSingleState {Key : Type} (κ : ℕ) (pw : List Bool) (st : PAKEStatus)
    (k? : Option Key) : PAKEState Key :=
  ({ secParam := κ, corrupt0 := false, corrupt1 := false } : PAKEState Key).setRecord 0 leakSid
    { password := pw, status := st, key := k? }

private theorem pakeSingleState_getRecord {Key : Type} (κ : ℕ) (pw : List Bool) (st : PAKEStatus)
    (k? : Option Key) (p : Fin 2) (sid : PAKESessionId) :
    (pakeSingleState κ pw st k?).getRecord p sid =
      if p = 0 ∧ sid = leakSid then some { password := pw, status := st, key := k? } else none := by
  simp [pakeSingleState, PAKEState.getRecord, PAKEState.setRecord,
    Cslib.ForMathlib.List.lookup_upsertAssoc, PAKESessionKey.mk.injEq]

private theorem pakeSingleState_setRecord_self {Key : Type} (κ : ℕ) (pw : List Bool)
    (st st' : PAKEStatus) (k? k?' : Option Key) :
    (pakeSingleState κ pw st k?).setRecord 0 leakSid
      { password := pw, status := st', key := k?' } =
      pakeSingleState κ pw st' k?' := by
  simp [pakeSingleState, PAKEState.setRecord, Cslib.ForMathlib.List.upsertAssoc]

private theorem pakeSingleState_freshPartnerKey {Key : Type} (κ : ℕ) (pw pw' : List Bool)
    (st : PAKEStatus) (k? : Option Key) :
    (pakeSingleState κ pw st k?).freshPartnerKey 0 leakSid pw' = none := by
  rw [PAKEState.freshPartnerKey, pakeSingleState_getRecord]
  simp [PAKEState.isCorrupt, pakeSingleState, PAKEState.setRecord]

private noncomputable def fpakeNetStep {Key : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (s : PAKEState Key) :
    PMF (RoutedNetR (PAKEOutput Key) PAKEBackR × PAKEState Key) :=
  Machine.closeEval (((corruptRouter ∅ ((fpake sampleKey).toProtocol κ ∅)).handle (.inr q)).run s)

private theorem fpakeNetStep_inl {Key : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (i : Fin 2) (x : PAKEInput) (s : PAKEState Key) :
    fpakeNetStep sampleKey κ (.inl (i, x)) s = PMF.pure (.inl none, s) := by
  exact closeEval_corruptRouter_inr_inl_notMem ∅
    ((fpake sampleKey).toProtocol κ ∅) (Finset.notMem_empty i) x s

private theorem fpakeNetStep_inr {Key : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (bq : PAKEBackQ Key) (s : PAKEState Key) :
    fpakeNetStep sampleKey κ (.inr bq) s =
      (fpakeOnBackdoor sampleKey bq s).eval.map fun (r, s') => (.inr r, s') := by
  have h := closeEval_corruptRouter_inr_inr ∅ ((fpake sampleKey).toProtocol κ ∅) bq s
  exact h.trans (congrArg (PMF.map _) (Machine.closeEval_sample _))

/-- Rewrite the password inside a single-session `fpake` state while keeping `(st, k?)`. -/
private def pakeSwapPw {Key : Type} (pw₂ : List Bool) (s : PAKEState Key) : PAKEState Key :=
  match s.getRecord 0 leakSid with
  | some rec => pakeSingleState s.secParam pw₂ rec.status rec.key
  | none => s

/-- Invariant asserting that `s` is a closed single-session `fpake` state holding `pw₁`. -/
private def pakeClosedInv {Key : Type} (κ : ℕ) (pw₁ : List Bool) (s : PAKEState Key) : Prop :=
  ∃ st k?, (st ≠ .fresh ∨ k?.isSome = true) ∧ s = pakeSingleState κ pw₁ st k?

/-- Once `(0, leakSid)` is closed (`status ≠ .fresh ∨ key.isSome`), `fpake`'s backdoor output
distribution on any network program is completely independent of the stored password. -/
private theorem fpake_closed_output_indep {Key α : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
        (RoutedNetR (PAKEOutput Key) PAKEBackR)) α)
    (pw₁ pw₂ : List Bool) (st : PAKEStatus) (k? : Option Key)
    (hclosed : st ≠ .fresh ∨ k?.isSome = true) :
    (ProbOracleComp.runWith (fpakeNetStep sampleKey κ) prog
      (pakeSingleState κ pw₁ st k?)).map Prod.fst =
    (ProbOracleComp.runWith (fpakeNetStep sampleKey κ) prog
      (pakeSingleState κ pw₂ st k?)).map Prod.fst := by
  have hsim := ProbOracleComp.runWith_map_fst_simulation_of_invariant
    (fpakeNetStep sampleKey κ) (fpakeNetStep sampleKey κ)
    (fun s => PMF.pure (pakeSwapPw pw₂ s)) (pakeClosedInv κ pw₁)
    (fun q s hs a s' hmem => by
      rcases hs with ⟨st₀, k₀?, hc₀, rfl⟩
      rcases q with ⟨i, x⟩ | bq
      · rw [fpakeNetStep_inl, PMF.mem_support_pure_iff] at hmem
        rcases Prod.mk.inj hmem with ⟨_, rfl⟩
        exact ⟨st₀, k₀?, hc₀, rfl⟩
      · rw [fpakeNetStep_inr, PMF.mem_support_map_iff] at hmem
        rcases hmem with ⟨⟨r, s''⟩, hs'', heq⟩
        rcases Prod.mk.inj heq with ⟨_, rfl⟩
        cases bq with
        | listSessions | readSession _ _ =>
          simp only [fpakeOnBackdoor, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs''
          rcases Prod.mk.inj hs'' with ⟨_, rfl⟩
          exact ⟨st₀, k₀?, hc₀, rfl⟩
        | testPwd sid p g =>
          have hguard : (st₀ == .fresh && k₀?.isNone) = false := testGuard_eq_false_of_closed hc₀
          simp only [fpakeOnBackdoor, pakeSingleState_getRecord] at hs''
          split_ifs at hs''
          · simp only [hguard, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
              PMF.mem_support_pure_iff] at hs''
            rcases Prod.mk.inj hs'' with ⟨_, rfl⟩
            exact ⟨st₀, k₀?, hc₀, rfl⟩
          · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs''
            rcases Prod.mk.inj hs'' with ⟨_, rfl⟩
            exact ⟨st₀, k₀?, hc₀, rfl⟩
        | newKey sid p chosen? =>
          simp only [fpakeOnBackdoor, pakeSingleState_getRecord] at hs''
          split_ifs at hs'' with hps
          · rcases hps with ⟨rfl, rfl⟩
            cases k₀? with
            | some k =>
              simp only [Option.isSome_some, ↓reduceIte, ProbComp.eval_pure,
                PMF.mem_support_pure_iff] at hs''
              rcases Prod.mk.inj hs'' with ⟨_, rfl⟩
              exact ⟨st₀, some k, hc₀, rfl⟩
            | none =>
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                pakeSingleState_freshPartnerKey, pakeSingleState_setRecord_self] at hs''
              cases st₀ with
              | fresh => simp at hc₀
              | interrupted =>
                simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
                  PMF.mem_support_pure_iff] at hs''
                rcases hs'' with ⟨k, _, heq'⟩
                rcases Prod.mk.inj heq' with ⟨_, rfl⟩
                exact ⟨.interrupted, some k, Or.inr rfl, rfl⟩
              | compromised =>
                cases chosen? with
                | some k =>
                  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs''
                  rcases Prod.mk.inj hs'' with ⟨_, rfl⟩
                  exact ⟨.compromised, some k, Or.inr rfl, rfl⟩
                | none =>
                  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
                    PMF.mem_support_pure_iff] at hs''
                  rcases hs'' with ⟨k, _, heq'⟩
                  rcases Prod.mk.inj heq' with ⟨_, rfl⟩
                  exact ⟨.compromised, some k, Or.inr rfl, rfl⟩
          · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs''
            rcases Prod.mk.inj hs'' with ⟨_, rfl⟩
            exact ⟨st₀, k₀?, hc₀, rfl⟩)
    (fun q s hs => by
      rcases hs with ⟨st₀, k₀?, hc₀, rfl⟩
      have hswap : ∀ (st' : PAKEStatus) (k?' : Option Key),
          pakeSwapPw pw₂ (pakeSingleState κ pw₁ st' k?') =
          pakeSingleState κ pw₂ st' k?' := fun st' k?' => by
        rw [pakeSwapPw, pakeSingleState_getRecord]
        simp only [and_self, ↓reduceIte]
        rfl
      rw [PMF.pure_bind, hswap]
      rcases q with ⟨i, x⟩ | bq
      · rw [fpakeNetStep_inl, fpakeNetStep_inl]
        simp [hswap]
      · rw [fpakeNetStep_inr, fpakeNetStep_inr]
        simp only [PMF.bind_map, Function.comp_def]
        cases bq with
        | listSessions =>
          have hv : (pakeSingleState κ pw₁ st₀ k₀?).sessionViews =
              (pakeSingleState κ pw₂ st₀ k₀?).sessionViews := by
            simp [pakeSingleState, PAKEState.sessionViews, PAKEState.setRecord,
              Cslib.ForMathlib.List.upsertAssoc]
          simp [fpakeOnBackdoor, hswap, hv]
        | readSession sid p =>
          have hv : (pakeSingleState κ pw₁ st₀ k₀?).getView p sid =
              (pakeSingleState κ pw₂ st₀ k₀?).getView p sid := by
            simp [PAKEState.getView, pakeSingleState_getRecord]
          simp [fpakeOnBackdoor, hswap, hv]
        | testPwd sid p g =>
          have hguard : (st₀ == .fresh && k₀?.isNone) = false := testGuard_eq_false_of_closed hc₀
          simp only [fpakeOnBackdoor, pakeSingleState_getRecord]
          split_ifs <;> simp [hguard, hswap]
        | newKey sid p chosen? =>
          simp only [fpakeOnBackdoor, pakeSingleState_getRecord]
          split_ifs with hps
          · rcases hps with ⟨rfl, rfl⟩
            cases k₀? with
            | some k => simp [hswap]
            | none =>
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                pakeSingleState_freshPartnerKey, pakeSingleState_setRecord_self,
                PAKEPartyRecord.toView_mk]
              cases st₀ with
              | fresh => simp at hc₀
              | interrupted =>
                have hsec : (pakeSingleState (Key := Key) κ pw₁ .interrupted none).secParam = κ ∧
                    (pakeSingleState (Key := Key) κ pw₂ .interrupted none).secParam = κ :=
                  ⟨rfl, rfl⟩
                simp [hsec.1, hsec.2, Function.comp_def, PMF.map, hswap]
              | compromised =>
                cases chosen? with
                | some k => simp [hswap]
                | none =>
                  have hsec : (pakeSingleState (Key := Key) κ pw₁ .compromised none).secParam = κ ∧
                      (pakeSingleState (Key := Key) κ pw₂ .compromised none).secParam = κ :=
                    ⟨rfl, rfl⟩
                  simp [hsec.1, hsec.2, Function.comp_def, PMF.map, hswap]
          · simp [hswap])
    prog (pakeSingleState κ pw₁ st k?) ⟨st, k?, hclosed, rfl⟩
  have hswap0 : pakeSwapPw pw₂ (pakeSingleState κ pw₁ st k?) = pakeSingleState κ pw₂ st k? := by
    rw [pakeSwapPw, pakeSingleState_getRecord]
    simp only [and_self, ↓reduceIte]
    rfl
  simpa [hswap0] using hsim

/-- Single-online-guess bound for `fpake` under `C = ∅`: for any network program `prog` and any
1-hot predicate `f : α → Fin 4 → Bool`, summing the success probabilities over the 4 passwords
`pwOfFin4 i` yields at most `2`. -/
private theorem fpake_fresh_sum_le_two {Key α : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
        (RoutedNetR (PAKEOutput Key) PAKEBackR)) α)
    (f : α → Fin 4 → Bool)
    (hf : ∀ a, ∑ i : Fin 4, (if f a i = true then (1 : ℝ≥0∞) else 0) ≤ 1) :
    ∑ i : Fin 4, ((ProbOracleComp.runWith (fpakeNetStep sampleKey κ) prog
      (pakeSingleState κ (pwOfFin4 i) .fresh none)).map fun p => f p.1 i) true ≤ 2 := by
  induction prog using ProbOracleComp.induction with
  | pure a =>
    have h := sum_map_eq_true_le_one (PMF.pure a) f hf
    simpa [ProbOracleComp.runWith_pure] using h.trans (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  | sample_bind m cont ih =>
    simp_rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_unifFin,
      PMF.map_bind, PMF.bind_map, Function.comp_def]
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, tsum_fintype]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ x : Fin (m + 1), ∑ i : Fin 4, ((ProbOracleComp.runWith (fpakeNetStep sampleKey κ)
            (cont x) (pakeSingleState κ (pwOfFin4 i) .fresh none)).map fun p => f p.1 i) true
          ≤ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ _x : Fin (m + 1), (2 : ℝ≥0∞) := by
            gcongr with x
            exact ih x
      _ = 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
            (ENNReal.natCast_ne_top _), one_mul]
  | query_bind q cont ih =>
    simp_rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
    rcases q with ⟨p, x⟩ | bq
    · simp_rw [fpakeNetStep_inl, PMF.pure_bind]
      exact ih (.inl none)
    · simp_rw [fpakeNetStep_inr, PMF.bind_map, Function.comp_def]
      cases bq with
      | listSessions =>
        have hv : ∀ i : Fin 4,
            (pakeSingleState (Key := Key) κ (pwOfFin4 i) .fresh none).sessionViews =
            [({ party := 0, sid := leakSid }, ⟨.fresh, false⟩)] := fun i => by
          simp [pakeSingleState, PAKEState.sessionViews, PAKEState.setRecord,
            Cslib.ForMathlib.List.upsertAssoc]
        simp_rw [fpakeOnBackdoor, ProbComp.eval_pure, PMF.pure_bind, hv]
        exact ih _
      | readSession sid p =>
        have hv : ∀ i : Fin 4,
            (pakeSingleState (Key := Key) κ (pwOfFin4 i) .fresh none).getView p sid =
            if p = 0 ∧ sid = leakSid then some ⟨.fresh, false⟩ else none := fun i => by
          simp [PAKEState.getView, pakeSingleState_getRecord]
        simp_rw [fpakeOnBackdoor, ProbComp.eval_pure, PMF.pure_bind, hv]
        exact ih _
      | newKey sid p chosen? =>
        by_cases hps : p = 0 ∧ sid = leakSid
        · rcases hps with ⟨rfl, rfl⟩
          have hstep : ∀ i : Fin 4,
              ((fpakeOnBackdoor sampleKey (.newKey leakSid 0 chosen?)
                (pakeSingleState κ (pwOfFin4 i) .fresh none)).eval.bind fun x =>
                (ProbOracleComp.runWith (fpakeNetStep sampleKey κ) (cont (.inr x.1)) x.2).map
                  fun p => f p.1 i) true =
              ∑' k : Key, (sampleKey κ).eval k *
                (((ProbOracleComp.runWith (fpakeNetStep sampleKey κ)
                  (cont (.inr (.keyDelivered (some ⟨.fresh, true⟩))))
                  (pakeSingleState κ (pwOfFin4 0) .fresh (some k))).map Prod.fst).map
                    fun a => f a i) true := by
            intro i
            have hsec : (pakeSingleState (Key := Key) κ (pwOfFin4 i) .fresh none).secParam = κ :=
              rfl
            simp only [fpakeOnBackdoor, pakeSingleState_getRecord, and_self, ↓reduceIte,
              Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
              pakeSingleState_freshPartnerKey, pakeSingleState_setRecord_self,
              PAKEPartyRecord.toView_mk, hsec, ProbComp.eval_bind,
              ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply]
            refine tsum_congr fun k => congrArg ((sampleKey κ).eval k * ·) ?_
            have hind := fpake_closed_output_indep sampleKey κ
              (cont (.inr (.keyDelivered (some ⟨.fresh, true⟩))))
              (pwOfFin4 i) (pwOfFin4 0) .fresh (some k) (Or.inr rfl)
            have hcomp : (ProbOracleComp.runWith (fpakeNetStep sampleKey κ)
                (cont (.inr (.keyDelivered (some ⟨.fresh, true⟩))))
                (pakeSingleState κ (pwOfFin4 i) .fresh (some k))).map (fun p => f p.1 i) =
                ((ProbOracleComp.runWith (fpakeNetStep sampleKey κ)
                  (cont (.inr (.keyDelivered (some ⟨.fresh, true⟩))))
                  (pakeSingleState κ (pwOfFin4 i) .fresh (some k))).map Prod.fst).map
                  fun a => f a i := by
              rw [PMF.map_comp]; rfl
            rw [hcomp, hind]
          simp_rw [hstep]
          have hswap : ∑ i : Fin 4, ∑' k : Key, (sampleKey κ).eval k *
              (((ProbOracleComp.runWith (fpakeNetStep sampleKey κ)
                (cont (.inr (.keyDelivered (some ⟨.fresh, true⟩))))
                (pakeSingleState κ (pwOfFin4 0) .fresh (some k))).map Prod.fst).map
                  fun a => f a i) true =
              ∑' k : Key, (sampleKey κ).eval k *
                ∑ i : Fin 4, (((ProbOracleComp.runWith (fpakeNetStep sampleKey κ)
                  (cont (.inr (.keyDelivered (some ⟨.fresh, true⟩))))
                  (pakeSingleState κ (pwOfFin4 0) .fresh (some k))).map Prod.fst).map
                    fun a => f a i) true := by
            simp only [Fin.sum_univ_four, ← tsum_add, mul_add]
          rw [hswap]
          calc
            ∑' k : Key, (sampleKey κ).eval k *
                ∑ i : Fin 4, (((ProbOracleComp.runWith (fpakeNetStep sampleKey κ)
                  (cont (.inr (.keyDelivered (some ⟨.fresh, true⟩))))
                  (pakeSingleState κ (pwOfFin4 0) .fresh (some k))).map Prod.fst).map
                    fun a => f a i) true
                ≤ ∑' k : Key, (sampleKey κ).eval k * 1 :=
                  tsum_le_tsum fun k => by gcongr; exact sum_map_eq_true_le_one _ f hf
            _ = 1 := by simp [PMF.tsum_coe]
            _ ≤ 2 := by norm_num
        · simp only [fpakeOnBackdoor, pakeSingleState_getRecord, hps, ↓reduceIte,
            ProbComp.eval_pure, PMF.pure_bind]
          exact ih _
      | testPwd sid p g =>
        by_cases hps : p = 0 ∧ sid = leakSid
        · rcases hps with ⟨rfl, rfl⟩
          let μMiss : PMF α :=
            (ProbOracleComp.runWith (fpakeNetStep sampleKey κ) (cont (.inr (.testResult false)))
              (pakeSingleState κ (pwOfFin4 0) .interrupted none)).map Prod.fst
          have hmiss : ∀ i : Fin 4, pwOfFin4 i ≠ g →
              ((fpakeOnBackdoor sampleKey (.testPwd leakSid 0 g)
                (pakeSingleState κ (pwOfFin4 i) .fresh none)).eval.bind fun x =>
                (ProbOracleComp.runWith (fpakeNetStep sampleKey κ) (cont (.inr x.1)) x.2).map
                  fun p => f p.1 i) true = (μMiss.map fun a => f a i) true := by
            intro i hne
            have hbeq : (g == pwOfFin4 i) = false := beq_eq_false_iff_ne.mpr hne.symm
            simp only [fpakeOnBackdoor, pakeSingleState_getRecord, and_self, ↓reduceIte,
              beq_self_eq_true, Option.isNone_none, Bool.and_self, hbeq, Bool.false_eq_true,
              pakeSingleState_setRecord_self, ProbComp.eval_pure, PMF.pure_bind]
            have hind := fpake_closed_output_indep sampleKey κ (cont (.inr (.testResult false)))
              (pwOfFin4 i) (pwOfFin4 0) .interrupted none (Or.inl (by decide))
            have hcomp : (ProbOracleComp.runWith (fpakeNetStep sampleKey κ)
                (cont (.inr (.testResult false)))
                (pakeSingleState κ (pwOfFin4 i) .interrupted none)).map (fun p => f p.1 i) =
                ((ProbOracleComp.runWith (fpakeNetStep sampleKey κ)
                  (cont (.inr (.testResult false)))
                  (pakeSingleState κ (pwOfFin4 i) .interrupted none)).map Prod.fst).map
                  fun a => f a i := by
              rw [PMF.map_comp]; rfl
            rw [hcomp, hind]
          calc
            ∑ i : Fin 4, ((fpakeOnBackdoor sampleKey (.testPwd leakSid 0 g)
                (pakeSingleState κ (pwOfFin4 i) .fresh none)).eval.bind fun x =>
                (ProbOracleComp.runWith (fpakeNetStep sampleKey κ) (cont (.inr x.1)) x.2).map
                  fun p => f p.1 i) true
                ≤ ∑ i : Fin 4,
                    ((if pwOfFin4 i = g then (1 : ℝ≥0∞) else 0) +
                      (μMiss.map fun a => f a i) true) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  by_cases heq : pwOfFin4 i = g
                  · simp only [heq, ↓reduceIte]
                    exact (PMF.coe_le_one _ true).trans le_self_add
                  · simp only [heq, ↓reduceIte, zero_add, hmiss i heq, le_rfl]
            _ = (∑ i : Fin 4, if pwOfFin4 i = g then (1 : ℝ≥0∞) else 0) +
                  ∑ i : Fin 4, (μMiss.map fun a => f a i) true := Finset.sum_add_distrib
            _ ≤ 1 + 1 := by
              refine add_le_add ?_ (sum_map_eq_true_le_one μMiss f hf)
              by_cases h : ∃ j : Fin 4, pwOfFin4 j = g
              · rcases h with ⟨j, hj⟩
                rw [Finset.sum_eq_single j]
                · simp [hj]
                · intro i _ hij
                  have hne : pwOfFin4 i ≠ g := fun hi => hij (pwOfFin4_injective (hi.trans hj.symm))
                  simp [hne]
                · intro hj'; exact absurd (Finset.mem_univ j) hj'
              · push Not at h
                simp [h]
            _ = 2 := by norm_num
        · simp only [fpakeOnBackdoor, pakeSingleState_getRecord, hps, ↓reduceIte,
            ProbComp.eval_pure, PMF.pure_bind]
          exact ih _

/-- For **every** simulator `S` and every security parameter `κ`, `pakeLeakEnv` succeeds in
`(fpake sampleKey, S)` with probability at most `1 / 2`. -/
private theorem succProbability_exec_fpake_pakeLeakEnv_le {Key : Type}
    (sampleKey : ℕ → ProbComp Key)
    (S : ExecAdversary 2 PAKEInput (PAKEOutput Key) (PAKEBackQ Key) PAKEBackR
      (RoutedNetQ 2 PAKEInput Unit) (RoutedNetR (PAKEOutput Key) (Option (List Bool))))
    (κ : ℕ) :
    Game.succProbability
      (exec (fpake sampleKey).toProtocol S ∅ (pakeLeakEnv Key) κ []).eval ≤ 1 / 2 := by
  have heval : (exec (fpake sampleKey).toProtocol S ∅ (pakeLeakEnv Key) κ []).eval =
      (S κ ∅).init.eval.bind fun sS =>
        (ProbComp.unifFin 3).eval.bind fun idx =>
          (ProbOracleComp.runWith (fpakeNetStep sampleKey κ)
            (((S κ ∅).handle (.inr ())).run sS)
            (pakeSingleState κ (pwOfFin4 idx) .fresh none)).map fun p =>
              isLeakedPw (pwOfFin4 idx) p.1.1 := by
    simp only [exec, Machine.run, Machine.link, pakeLeakEnv]
    uc_norm
    have hinit_bind : ∀ (f : (execMachine (fpake sampleKey).toProtocol S κ ∅).State → PMF Bool),
        (execMachine (fpake sampleKey).toProtocol S κ ∅).init.eval.bind f =
          (S κ ∅).init.eval.bind fun sS =>
            f (sS, { secParam := κ, corrupt0 := false, corrupt1 := false }) := by
      intro f
      dsimp only [execMachine, liftAdversary, Machine.comp, Machine.liftRight, corruptRouter,
        IdealFunctionality.toProtocol, fpake]
      uc_norm [↓reduceIte]
    rw [hinit_bind]
    refine PMF.bind_congr_on_support _ _ _ fun sS _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun idx _ => ?_
    have hstep1 : (Machine.closeProgram
        (((execMachine (fpake sampleKey).toProtocol S κ ∅).handle
          (.inl (0, .newSession leakSid (pwOfFin4 idx)))).run
          (sS, { secParam := κ, corrupt0 := false, corrupt1 := false }))).eval =
        PMF.pure (none, ((sS, pakeSingleState κ (pwOfFin4 idx) .fresh none) :
          (execMachine (fpake sampleKey).toProtocol S κ ∅).State)) := by
      rw [execMachine_handle_inl_of_notMem (fpake sampleKey).toProtocol S κ ∅
        (Finset.notMem_empty 0) (.newSession leakSid (pwOfFin4 idx))
        (sS, { secParam := κ, corrupt0 := false, corrupt1 := false })]
      simp only [IdealFunctionality.toProtocol, fpake, fpakeOnInput, PAKEState.isCorrupt,
        PAKEState.getRecord, List.lookup_nil, pakeSingleState, StateT.run,
        ProbOracleComp.sample_pure, map_pure, Machine.closeProgram_pure, ProbComp.eval_pure,
        ↓reduceIte, Bool.false_eq_true]
      rfl
    have hstep2 : (Machine.closeProgram
        (((execMachine (fpake sampleKey).toProtocol S κ ∅).handle (.inr (.inr ()))).run
          ((sS, pakeSingleState κ (pwOfFin4 idx) .fresh none) :
            (execMachine (fpake sampleKey).toProtocol S κ ∅).State))).eval =
        (ProbOracleComp.runWith (fpakeNetStep sampleKey κ)
          (((S κ ∅).handle (.inr ())).run sS)
          (pakeSingleState κ (pwOfFin4 idx) .fresh none)).map
          fun p => (p.1.1, ((p.1.2, p.2) :
            (execMachine (fpake sampleKey).toProtocol S κ ∅).State)) := by
      rw [execMachine_handle_inr (fpake sampleKey).toProtocol S κ ∅ (.inr ())
        (sS, pakeSingleState κ (pwOfFin4 idx) .fresh none), Machine.closeProgram_map,
        ProbComp.eval_map]
      exact congrArg (PMF.map _) (closeEval_runFrom_liftNet _ _ _)
    calc
      _ = (PMF.pure (none, ((sS, pakeSingleState κ (pwOfFin4 idx) .fresh none) :
            (execMachine (fpake sampleKey).toProtocol S κ ∅).State))).bind
            (fun a => (Machine.closeProgram
              (((execMachine (fpake sampleKey).toProtocol S κ ∅).handle
                (.inr (.inr ()))).run a.2)).eval.bind
              fun b => PMF.pure (isLeakedPw (pwOfFin4 idx) b.1)) :=
          congrArg (fun p => p.bind fun a => (Machine.closeProgram
              (((execMachine (fpake sampleKey).toProtocol S κ ∅).handle
                (.inr (.inr ()))).run a.2)).eval.bind
              fun b => PMF.pure (isLeakedPw (pwOfFin4 idx) b.1)) hstep1
      _ = (Machine.closeProgram
            (((execMachine (fpake sampleKey).toProtocol S κ ∅).handle (.inr (.inr ()))).run
              ((sS, pakeSingleState κ (pwOfFin4 idx) .fresh none) :
                (execMachine (fpake sampleKey).toProtocol S κ ∅).State))).eval.bind
            (fun b => PMF.pure (isLeakedPw (pwOfFin4 idx) b.1)) :=
          PMF.pure_bind _ _
      _ = ((ProbOracleComp.runWith (fpakeNetStep sampleKey κ)
            (((S κ ∅).handle (.inr ())).run sS)
            (pakeSingleState κ (pwOfFin4 idx) .fresh none)).map
            fun p => (p.1.1, ((p.1.2, p.2) :
              (execMachine (fpake sampleKey).toProtocol S κ ∅).State))).bind
            (fun b => PMF.pure (isLeakedPw (pwOfFin4 idx) b.1)) :=
          congrArg (fun p => p.bind fun b => PMF.pure (isLeakedPw (pwOfFin4 idx) b.1)) hstep2
      _ = _ := by rw [PMF.bind_map]; rfl
  have hbound : (exec (fpake sampleKey).toProtocol S ∅ (pakeLeakEnv Key) κ []).eval true ≤
      (1 / 2 : ℝ≥0∞) := by
    rw [heval, PMF.bind_apply]
    calc
      ∑' sS, (S κ ∅).init.eval sS *
          ((ProbComp.unifFin 3).eval.bind fun idx =>
            (ProbOracleComp.runWith (fpakeNetStep sampleKey κ)
              (((S κ ∅).handle (.inr ())).run sS)
              (pakeSingleState κ (pwOfFin4 idx) .fresh none)).map fun p =>
                isLeakedPw (pwOfFin4 idx) p.1.1) true
          ≤ ∑' sS, (S κ ∅).init.eval sS * (1 / 2 : ℝ≥0∞) := by
            refine tsum_le_tsum fun sS => ?_
            gcongr
            simp only [ProbComp.eval_unifFin, PMF.bind_apply, PMF.uniformOfFintype_apply,
              Fintype.card_fin, tsum_fintype, ← Finset.mul_sum]
            have hsum := fpake_fresh_sum_le_two sampleKey κ (((S κ ∅).handle (.inr ())).run sS)
              (fun a i => isLeakedPw (pwOfFin4 i) a.1)
              (fun a => sum_indicator_isLeakedPw_le_one a.1)
            calc
              (4 : ℝ≥0∞)⁻¹ * ∑ idx : Fin 4,
                  ((ProbOracleComp.runWith (fpakeNetStep sampleKey κ)
                    (((S κ ∅).handle (.inr ())).run sS)
                    (pakeSingleState κ (pwOfFin4 idx) .fresh none)).map fun p =>
                      isLeakedPw (pwOfFin4 idx) p.1.1) true
                  ≤ (4 : ℝ≥0∞)⁻¹ * 2 := by gcongr
              _ = (1 / 2 : ℝ≥0∞) := by
                rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
                  ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                  mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
                  mul_one, one_div]
      _ = (1 / 2 : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.succProbability]
  exact (ENNReal.toNNReal_mono (by finiteness) hbound).trans_eq (by
    rw [one_div, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div])

/-- For **every** simulator `S` and every `κ`, `pakeLeakEnv` distinguishes `pakeLeakProto` from
`fpake sampleKey` with advantage at least `1 / 2`. -/
theorem advantage_pakeLeakProto_fpake_ge {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (S : ExecAdversary 2 PAKEInput (PAKEOutput Key) (PAKEBackQ Key) PAKEBackR
      (RoutedNetQ 2 PAKEInput Unit) (RoutedNetR (PAKEOutput Key) (Option (List Bool))))
    (κ : ℕ) :
    (1 / 2 : ℝ≥0) ≤ Cslib.Crypto.Protocols.UC.advantage
      (pakeLeakProto Key) (fpake sampleKey).toProtocol
      (dummyAdversary 2 _ _) S ∅ (pakeLeakEnv Key) κ [] := by
  have hreal := eval_exec_pakeLeakProto Key κ
  have hideal := succProbability_exec_fpake_pakeLeakEnv_le sampleKey S κ
  rw [Cslib.Crypto.Protocols.UC.advantage, ← NNReal.coe_le_coe, Game.coe_advantage, hreal]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one,
    NNReal.coe_div, NNReal.coe_ofNat]
  have hle : (Game.succProbability
      (exec (fpake sampleKey).toProtocol S ∅ (pakeLeakEnv Key) κ []).eval : ℝ) ≤ 1 / 2 := by
    exact_mod_cast hideal
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Witness 7a: `pakeLeakProto` does not UC-realize `fpake sampleKey` (distinguishing advantage
`≥ 1 / 2` against every simulator). -/
theorem not_realizes_fpake_pakeLeakProto {Key : Type} (sampleKey : ℕ → ProbComp Key) :
    ¬ Cslib.Crypto.Protocols.UC.Realizes (pakeLeakProto Key) (fpake sampleKey) := by
  intro hreal
  obtain ⟨S, _, _, hbound⟩ := hreal _ _ (dummyAdversary 2 _ _) 1 (dummyAdversary_polyBounded 2 _ _)
  obtain ⟨ν, hneg, hle⟩ := hbound (Polynomial.C 3)
  have hge : ∀ κ, (1 / 2 : ℝ≥0) ≤ ν κ := fun κ =>
    (advantage_pakeLeakProto_fpake_ge sampleKey S κ).trans
      (hle ∅ (pakeLeakEnv Key) (pakeLeakEnv_polyBounded Key) κ [])
  exact not_negligible_of_eventually_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (Filter.Eventually.of_forall hge) hneg

/-! ### 7b. `fapake` raw-verifier-leaking protocol (`¬ UC.Realizes`) -/

/-- Insecure aPAKE protocol that leaks the raw password directly on the network port upon
`storePwdFile` (raw unmasked verifier) or `clientSession`. -/
def apakeLeakProto (Key : Type) :
    Protocol 2 APAKEInput (APAKEOutput Key) Unit (Option (List Bool)) := fun _ _ =>
  { State := Option (List Bool)
    init := pure none
    handle
      | .inl (_, .storePwdFile _ pw), _ => pure (none, some pw)
      | .inl (_, .clientSession _ _ pw), _ => pure (none, some pw)
      | .inl _, s => pure (none, s)
      | .inr (), s => pure (s, s) }

/-- Call-bounded environment distinguishing `apakeLeakProto` from `fapake` under `C = ∅`: draws a
uniform password from `pwOfFin4`, registers `leakUid` via `storePwdFile`, reads the adversary port
once, and checks whether the adversary recovered the password. -/
def apakeLeakEnv (Key : Type) :
    Environment 2 APAKEInput (APAKEOutput Key)
      (RoutedNetQ 2 APAKEInput Unit) (RoutedNetR (APAKEOutput Key) (Option (List Bool))) :=
  fun _ _ => do
    let idx ← ProbOracleComp.sample (ProbComp.unifFin 3)
    let _ ← queryParty (0 : Fin 2) (.storePwdFile leakUid (pwOfFin4 idx))
    let rep ← queryAdv (.inr ())
    return isLeakedPw (pwOfFin4 idx) rep

/-- `apakeLeakEnv` uses at most 3 calls in total. -/
theorem apakeLeakEnv_polyBounded (Key : Type) :
    (apakeLeakEnv Key).PolyBounded (Polynomial.C 3) := by
  intro κ z
  rw [Polynomial.eval_C, show (3 : ℕ) = 1 + (1 + (1 + 0)) by norm_num]
  refine (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query 3)).bind fun idx => ?_
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1)
    (Sum.inr (Sum.inl (0, APAKEInput.storePwdFile leakUid (pwOfFin4 idx))))).bind fun _ => ?_
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1)
    (Sum.inr (Sum.inr (Sum.inr ())))).bind fun rep => ?_
  exact OracleComp.IsCostBounded.pure _ 0

/-- In the real execution `(apakeLeakProto, dummyAdversary)`, `apakeLeakEnv` outputs `true` with
probability `1`. -/
private theorem eval_exec_apakeLeakProto (Key : Type) (κ : ℕ) :
    (exec (apakeLeakProto Key)
      (dummyAdversary 2 (RoutedNetQ 2 APAKEInput Unit)
        (RoutedNetR (APAKEOutput Key) (Option (List Bool))))
      ∅ (apakeLeakEnv Key) κ []).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, apakeLeakEnv]
  uc_norm
  simp only [corruptRouter, apakeLeakProto, routeNet, Finset.notMem_empty, ↓reduceIte,
    StateT.run, Functor.map, StateT.map, pure_bind, Machine.closeProgram_pure, ProbComp.eval_pure,
    PMF.pure_bind, isLeakedPw, beq_self_eq_true, PMF.bind_const]

/-- Uncompromised single-file `fapake` state under `C = ∅` with no active sessions. -/
private def apakeFileState {Key : Type} (κ : ℕ) (pw : List Bool) : APAKEState Key :=
  ({ secParam := κ, serverCorrupt := false, clientCorrupt := false } : APAKEState Key).setFile
    leakUid { password := pw, compromised := false }

private noncomputable def fapakeNetStep {Key : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ Key)) (s : APAKEState Key) :
    PMF (RoutedNetR (APAKEOutput Key) APAKEBackR × APAKEState Key) :=
  Machine.closeEval (((corruptRouter ∅ ((fapake sampleKey).toProtocol κ ∅)).handle (.inr q)).run s)

private theorem fapakeNetStep_inl {Key : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (i : Fin 2) (x : APAKEInput) (s : APAKEState Key) :
    fapakeNetStep sampleKey κ (.inl (i, x)) s = PMF.pure (.inl none, s) :=
  closeEval_corruptRouter_inr_inl_notMem ∅
    ((fapake sampleKey).toProtocol κ ∅) (Finset.notMem_empty i) x s

private theorem fapakeNetStep_inr {Key : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (bq : APAKEBackQ Key) (s : APAKEState Key) :
    fapakeNetStep sampleKey κ (.inr bq) s =
      (fapakeOnBackdoor sampleKey bq s).eval.map fun (r, s') => (.inr r, s') := by
  have h := closeEval_corruptRouter_inr_inr ∅ ((fapake sampleKey).toProtocol κ ∅) bq s
  exact h.trans (congrArg (PMF.map _) (Machine.closeEval_sample _))

private theorem fapakeOnBackdoor_apakeFileState {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (κ : ℕ) (pw₁ pw₂ : List Bool) (bq : APAKEBackQ Key) :
    ∃ r : APAKEBackR,
      fapakeOnBackdoor sampleKey bq (apakeFileState κ pw₁) = pure (r, apakeFileState κ pw₁) ∧
      fapakeOnBackdoor sampleKey bq (apakeFileState κ pw₂) = pure (r, apakeFileState κ pw₂) := by
  have hgetFile (pw : List Bool) (uid : APAKEUserId) :
      (apakeFileState (Key := Key) κ pw).getFile uid =
        if uid = leakUid then some { password := pw, compromised := false } else none := by
    simp [apakeFileState, APAKEState.getFile, APAKEState.setFile,
      Cslib.ForMathlib.List.lookup_upsertAssoc]
  have hgetRec (pw : List Bool) (p : Fin 2) (sid : PAKESessionId) :
      (apakeFileState (Key := Key) κ pw).getRecord p sid = none := by
    simp [apakeFileState, APAKEState.getRecord, APAKEState.setFile]
  cases bq with
  | listFiles =>
    refine ⟨.fileList [(leakUid, false)], ?_, ?_⟩ <;>
      simp [fapakeOnBackdoor, apakeFileState, APAKEState.fileViews, APAKEState.setFile,
        Cslib.ForMathlib.List.upsertAssoc]
  | listSessions =>
    refine ⟨.sessionList [], ?_, ?_⟩ <;>
      simp [fapakeOnBackdoor, apakeFileState, APAKEState.sessionViews, APAKEState.setFile]
  | readFile uid =>
    by_cases huid : uid = leakUid
    · refine ⟨.fileStatus (some false), ?_, ?_⟩ <;>
        simp [fapakeOnBackdoor, hgetFile, huid]
    · refine ⟨.fileStatus none, ?_, ?_⟩ <;>
        simp [fapakeOnBackdoor, hgetFile, huid]
  | readSession sid p =>
    refine ⟨.sessionView none, ?_, ?_⟩ <;>
      simp [fapakeOnBackdoor, APAKEState.getView, hgetRec]
  | stealPwdFile uid =>
    refine ⟨.fileStatus none, ?_, ?_⟩ <;>
      simp [fapakeOnBackdoor, apakeFileState, APAKEState.setFile]
  | offlineTestPwd uid g =>
    by_cases huid : uid = leakUid
    · refine ⟨.testResult false, ?_, ?_⟩ <;>
        simp [fapakeOnBackdoor, hgetFile, huid]
    · refine ⟨.testResult false, ?_, ?_⟩ <;>
        simp [fapakeOnBackdoor, hgetFile, huid]
  | testPwd sid p g =>
    refine ⟨.testResult false, ?_, ?_⟩ <;>
      simp [fapakeOnBackdoor, hgetRec]
  | impersonate sid uid =>
    by_cases huid : uid = leakUid
    · refine ⟨.testResult false, ?_, ?_⟩ <;>
        simp [fapakeOnBackdoor, hgetFile, hgetRec, huid]
    · refine ⟨.testResult false, ?_, ?_⟩ <;>
        simp [fapakeOnBackdoor, hgetFile, hgetRec, huid]
  | abort sid p =>
    refine ⟨.keyDelivered none, ?_, ?_⟩ <;>
      simp [fapakeOnBackdoor, hgetRec]
  | newKey sid p chosen? =>
    refine ⟨.keyDelivered none, ?_, ?_⟩ <;>
      simp [fapakeOnBackdoor, hgetRec]

/-- On an uncompromised single-file `fapake` state under `C = ∅` with no sessions, every backdoor
query leaves the state unchanged and returns a reply completely independent of `pw`. -/
private theorem fapake_uncompromised_output_indep {Key α : Type} (sampleKey : ℕ → ProbComp Key)
    (κ : ℕ)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
        (RoutedNetR (APAKEOutput Key) APAKEBackR)) α)
    (pw₁ pw₂ : List Bool) :
    (ProbOracleComp.runWith (fapakeNetStep sampleKey κ) prog
      (apakeFileState κ pw₁)).map Prod.fst =
    (ProbOracleComp.runWith (fapakeNetStep sampleKey κ) prog
      (apakeFileState κ pw₂)).map Prod.fst := by
  have hsim := ProbOracleComp.runWith_map_fst_simulation_of_invariant
    (fapakeNetStep sampleKey κ) (fapakeNetStep sampleKey κ)
    (fun _ => PMF.pure (apakeFileState κ pw₂)) (fun s => s = apakeFileState κ pw₁)
    (fun q s hs a s' hmem => by
      subst hs
      rcases q with ⟨i, x⟩ | bq
      · rw [fapakeNetStep_inl, PMF.mem_support_pure_iff] at hmem
        exact (Prod.mk.inj hmem).2
      · obtain ⟨r, hr₁, _⟩ := fapakeOnBackdoor_apakeFileState sampleKey κ pw₁ pw₂ bq
        rw [fapakeNetStep_inr, hr₁, ProbComp.eval_pure, PMF.pure_map,
          PMF.mem_support_pure_iff] at hmem
        exact (Prod.mk.inj hmem).2)
    (fun q s hs => by
      subst hs
      rw [PMF.pure_bind]
      rcases q with ⟨i, x⟩ | bq
      · rw [fapakeNetStep_inl, fapakeNetStep_inl, PMF.pure_bind]
        simp only [PMF.pure_map]
      · obtain ⟨r, hr₁, hr₂⟩ := fapakeOnBackdoor_apakeFileState sampleKey κ pw₁ pw₂ bq
        rw [fapakeNetStep_inr, fapakeNetStep_inr, hr₁, hr₂]
        simp only [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind])
    prog (apakeFileState κ pw₁) rfl
  simpa using hsim

/-- For **every** simulator `S` and every `κ`, `apakeLeakEnv` succeeds in `(fapake sampleKey, S)`
with probability at most `1 / 4`. -/
private theorem succProbability_exec_fapake_apakeLeakEnv_le {Key : Type}
    (sampleKey : ℕ → ProbComp Key)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput Key) (APAKEBackQ Key) APAKEBackR
      (RoutedNetQ 2 APAKEInput Unit) (RoutedNetR (APAKEOutput Key) (Option (List Bool))))
    (κ : ℕ) :
    Game.succProbability
      (exec (fapake sampleKey).toProtocol S ∅ (apakeLeakEnv Key) κ []).eval ≤ 1 / 4 := by
  have heval : (exec (fapake sampleKey).toProtocol S ∅ (apakeLeakEnv Key) κ []).eval =
      (S κ ∅).init.eval.bind fun sS =>
        (ProbComp.unifFin 3).eval.bind fun idx =>
          (ProbOracleComp.runWith (fapakeNetStep sampleKey κ)
            (((S κ ∅).handle (.inr ())).run sS)
            (apakeFileState κ (pwOfFin4 idx))).map fun p =>
              isLeakedPw (pwOfFin4 idx) p.1.1 := by
    simp only [exec, Machine.run, Machine.link, apakeLeakEnv]
    uc_norm
    have hinit_bind : ∀ (f : (execMachine (fapake sampleKey).toProtocol S κ ∅).State → PMF Bool),
        (execMachine (fapake sampleKey).toProtocol S κ ∅).init.eval.bind f =
          (S κ ∅).init.eval.bind fun sS =>
            f (sS, { secParam := κ, serverCorrupt := false, clientCorrupt := false }) := by
      intro f
      dsimp only [execMachine, liftAdversary, Machine.comp, Machine.liftRight, corruptRouter,
        IdealFunctionality.toProtocol, fapake]
      uc_norm [↓reduceIte]
    rw [hinit_bind]
    refine PMF.bind_congr_on_support _ _ _ fun sS _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun idx _ => ?_
    have hstep1 : (Machine.closeProgram
        (((execMachine (fapake sampleKey).toProtocol S κ ∅).handle
          (.inl (0, .storePwdFile leakUid (pwOfFin4 idx)))).run
          (sS, { secParam := κ, serverCorrupt := false, clientCorrupt := false }))).eval =
        PMF.pure (none, ((sS, apakeFileState κ (pwOfFin4 idx)) :
          (execMachine (fapake sampleKey).toProtocol S κ ∅).State)) := by
      rw [execMachine_handle_inl_of_notMem (fapake sampleKey).toProtocol S κ ∅
        (Finset.notMem_empty 0) (.storePwdFile leakUid (pwOfFin4 idx))
        (sS, { secParam := κ, serverCorrupt := false, clientCorrupt := false })]
      simp only [IdealFunctionality.toProtocol, fapake, fapakeOnInput, APAKEState.isCorrupt,
        APAKEState.getFile, List.lookup_nil, apakeFileState, StateT.run,
        ProbOracleComp.sample_pure, map_pure, Machine.closeProgram_pure, ProbComp.eval_pure,
        ↓reduceIte, Bool.false_eq_true]
      rfl
    have hstep2 : (Machine.closeProgram
        (((execMachine (fapake sampleKey).toProtocol S κ ∅).handle (.inr (.inr ()))).run
          ((sS, apakeFileState κ (pwOfFin4 idx)) :
            (execMachine (fapake sampleKey).toProtocol S κ ∅).State))).eval =
        (ProbOracleComp.runWith (fapakeNetStep sampleKey κ)
          (((S κ ∅).handle (.inr ())).run sS)
          (apakeFileState κ (pwOfFin4 idx))).map
          fun p => (p.1.1, ((p.1.2, p.2) :
            (execMachine (fapake sampleKey).toProtocol S κ ∅).State)) := by
      rw [execMachine_handle_inr (fapake sampleKey).toProtocol S κ ∅ (.inr ())
        (sS, apakeFileState κ (pwOfFin4 idx)), Machine.closeProgram_map,
        ProbComp.eval_map]
      exact congrArg (PMF.map _) (closeEval_runFrom_liftNet _ _ _)
    calc
      _ = (PMF.pure (none, ((sS, apakeFileState κ (pwOfFin4 idx)) :
            (execMachine (fapake sampleKey).toProtocol S κ ∅).State))).bind
            (fun a => (Machine.closeProgram
              (((execMachine (fapake sampleKey).toProtocol S κ ∅).handle
                (.inr (.inr ()))).run a.2)).eval.bind
              fun b => PMF.pure (isLeakedPw (pwOfFin4 idx) b.1)) :=
          congrArg (fun p => p.bind fun a => (Machine.closeProgram
              (((execMachine (fapake sampleKey).toProtocol S κ ∅).handle
                (.inr (.inr ()))).run a.2)).eval.bind
              fun b => PMF.pure (isLeakedPw (pwOfFin4 idx) b.1)) hstep1
      _ = (Machine.closeProgram
            (((execMachine (fapake sampleKey).toProtocol S κ ∅).handle (.inr (.inr ()))).run
              ((sS, apakeFileState κ (pwOfFin4 idx)) :
                (execMachine (fapake sampleKey).toProtocol S κ ∅).State))).eval.bind
            (fun b => PMF.pure (isLeakedPw (pwOfFin4 idx) b.1)) :=
          PMF.pure_bind _ _
      _ = ((ProbOracleComp.runWith (fapakeNetStep sampleKey κ)
            (((S κ ∅).handle (.inr ())).run sS)
            (apakeFileState κ (pwOfFin4 idx))).map
            fun p => (p.1.1, ((p.1.2, p.2) :
              (execMachine (fapake sampleKey).toProtocol S κ ∅).State))).bind
            (fun b => PMF.pure (isLeakedPw (pwOfFin4 idx) b.1)) :=
          congrArg (fun p => p.bind fun b => PMF.pure (isLeakedPw (pwOfFin4 idx) b.1)) hstep2
      _ = _ := by rw [PMF.bind_map]; rfl
  have hbound : (exec (fapake sampleKey).toProtocol S ∅ (apakeLeakEnv Key) κ []).eval true ≤
      (1 / 4 : ℝ≥0∞) := by
    rw [heval, PMF.bind_apply]
    calc
      ∑' sS, (S κ ∅).init.eval sS *
          ((ProbComp.unifFin 3).eval.bind fun idx =>
            (ProbOracleComp.runWith (fapakeNetStep sampleKey κ)
              (((S κ ∅).handle (.inr ())).run sS)
              (apakeFileState κ (pwOfFin4 idx))).map fun p =>
                isLeakedPw (pwOfFin4 idx) p.1.1) true
          ≤ ∑' sS, (S κ ∅).init.eval sS * (1 / 4 : ℝ≥0∞) := by
            refine tsum_le_tsum fun sS => ?_
            gcongr
            simp only [ProbComp.eval_unifFin, PMF.bind_apply, PMF.uniformOfFintype_apply,
              Fintype.card_fin, tsum_fintype, ← Finset.mul_sum]
            let μ := (ProbOracleComp.runWith (fapakeNetStep sampleKey κ)
              (((S κ ∅).handle (.inr ())).run sS) (apakeFileState κ (pwOfFin4 0))).map Prod.fst
            have hterm : ∀ idx : Fin 4,
                ((ProbOracleComp.runWith (fapakeNetStep sampleKey κ)
                  (((S κ ∅).handle (.inr ())).run sS)
                  (apakeFileState κ (pwOfFin4 idx))).map fun p =>
                    isLeakedPw (pwOfFin4 idx) p.1.1) true =
                (μ.map fun a => isLeakedPw (pwOfFin4 idx) a.1) true := by
              intro idx
              have hind := fapake_uncompromised_output_indep sampleKey κ
                (((S κ ∅).handle (.inr ())).run sS) (pwOfFin4 idx) (pwOfFin4 0)
              have hcomp : (ProbOracleComp.runWith (fapakeNetStep sampleKey κ)
                  (((S κ ∅).handle (.inr ())).run sS)
                  (apakeFileState κ (pwOfFin4 idx))).map
                    (fun p => isLeakedPw (pwOfFin4 idx) p.1.1) =
                  ((ProbOracleComp.runWith (fapakeNetStep sampleKey κ)
                    (((S κ ∅).handle (.inr ())).run sS)
                    (apakeFileState κ (pwOfFin4 idx))).map Prod.fst).map
                    fun a => isLeakedPw (pwOfFin4 idx) a.1 := by
                rw [PMF.map_comp]; rfl
              rw [hcomp, hind]
            simp_rw [hterm]
            calc
              (4 : ℝ≥0∞)⁻¹ * ∑ idx : Fin 4,
                  (μ.map fun a => isLeakedPw (pwOfFin4 idx) a.1) true
                  ≤ (4 : ℝ≥0∞)⁻¹ * 1 := by
                    gcongr
                    exact sum_map_eq_true_le_one μ
                      (fun a i => isLeakedPw (pwOfFin4 i) a.1)
                      (fun a => sum_indicator_isLeakedPw_le_one a.1)
              _ = (1 / 4 : ℝ≥0∞) := by rw [mul_one, one_div]
      _ = (1 / 4 : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.succProbability]
  exact (ENNReal.toNNReal_mono (by finiteness) hbound).trans_eq (by
    rw [one_div, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div])

/-- For **every** simulator `S` and every `κ`, `apakeLeakEnv` distinguishes `apakeLeakProto` from
`fapake sampleKey` with advantage at least `3 / 4` (in particular `≥ 1 / 2`). -/
theorem advantage_apakeLeakProto_fapake_ge {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput Key) (APAKEBackQ Key) APAKEBackR
      (RoutedNetQ 2 APAKEInput Unit) (RoutedNetR (APAKEOutput Key) (Option (List Bool))))
    (κ : ℕ) :
    (3 / 4 : ℝ≥0) ≤ Cslib.Crypto.Protocols.UC.advantage
      (apakeLeakProto Key) (fapake sampleKey).toProtocol
      (dummyAdversary 2 _ _) S ∅ (apakeLeakEnv Key) κ [] := by
  have hreal := eval_exec_apakeLeakProto Key κ
  have hideal := succProbability_exec_fapake_apakeLeakEnv_le sampleKey S κ
  rw [Cslib.Crypto.Protocols.UC.advantage, ← NNReal.coe_le_coe, Game.coe_advantage, hreal]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one,
    NNReal.coe_div, NNReal.coe_ofNat]
  have hle : (Game.succProbability
      (exec (fapake sampleKey).toProtocol S ∅ (apakeLeakEnv Key) κ []).eval : ℝ) ≤ 1 / 4 := by
    exact_mod_cast hideal
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Witness 7b: `apakeLeakProto` does not UC-realize `fapake sampleKey` (distinguishing advantage
`≥ 3 / 4` against every simulator). -/
theorem not_realizes_fapake_apakeLeakProto {Key : Type} (sampleKey : ℕ → ProbComp Key) :
    ¬ Cslib.Crypto.Protocols.UC.Realizes (apakeLeakProto Key) (fapake sampleKey) := by
  intro hreal
  obtain ⟨S, _, _, hbound⟩ := hreal _ _ (dummyAdversary 2 _ _) 1 (dummyAdversary_polyBounded 2 _ _)
  obtain ⟨ν, hneg, hle⟩ := hbound (Polynomial.C 3)
  have hge : ∀ κ, (3 / 4 : ℝ≥0) ≤ ν κ := fun κ =>
    (advantage_apakeLeakProto_fapake_ge sampleKey S κ).trans
      (hle ∅ (apakeLeakEnv Key) (apakeLeakEnv_polyBounded Key) κ [])
  exact not_negligible_of_eventually_ge (by norm_num : (3 / 4 : ℝ≥0) ≠ 0)
    (Filter.Eventually.of_forall hge) hneg

/-! ### 8. UC Computational Non-Realization (`UC.Computational.EmulatesOn`) -/

/-- Word port carrying a secret `Bool` input and `Unit` output. -/
private def boolUnitPort : WordPort Bool Unit :=
  ⟨encBool, Decoder.bool, encUnit, Decoder.unit⟩

/-- Word port carrying a `Unit` query and leaked `Bool` reply on the real network port. -/
private def unitBoolPort : WordPort Unit Bool :=
  ⟨encUnit, Decoder.unit, encBool, Decoder.bool⟩

/-- Word port carrying a `Unit` query and `Unit` reply on the ideal network port. -/
private def unitUnitPort : WordPort Unit Unit :=
  ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩

/-- Party word port for the 2-party secret-bit-leaking protocol. -/
def leakPartyPort : WordPort (Fin 2 × Bool) (Option Unit) :=
  WordPort.party boolUnitPort

/-- Routed real network word port (party channel + leaked `Bool` network channel). -/
def realBitLeakNetPort : WordPort (RoutedNetQ 2 Bool Unit) (RoutedNetR Unit Bool) :=
  WordPort.sum leakPartyPort unitBoolPort

/-- Routed ideal network word port (party channel + silent `Unit` network channel). -/
def idealBitSilentNetPort : WordPort (RoutedNetQ 2 Bool Unit) (RoutedNetR Unit Unit) :=
  WordPort.sum leakPartyPort unitUnitPort

/-- Insecure word-interface protocol where honest party `0` stores its secret input bit `b : Bool`
and leaks it directly on the network port. -/
def bitLeakProto : Protocol 2 Bool Unit Unit Bool := fun _ _ =>
  { State := Bool
    init := pure false
    handle
      | .inl (i, b), s => if i = 0 then pure (none, b) else pure (none, s)
      | .inr (), s => pure (s, s) }

/-- Silent ideal protocol ignoring party `0`'s secret input bit and answering network queries with
`()`. -/
def bitIdealProto : Protocol 2 Bool Unit Unit Unit := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle
      | .inl _, _ => pure (none, PUnit.unit)
      | .inr (), _ => pure ((), PUnit.unit) }

/-- Strict-PPT distinguishing environment for `bitLeakProto` vs `bitIdealProto`: feeds secret bit
`b := z.headD false` to honest party `0`, queries the adversary on `.inr ()`, and outputs `true`
iff the reply is `.inr b`. -/
def bitLeakEnv :
    Environment 2 Bool Unit (RoutedNetQ 2 Bool Unit) (RoutedNetR Unit Bool) :=
  fun _ z => do
    let b := z.headD false
    let _ ← queryParty (0 : Fin 2) b
    let rep ← queryAdv (.inr ())
    return decide (rep = .inr b)

private theorem decide_decode_realBitLeakNetPort (u : List Bool) (b : Bool) :
    decide (realBitLeakNetPort.replyDecoder.decode u = .inr b) =
      (u.headD false && (u.tail.headD false == b)) := by
  cases u with
  | nil => cases b <;> rfl
  | cons tag rest =>
    cases tag with
    | false => cases b <;> rfl
    | true =>
      cases rest with
      | nil => cases b <;> rfl
      | cons bit tail => cases bit <;> cases b <;> rfl

/-- `bitLeakEnv` is uniformly strict PPT over `(leakPartyPort, realBitLeakNetPort)`. -/
theorem bitLeakEnv_isPPT : bitLeakEnv.IsPPT leakPartyPort realBitLeakNetPort := by
  let iE := WordInterface.exec leakPartyPort realBitLeakNetPort
  have hqParty : ComputableInPolyTime
      (fun e : EnvParam => leakPartyPort.query (0, e.aux.headD false)) encEnvParam encBits := by
    have hbit : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
        encEnvParam encBool := by realize_ppt
    have hpair : ComputableInPolyTime (fun e : EnvParam => ((0 : Fin 2), e.aux.headD false))
        encEnvParam (encProd (encFinEnum (Fin 2)) encBool) :=
      (ComputableInPolyTime.const (0 : Fin 2)).prod hbit
    exact (ComputableInPolyTime.of_eq (encIn := encProd (encFinEnum (Fin 2)) encBool)
      (encOut := encBits) (f := leakPartyPort.query) (fun _ => rfl)).comp hpair
  have hstep1 : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBits
      (fun e => List.take e.replyBound <$>
        ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool => List Bool)
          (Sum.inl (), leakPartyPort.query (0, e.aux.headD false))) :=
    IsOraclePPTOn.query_take (op := (Sum.inl () : iE.Channel)) hqParty (by realize_ppt)
  have hstep2 : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p : EnvParam × List Bool => List.take p.1.replyBound <$>
        ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool => List Bool)
          (Sum.inr (), realBitLeakNetPort.query (.inr ()))) :=
    IsOraclePPTOn.query_take (op := (Sum.inr () : iE.Channel))
      (ComputableInPolyTime.const (realBitLeakNetPort.query (.inr ()))) (by realize_ppt)
  have hpost : ComputableInPolyTime
      (fun p : EnvParam × List Bool =>
        p.2.headD false && (p.2.tail.headD false == p.1.aux.headD false))
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  have hprog :=
    (hstep1.bind_with
      (second := fun (e : EnvParam) (_ : List Bool) => List.take e.replyBound <$>
        ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool => List Bool)
          (Sum.inr (), realBitLeakNetPort.query (.inr ())))
      hstep2).map_with
      (f := fun (e : EnvParam) (u : List Bool) =>
        u.headD false && (u.tail.headD false == e.aux.headD false))
      hpost
  refine hprog.congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      simp only [bitLeakEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.map_inl, Sum.map_inr,
        Sum.elim_inl, Sum.elim_inr, bind_assoc, map_eq_bind_pure_comp, Function.comp_apply,
        pure_bind, decide_decode_realBitLeakNetPort]
      rfl)

/-- Uniform 1-bit auxiliary-input sampler (`BitString.sampleList 1`) used to feed a secret random
bit to `bitLeakEnv`. -/
noncomputable def bitLeakSampler : Sampler :=
  fun _ => BitString.sampleList 1

/-- `bitLeakSampler` is uniformly strict PPT. -/
theorem bitLeakSampler_isPPTOn : IsPPTOn encUnary encBits bitLeakSampler := by
  realize_ppt [bitLeakSampler]

/-- In the real execution `(bitLeakProto, dummyAdversary)`, `bitLeakEnv` outputs `true` with
probability `1` for every auxiliary word `z`. -/
private theorem eval_exec_bitLeakProto (κ : ℕ) (z : List Bool) :
    (exec bitLeakProto
      (dummyAdversary 2 (RoutedNetQ 2 Bool Unit) (RoutedNetR Unit Bool))
      ∅ bitLeakEnv κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, bitLeakEnv]
  uc_norm
  simp only [corruptRouter, bitLeakProto, routeNet, Finset.notMem_empty, ↓reduceIte,
    StateT.run, Functor.map, StateT.map, pure_bind, Machine.closeProgram_pure, ProbComp.eval_pure,
    PMF.pure_bind, decide_true]

/-- For **every** simulator `S` and every `κ`, `bitLeakEnv` under `bitLeakSampler` achieves
distinguishing advantage at least `1 / 2` between `(bitLeakProto, dummyAdversary)` and
`(bitIdealProto, S)`. -/
theorem advantage_sampled_bitLeakProto_ge
    (S : ExecAdversary 2 Bool Unit Unit Unit (RoutedNetQ 2 Bool Unit) (RoutedNetR Unit Bool))
    (κ : ℕ) :
    (1 / 2 : ℝ≥0) ≤ Game.advantage
      (sampled (exec bitLeakProto (dummyAdversary 2 _ _) ∅ bitLeakEnv) bitLeakSampler κ)
      (sampled (exec bitIdealProto S ∅ bitLeakEnv) bitLeakSampler κ) := by
  have hreal : sampled (exec bitLeakProto (dummyAdversary 2 _ _) ∅ bitLeakEnv) bitLeakSampler κ =
      PMF.pure true := by
    simp only [sampled]
    refine (PMF.bind_congr_on_support _ _ _ fun z _ => ?_).trans (PMF.bind_const _ _)
    exact eval_exec_bitLeakProto κ z
  have hideal : Game.succProbability
      (sampled (exec bitIdealProto S ∅ bitLeakEnv) bitLeakSampler κ) ≤ 1 / 2 := by
    let μRep : PMF (RoutedNetR Unit Bool) :=
      ((S κ ∅).init.eval).bind fun sS =>
        (Machine.closeEval ((corruptRouter ∅ (bitIdealProto κ ∅)).runFrom
          (liftNet (((S κ ∅).handle (.inr ())).run sS)) PUnit.unit)).map fun p => p.1.1
    have hrep (z : List Bool) :
        (exec bitIdealProto S ∅ bitLeakEnv κ z).eval =
          μRep.map fun rep => decide (rep = .inr (z.headD false)) := by
      simp only [exec, Machine.run, Machine.link, bitLeakEnv, μRep]
      uc_norm
      have hinit_bind : ∀ (f : (execMachine bitIdealProto S κ ∅).State → PMF Bool),
          (execMachine bitIdealProto S κ ∅).init.eval.bind f =
            (S κ ∅).init.eval.bind fun sS => f (sS, PUnit.unit) := by
        intro f
        dsimp only [execMachine, liftAdversary, Machine.comp, Machine.liftRight, corruptRouter,
          bitIdealProto]
        uc_norm
      rw [hinit_bind]
      refine PMF.bind_congr_on_support _ _ _ fun sS _ => ?_
      have hstep1 : (Machine.closeProgram
          (((execMachine bitIdealProto S κ ∅).handle (.inl (0, z.headD false))).run
            (sS, PUnit.unit))).eval =
          PMF.pure (none, ((sS, PUnit.unit) : (execMachine bitIdealProto S κ ∅).State)) := by
        rw [execMachine_handle_inl_of_notMem bitIdealProto S κ ∅ (Finset.notMem_empty 0)
          (z.headD false) (sS, PUnit.unit)]
        simp only [bitIdealProto, StateT.run, map_pure, Machine.closeProgram_pure,
          ProbComp.eval_pure]
        rfl
      have hstep2 : (Machine.closeProgram
          (((execMachine bitIdealProto S κ ∅).handle (.inr (.inr ()))).run
            ((sS, PUnit.unit) : (execMachine bitIdealProto S κ ∅).State))).eval =
          (Machine.closeEval ((corruptRouter ∅ (bitIdealProto κ ∅)).runFrom
            (liftNet (((S κ ∅).handle (.inr ())).run sS)) PUnit.unit)).map
            fun p => (p.1.1, ((p.1.2, p.2) : (execMachine bitIdealProto S κ ∅).State)) := by
        rw [execMachine_handle_inr bitIdealProto S κ ∅ (.inr ()) (sS, PUnit.unit),
          Machine.closeProgram_map, ProbComp.eval_map]
        rfl
      calc
        _ = (PMF.pure (none, ((sS, PUnit.unit) :
              (execMachine bitIdealProto S κ ∅).State))).bind
              (fun a => (Machine.closeProgram
                (((execMachine bitIdealProto S κ ∅).handle (.inr (.inr ()))).run a.2)).eval.bind
                fun b => PMF.pure (decide (b.1 = .inr (z.headD false)))) :=
            congrArg (fun p => p.bind fun a => (Machine.closeProgram
                (((execMachine bitIdealProto S κ ∅).handle (.inr (.inr ()))).run a.2)).eval.bind
                fun b => PMF.pure (decide (b.1 = .inr (z.headD false)))) hstep1
        _ = (Machine.closeProgram
              (((execMachine bitIdealProto S κ ∅).handle (.inr (.inr ()))).run
                ((sS, PUnit.unit) : (execMachine bitIdealProto S κ ∅).State))).eval.bind
              (fun b => PMF.pure (decide (b.1 = .inr (z.headD false)))) :=
            PMF.pure_bind _ _
        _ = ((Machine.closeEval ((corruptRouter ∅ (bitIdealProto κ ∅)).runFrom
              (liftNet (((S κ ∅).handle (.inr ())).run sS)) PUnit.unit)).map
              fun p => (p.1.1, ((p.1.2, p.2) :
                (execMachine bitIdealProto S κ ∅).State))).bind
              (fun b => PMF.pure (decide (b.1 = .inr (z.headD false)))) :=
            congrArg (fun p => p.bind fun b => PMF.pure (decide (b.1 = .inr (z.headD false))))
              hstep2
        _ = _ := by rw [PMF.bind_map]; rfl
    have hprob : (sampled (exec bitIdealProto S ∅ bitLeakEnv) bitLeakSampler κ) true ≤
        (1 / 2 : ℝ≥0∞) := by
      simp only [sampled, bitLeakSampler, BitString.eval_sampleList,
        BitString.uniformList_succ 0, BitString.uniformList_zero, PMF.pure_map, PMF.bind_bind,
        PMF.pure_bind, hrep, List.headD_cons, PMF.bind_apply, PMF.uniformOfFintype_apply,
        Fintype.card_bool, Nat.cast_ofNat, tsum_fintype, Fintype.sum_bool, ← mul_add]
      have hsum : (μRep.map fun rep => decide (rep = .inr true)) true +
          (μRep.map fun rep => decide (rep = .inr false)) true ≤ 1 := by
        have hrew (b : Bool) : (μRep.map fun rep => decide (rep = .inr b)) true =
            ∑' rep, μRep rep * (if decide (rep = .inr b) = true then (1 : ℝ≥0∞) else 0) := by
          rw [PMF.map_apply]
          refine tsum_congr fun rep => ?_
          cases decide (rep = .inr b) <;> simp
        rw [hrew true, hrew false, ← tsum_add]
        calc
          ∑' rep, (μRep rep * (if decide (rep = .inr true) = true then 1 else 0) +
              μRep rep * (if decide (rep = .inr false) = true then 1 else 0))
              ≤ ∑' rep, μRep rep * 1 := by
                refine tsum_le_tsum fun rep => ?_
                rw [← mul_add]
                gcongr
                rcases rep with _ | b
                · simp
                · cases b <;> simp
          _ = 1 := by simpa only [mul_one] using PMF.tsum_coe μRep
      calc
        (2 : ℝ≥0∞)⁻¹ * ((μRep.map fun rep => decide (rep = .inr true)) true +
            (μRep.map fun rep => decide (rep = .inr false)) true)
            ≤ (2 : ℝ≥0∞)⁻¹ * 1 := by gcongr
        _ = (1 / 2 : ℝ≥0∞) := by rw [mul_one, one_div]
    rw [Game.succProbability]
    exact (ENNReal.toNNReal_mono (by finiteness) hprob).trans_eq (by
      rw [one_div, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div])
  rw [hreal, ← NNReal.coe_le_coe, Game.coe_advantage]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one,
    NNReal.coe_div, NNReal.coe_ofNat]
  have hle : (Game.succProbability
      (sampled (exec bitIdealProto S ∅ bitLeakEnv) bitLeakSampler κ) : ℝ) ≤ 1 / 2 := by
    exact_mod_cast hideal
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Witness 8: `bitLeakProto` does not computationally UC-emulate `bitIdealProto` under
`UC.Computational.EmulatesOn` (advantage `≥ 1 / 2` against every strict-PPT simulator). -/
theorem not_emulatesOn_bitLeakProto :
    ¬ EmulatesOn leakPartyPort realBitLeakNetPort
        (Profile.all realBitLeakNetPort) (Profile.all idealBitSilentNetPort)
        bitLeakProto bitIdealProto := by
  intro hem
  obtain ⟨S, w⟩ := hem (dummyAdversary 2 _ _)
    ((Profile.eligible_all_iff _ _ _).mpr (Adversary.isPPT_dummyAdversary 2 realBitLeakNetPort))
  have hclose := w.close ∅ bitLeakEnv ((Profile.tests_all_iff _ _ _ _ _ _).mpr bitLeakEnv_isPPT)
  have hneg := hclose bitLeakSampler bitLeakSampler_isPPTOn
  exact not_negligible_of_eventually_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (Filter.Eventually.of_forall (advantage_sampled_bitLeakProto_ge S)) hneg

end CslibFrontierTests.Crypto.GameAttackWitnesses
