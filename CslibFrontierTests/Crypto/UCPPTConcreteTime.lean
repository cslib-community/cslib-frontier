/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.QueryBounds
import CslibFrontier.Crypto.Protocols.UC.PPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.ConcreteTime
import CslibFrontier.Crypto.Protocols.UC.PPT.Execution
import CslibFrontier.Crypto.Protocols.UC.PPT.Link
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Support
public import CslibFrontierTests.Crypto.UCPPT
public import CslibFrontierTests.Crypto.UCPPTLink

/-!
# Tests for `UC.PPT.ConcreteTime`

End-to-end instantiations and non-vacuity witnesses for
`CslibFrontier.Crypto.Protocols.UC.PPT.ConcreteTime`:

1. Explicit closed-form TM certificate for `dummyAdversary` (`dummyAdversary_explicit_unit_witness`)
   and strict-PPT round-trip on `msgPort` (`dummyAdversary_msgPort_concrete_toPPT`).
2. Two-way strict-PPT <-> concrete `(t, q)` witnesses on `coinStore.toProtocol`, `windowProtocol`,
   and `pollEnv`, plus `Environment.ComputesInTime.withinTimeAndQueries`.
3. Algebraic wrapper, composition, linking, and closed-execution certificates (`.liftAdversary`,
   `.routeCorrupt`, `.compOfBoundedState`, `.absorbAdversary`, `exec_computesInTime`,
   `exec_withinTime`), tracking exact query counts.
4. Non-vacuity negative witnesses showing that:
   - a 2-query adversary (`twoQueryAdv`) cannot satisfy `Machine.ComputesInTime` with
     `queryBound = 1` (`twoQueryAdv_not_concreteCert_oneQuery`);
   - an unbounded echoing adversary (`echoAdv`) cannot satisfy `Machine.IsConcreteReplyBounded`
     under any cap (`echoAdv_not_concreteReplyBounded`); and
   - `Machine.id` on `msgPort` fails any `ConcreteStepCertificate` with `stepTime = 0` via
     `ConcreteStepCertificate.replyLength_le` (`msgId_zero_stepTime_fails`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCPPTConcreteTime

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCPPT
open CslibFrontierTests.Crypto.UCPPTLink

/-! ### 1. Closed-form explicit `dummyAdversary` certificate and strict-PPT bridge -/

section DummyAdversaryTests

/-- Explicit closed-form `ConcreteStepCertificate` for `dummyAdversary 2 Unit Unit` built directly
from `dummyAdversaryConcreteStepCertificate`, with `initTime = 2`, `queryBound = 1`,
`normTime = 2`, `normSpace = 0`, and `growth = 0`. -/
theorem dummyAdversary_explicit_unit_witness :
    ∃ (tPrep : PPTParam 2 × (Unit × List Bool) × List Bool → ℕ)
      (tPostCap : PPTParam 2 → Unit × List Bool → List Bool → ℕ),
      Adversary.ComputesInTime (dummyAdversary 2 Unit Unit) unitPort unitPort
        (fun _ => 2)
        (fun p req state =>
          2 * (2 * tPrep (p, req, state) +
            (4 * (unitPort.query (unitPort.queryDecoder.decode req.2)).length +
              2 * p.replyBound + 6) + 4) + tPostCap p req state + 4)
        (fun _ _ _ => 1) (fun _ _ => 2) (fun _ _ => 0) (fun _ _ => 0) := by
  have hqPoly : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        (unitPort.query (unitPort.queryDecoder.decode x.2.1.2), x.1.replyBound))
      (encUCWordCall 2 Unit) (encProd encBits encUnary) := by
    unfold encUCWordCall encHandlerCall
    have hqDec := unitPort.queryDecoder.computableInPolyTime
    fun_prop
  have hrPoly : ComputableInPolyTime
      (fun r : List Bool => (unitPort.reply (unitPort.replyDecoder.decode r), ([] : List Bool)))
      encBits (encProd encBits encBits) := by
    have hrDec := unitPort.replyDecoder.computableInPolyTime
    fun_prop
  obtain ⟨tp, _, _, -, hqPrep⟩ := hqPoly.exists_bounds
  obtain ⟨tr, _, htrPoly, -, hrPost⟩ := hrPoly.exists_bounds
  obtain ⟨cr, dr, htrLe⟩ := polynomiallyBounded_iff_le.mp htrPoly
  let tPostCap : PPTParam 2 → Unit × List Bool → List Bool → ℕ :=
    fun p _ _ => cr * (p.replyBound + 1) ^ dr
  let cert := dummyAdversaryConcreteStepCertificate (n := 2) unitPort hqPrep hrPost
    (tPostCap := tPostCap) fun p _ _ r hr =>
      (htrLe r.length).trans (Nat.mul_le_mul_left cr (Nat.pow_le_pow_left (by omega) dr))
  exact ⟨fun x => tp ((encUCWordCall 2 Unit) x).length, tPostCap, ⟨cert⟩⟩

/-- Concrete `dummyAdversary_concreteStepCertificate` witness over `msgPort`, lifting back to
`Adversary.IsPPT` via `Machine.ComputesInTime.isPPTFamily`. -/
theorem dummyAdversary_msgPort_concrete_toPPT :
    (dummyAdversary 2 (List Bool) (List Bool)).IsPPT msgPort msgPort := by
  obtain ⟨st, hst, hcomp⟩ := dummyAdversary_concreteStepCertificate 2 msgPort
  exact hcomp.isPPTFamily (PolyBounded.const 2) hst (PolyBounded.const 2) (PolyBounded.const 0)

end DummyAdversaryTests

/-! ### 2. Two-way strict-PPT <-> concrete `(t, q)` witnesses -/

section BridgeTests

/-- `coinStore.toProtocol` inherits a polynomially bounded `Protocol.ComputesInTime` witness from
`coinStore_toProtocol_isPPT`. -/
theorem coinStore_toProtocol_computesInTime :
    ∃ (it : PPTParam 2 → ℕ)
      (st qb : PPTParam 2 →
        (WordInterface.protocol coinPartyPort unitPort).Channel × List Bool → List Bool → ℕ)
      (nt ns g : PPTParam 2 → List Bool → ℕ),
      PolyBounded (fun p => (encPPTParam 2 p).length) it ∧
      PolyBounded (fun x => (encUCWordCall 2
        (WordInterface.protocol coinPartyPort unitPort).Channel x).length)
        (fun ⟨p, req, s⟩ => st p req s) ∧
      Protocol.ComputesInTime coinStore.toProtocol coinPartyPort unitPort it st qb nt ns g := by
  obtain ⟨it, st, qb, nt, ns, g, hit, hst, _, _, _, _, hcert⟩ :=
    coinStore_toProtocol_isPPT.exists_computesInTime
  exact ⟨it, st, qb, nt, ns, g, hit, hst, hcert⟩

/-- `windowProtocol` inherits a concrete certificate directly from `windowProtocolCert` via
`PPTCertificate.exists_concreteStepCertificate`. -/
theorem windowProtocol_concreteStepCertificate :
    ∃ (it : PPTParam 2 → ℕ)
      (st qb : PPTParam 2 →
        (WordInterface.protocol coinPartyPort unitPort).Channel × List Bool → List Bool → ℕ)
      (nt ns : PPTParam 2 → List Bool → ℕ),
      Nonempty (ConcreteStepCertificate windowProtocol WordInterface.empty
        (WordInterface.protocol coinPartyPort unitPort)
        it st qb nt ns windowProtocolCert.growth) := by
  obtain ⟨it, st, qb, nt, ns, _, _, _, _, _, hcert⟩ :=
    windowProtocolCert.exists_concreteStepCertificate
  exact ⟨it, st, qb, nt, ns, hcert⟩

private def pollEnv (AdvQ AdvR : Type) : Environment 2 Bool (List Bool) AdvQ AdvR :=
  fun _ _ => do
    let r ← ProbOracleComp.query (spec := execSpec 2 Bool (List Bool) AdvQ AdvR)
      (Sum.inl ((1 : Fin 2), false))
    return (coinPartyPort.reply r).headD false

private theorem pollEnv_isPPT {AdvQ AdvR : Type} (adv : WordPort AdvQ AdvR) :
    (pollEnv AdvQ AdvR).IsPPT coinPartyPort adv := by
  let iE := WordInterface.exec coinPartyPort adv
  have hq : IsOraclePPTOn encEnvParam encBits fun e : EnvParam =>
      iE.reply (Sum.inl ((1 : Fin 2), false)) <$> ProbOracleComp.lowerWith iE e.replyBound
        (ProbOracleComp.query (spec := execSpec 2 Bool (List Bool) AdvQ AdvR)
          (Sum.inl ((1 : Fin 2), false))) :=
    iE.isOraclePPTOn_lowerWith_query (query := fun _ => Sum.inl ((1 : Fin 2), false))
      (limit := fun e : EnvParam => e.replyBound) (ComputableInPolyTime.const _)
      (ComputableInPolyTime.const _) (by fun_prop)
  have hpost : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool :=
    ComputableInPolyTime.headD false
  refine (hq.map hpost).congr fun e State oracle s => ?_
  simp only [pollEnv, iE, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
    WordInterface.exec, WordInterface.sum, WordInterface.net, Functor.map_map]
  rfl

/-- Concrete `pollEnv` witness bridged into `Game.WithinTimeAndQueries` at `replyCap = 4` and
security parameter `κ = 3`. -/
theorem pollEnv_withinTimeAndQueries :
    ∃ (qZ : EnvParam → ℕ) (T : ℕ → ℕ → ℕ),
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      Game.WithinTimeAndQueries encBool 3 (T 3 0, qZ ⟨3, 4, []⟩)
        (fun sec aux => ProbOracleComp.lowerWith (WordInterface.exec coinPartyPort unitPort) 4
          (pollEnv Unit Unit sec aux)) := by
  obtain ⟨tZ, qZ, htZ, _, hZ⟩ := (pollEnv_isPPT unitPort).exists_computesInTime
  obtain ⟨T, hT, hwt⟩ := hZ.withinTimeAndQueries htZ 4 3
  exact ⟨qZ, T, hT, hwt⟩

end BridgeTests

/-! ### 3. Concrete composition, linking, and closed `exec` certificates -/

section CompositionAndExecTests

private def constFlagProtocol : Protocol 2 Bool (List Bool) Unit Unit := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle := fun
      | Sum.inl _, _ => pure (some [true], PUnit.unit)
      | Sum.inr (), _ => pure ((), PUnit.unit) }

private theorem constFlagProtocol_isPPT :
    constFlagProtocol.IsPPT coinPartyPort unitPort := by
  let iP := WordInterface.protocol coinPartyPort unitPort
  let EIn := encHandlerCall (encPPTParam 2) (encFinite iP.Channel) encBits
  let branch : iP.Channel → PPTParam 2 × (iP.Channel × List Bool) × List Bool →
      WordOracleComp WordInterface.empty.Channel (List Bool × List Bool) := fun c _ =>
    match c with
    | .inl () => pure (coinPartyPort.reply (some [true]), [])
    | .inr () => pure (unitPort.reply (), [])
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
    handle := by
      have htag : ComputableInPolyTime
          (fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool => x.2.1.1)
          EIn (encFinite iP.Channel) := by unfold EIn encHandlerCall; fun_prop
      refine (IsOraclePPTOn.finite_cases (branch := branch) htag ?_).congr
        fun x State oracle s => ?_
      · rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
        · exact (ComputableInPolyTime.const (encIn := EIn) (encOut := encProd encBits encBits)
            (coinPartyPort.reply (some [true]), [])).isPPTOn.isOraclePPTOn
        · exact (ComputableInPolyTime.const (encIn := EIn) (encOut := encProd encBits encBits)
            (unitPort.reply (), [])).isPPTOn.isOraclePPTOn
      · rcases x with ⟨p, ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, req⟩, sw⟩ <;>
          simp only [branch, wordHandle, constFlagProtocol, punitWordCodec, WordInterface.protocol,
            WordInterface.sum, WordInterface.net, StateT.run, ProbOracleComp.lowerWith,
            ProbOracleComp.simulate_pure, map_pure] <;> rfl
    normalize := ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits)
      (encOut := encBits) []
    growth _ _ := 0
    growth_poly := PolyBounded.const 0
    preserve _ _ _ out hout := by
      rcases OracleComp.mem_supportWith_map_iff.mp hout with ⟨_, _, rfl⟩
      exact Nat.le_refl 0 }⟩

private theorem constFlagProtocol_concreteReplyBounded :
    Machine.IsConcreteReplyBounded constFlagProtocol WordInterface.empty
      (WordInterface.protocol coinPartyPort unitPort) (fun _ => 2) := by
  intro p q s res hres
  rcases q with ⟨i, b⟩ | ⟨⟩
  · simp only [constFlagProtocol, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_pure, OracleComp.support] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    simp [WordInterface.protocol, WordInterface.sum, WordInterface.net, coinPartyPort,
      WordPort.party, coinInputPort, encSilentOption_some, encBits_apply]
  · simp only [constFlagProtocol, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_pure, OracleComp.support] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    simp [WordInterface.protocol, WordInterface.sum, WordInterface.net, unitPort, encUnit_apply]

/-- Composing two concrete `dummyAdversary` / `Machine.id` certificates via
`ConcreteStepCertificate.compOfBoundedState` yields exact multiplicative query count `1 * 1`. -/
theorem dummyAdversary_comp_id_concrete :
    ∃ (it' : PPTParam 2 → ℕ)
      (st' : PPTParam 2 → (WordInterface.net msgPort).Channel × List Bool → List Bool → ℕ)
      (nt' ns' g' : PPTParam 2 → List Bool → ℕ),
      Machine.ComputesInTime (fun κ C => (dummyAdversary 2 _ _ κ C).comp (Machine.id _))
        (WordInterface.net msgPort) (WordInterface.net msgPort) it' st'
        (fun _ _ _ => 1 * 1) nt' ns' g' := by
  obtain ⟨stA, hstA, ⟨certA⟩⟩ := dummyAdversary_concreteStepCertificate 2 msgPort
  obtain ⟨stId, hstId, ⟨certId⟩⟩ :=
    Machine.id_exists_concreteStepCertificate (n := 2) (WordInterface.net msgPort)
  have hL : ComputableInPolyTime (fun p : PPTParam 2 => p.replyBound)
      (encPPTParam 2) encUnary := by fun_prop
  obtain ⟨it', st', nt', ns', g', _, _, _, _, _, hcomp⟩ :=
    certA.compOfBoundedState certId (PolyBounded.const 2) hstA (PolyBounded.const 2)
      (PolyBounded.const 0) (PolyBounded.const 2) hstId (PolyBounded.const 2)
      (PolyBounded.const 0) (fun p => p.replyBound) hL (fun _ => 0) (PolyBounded.const 0)
      (fun p _ _ y hy => by
        simp only [Machine.id, StateT.run, StateT.lift, ProbOracleComp.lowerWith,
          ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
          WordInterface.lowerQuery, OracleComp.support] at hy
        obtain ⟨r, hr, hreq⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
        obtain ⟨v, hv, hvr⟩ := OracleComp.mem_supportWith_map_iff.mp hr
        obtain ⟨u, _, huv⟩ := OracleComp.mem_supportWith_map_iff.mp hv
        have h1 : y.1 = r := (Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hreq)).1
        rw [h1, ← hvr, ← huv]
        simp only [WordInterface.net, msgPort, Decoder.bits, encBits_apply, id_eq,
          List.length_take]
        omega)
      (fun p q s y hy => by
        have hp := certId.preserve p ((WordInterface.net msgPort).channel q,
          (WordInterface.net msgPort).request q) s
          ((WordInterface.net msgPort).reply q y.1, (certId.codec p.secParam p.corrupted).enc y.2)
          (by
            rw [wordHandle, WordInterface.decodeQuery_request,
              (certId.codec p.secParam p.corrupted).decode_enc]
            exact OracleComp.mem_supportWith_map_iff.mpr ⟨y, hy, rfl⟩)
        exact hp.trans (by simp))
      (fun _ => 1) (fun _ _ _ => le_rfl)
  exact ⟨it', st', nt', ns', g', hcomp⟩

/-- Lifting `dummyAdversary` with `.liftAdversary`, absorbing it into `pollEnv`, and running closed
`exec` produces `Game.WithinTime`. -/
theorem constFlagProtocol_exec_withinTime :
    ∃ tExec : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry tExec) ∧
      Game.WithinTime encBool 3 (tExec 3 0)
        (fun κ z => exec constFlagProtocol (dummyAdversary 2 _ _) {0}
          (pollEnv (RoutedNetQ 2 Bool Unit) (RoutedNetR (List Bool) Unit)) κ z) := by
  let routed := WordPort.sum coinPartyPort unitPort
  let adv := dummyAdversary 2 (RoutedNetQ 2 Bool Unit) (RoutedNetR (List Bool) Unit)
  obtain ⟨itπ, stπ, qbπ, ntπ, nsπ, gπ, hitπ, hstπ, _, hntπ, _, hgπ, ⟨certπ⟩⟩ :=
    constFlagProtocol_isPPT.exists_computesInTime
  obtain ⟨stA, hstA, ⟨certA⟩⟩ := dummyAdversary_concreteStepCertificate 2 routed
  obtain ⟨advCap, hrbPoly, hAR⟩ :=
    (Machine.isReplyBounded_id (n := 2) (WordInterface.net routed)).exists_concrete
  obtain ⟨tZ, qZ, htZ, _, hZ⟩ := (pollEnv_isPPT routed).exists_computesInTime
  have hidx : ComputableInPolyTime (fun w => (coinPartyPort.queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)) :=
    WordPort.computable_partyIndex coinInputPort
  obtain ⟨tExec, htExecPoly, htExec⟩ :=
    exec_computesInTime hidx certπ hitπ hstπ hntπ hgπ (PolyBounded.const 2)
      constFlagProtocol_concreteReplyBounded certA (PolyBounded.const 2) hstA
      (PolyBounded.const 2) (PolyBounded.const 0) hrbPoly hAR htZ hZ {0}
  exact ⟨tExec, htExecPoly, exec_withinTime {0} htExec 3⟩

/-- Concrete `.liftAdversary` and `Environment.ComputesInTime.absorbAdversary` witness on
`pollEnv` and `dummyAdversary`. -/
theorem pollEnv_absorb_dummyAdversary :
    ∃ (cap tOut : EnvParam → ℕ) (qZ : EnvParam → ℕ),
      PolyBounded (fun e : EnvParam => (encEnvParam e).length) tOut ∧
      Environment.ComputesInTime
        (absorbAdversary {0} (dummyAdversary 2 Unit Unit) (pollEnv Unit Unit))
        coinPartyPort unitPort tOut (fun e => qZ ⟨e.secParam, cap e, e.aux⟩ * 1) := by
  obtain ⟨stA, hstA, ⟨certA⟩⟩ := dummyAdversary_concreteStepCertificate 2 unitPort
  have hAR : Machine.IsConcreteReplyBounded (dummyAdversary 2 Unit Unit)
      (WordInterface.net unitPort) (WordInterface.net unitPort) (fun _ => 0) := by
    intro p q s res hres
    simp [WordInterface.net, unitPort, encUnit_apply]
  obtain ⟨tZ, qZ, htZ, _, hZ⟩ := (pollEnv_isPPT unitPort).exists_computesInTime
  obtain ⟨cap, tOut, htOut, hres⟩ :=
    hZ.absorbAdversary htZ certA (PolyBounded.const 2) hstA (PolyBounded.const 2)
      (PolyBounded.const 0) (PolyBounded.const 0) hAR {0} (fun _ => 1) (fun _ _ _ _ => le_rfl)
  exact ⟨cap, tOut, qZ, htOut, hres⟩

end CompositionAndExecTests

/-! ### 4. Negative boundary witnesses (non-vacuity of concrete budgets) -/

section NegativeBoundaryTests

private def twoQueryAdv : Adversary 2 (List Bool) (List Bool) (List Bool) (List Bool) :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle := fun w _ => do
        let _ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) w
        let r ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) w
        pure (r, PUnit.unit) }

/-- **Negative query-budget witness:** `twoQueryAdv` issues two queries on activation `[true]`, so
no `ConcreteStepCertificate` can certify it with `queryBound = 1`, regardless of codec or step
times. -/
theorem twoQueryAdv_not_concreteCert_oneQuery :
    ¬ ∃ (initTime : PPTParam 2 → ℕ)
        (stepTime : PPTParam 2 → (WordInterface.net msgPort).Channel × List Bool → List Bool → ℕ)
        (normTime normSpace growth : PPTParam 2 → List Bool → ℕ),
        Machine.ComputesInTime twoQueryAdv (WordInterface.net msgPort) (WordInterface.net msgPort)
          initTime stepTime (fun _ _ _ => 1) normTime normSpace growth := by
  rintro ⟨_, _, _, _, _, ⟨cert⟩⟩
  let s0 := (cert.codec 1 ∅).enc PUnit.unit
  let oracle : (WordInterface.net msgPort).Channel × List Bool → StateT Unit PMF (List Bool) :=
    fun _ s => PMF.pure ([true], s)
  have hqb := cert.isQueryBounded ⟨1, 4, ∅⟩ ((), [true]) s0
  have h1 : (([true], PUnit.unit), (), [⟨((), [true]), [true]⟩, ⟨((), [true]), [true]⟩]) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript oracle)
        (ProbOracleComp.lowerWith (WordInterface.net msgPort) 4
          (((twoQueryAdv 1 ∅).handle [true]).run PUnit.unit)) ((), [])).support := by
    simp only [twoQueryAdv, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      WordInterface.net, msgPort, Decoder.bits, encBits_apply, id_eq]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
    dsimp only [oracle, OracleComp.withTranscript]
    simp only [Prod.map_id, PMF.bind_map, CompTriple.comp_eq, PMF.support_bind,
      Function.comp_apply, Prod.map_snd, id_eq, Prod.map_fst, PMF.support_pure]
    exact Set.mem_iUnion₂.mpr ⟨([true], ()), Set.mem_singleton _,
      Set.mem_iUnion₂.mpr ⟨([true], ()), Set.mem_singleton _, Set.mem_singleton_iff.mpr rfl⟩⟩
  have hrun : (([true], s0), (), [⟨((), [true]), [true]⟩, ⟨((), [true]), [true]⟩]) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript oracle)
        (wordHandle twoQueryAdv (WordInterface.net msgPort) (WordInterface.net msgPort)
          cert.codec ⟨1, 4, ∅⟩ ((), [true]) s0) ((), [])).support := by
    have hdec : (cert.codec 1 ∅).decode s0 = PUnit.unit := (cert.codec 1 ∅).decode_enc PUnit.unit
    have hreq : (WordInterface.net msgPort).decodeQuery () [true] = [true] := rfl
    rw [wordHandle, hreq, hdec, ProbOracleComp.runWith_map]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_, h1, rfl⟩
  have hlen := hqb.length_transcript_le oracle hrun
  simp at hlen

private def echoAdv : Adversary 2 (List Bool) (List Bool) (List Bool) (List Bool) :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle := fun w _ => pure (w, PUnit.unit) }

/-- **Negative reply-cap witness:** `echoAdv` returns its full input word, so no cap
`cap : PPTParam 2 → ℕ` can satisfy `Machine.IsConcreteReplyBounded`. -/
theorem echoAdv_not_concreteReplyBounded :
    ¬ ∃ cap : PPTParam 2 → ℕ,
        Machine.IsConcreteReplyBounded echoAdv
          (WordInterface.net msgPort) (WordInterface.net msgPort) cap := by
  rintro ⟨cap, hcap⟩
  let p : PPTParam 2 := ⟨0, 0, ∅⟩
  let w : List Bool := List.replicate (cap p + 1) true
  have hmem : (w, PUnit.unit) ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net msgPort) p.replyBound (((echoAdv 0 ∅).handle w).run PUnit.unit)) := by
    simp [echoAdv, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure,
      OracleComp.support]
    rfl
  have hlen := hcap p w PUnit.unit (w, PUnit.unit) hmem
  simp [WordInterface.net, msgPort, encBits_apply, w] at hlen

/-- **Negative step-time witness:** via `ConcreteStepCertificate.replyLength_le`, `Machine.id`
on `msgPort` cannot admit any `ConcreteStepCertificate` with `stepTime = 0`, because returning a
1-bit reply `[true]` requires at least `1` step. -/
theorem msgId_zero_stepTime_fails :
    ¬ ∃ (initTime : PPTParam 2 → ℕ)
        (queryBound : PPTParam 2 → (WordInterface.net msgPort).Channel × List Bool →
          List Bool → ℕ)
        (normTime normSpace growth : PPTParam 2 → List Bool → ℕ),
        Nonempty (ConcreteStepCertificate
          (fun _ _ => Machine.id (netSpec (List Bool) (List Bool)))
          (WordInterface.net msgPort) (WordInterface.net msgPort)
          initTime (fun _ _ _ => 0) queryBound normTime normSpace growth) := by
  rintro ⟨_, _, _, _, _, ⟨cert⟩⟩
  let p : PPTParam 2 := ⟨1, 4, ∅⟩
  have hmem : ([true], PUnit.unit) ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net msgPort) p.replyBound
        (((Machine.id (netSpec (List Bool) (List Bool))).handle [true]).run PUnit.unit)) := by
    simp only [Machine.id, StateT.run, StateT.lift, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
      WordInterface.lowerQuery, WordInterface.net, msgPort, Decoder.bits, encBits_apply, id_eq,
      OracleComp.support]
    refine OracleComp.mem_supportWith_bind_iff.mpr
      ⟨[true], OracleComp.mem_supportWith_map_iff.mpr
        ⟨[true], OracleComp.mem_supportWith_map_iff.mpr ⟨[true], by simp, rfl⟩,
          by simp⟩, by simp⟩
  have hlen := cert.replyLength_le p [true] PUnit.unit ([true], PUnit.unit) hmem
  simp [WordInterface.net, msgPort] at hlen

end NegativeBoundaryTests

end CslibFrontierTests.Crypto.UCPPTConcreteTime
