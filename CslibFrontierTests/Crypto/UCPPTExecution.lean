/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.SimPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Completeness
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulation
import CslibFrontier.Crypto.Protocols.UC.Execution
import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Crypto.Protocols.UC.PPT.Execution
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontierTests.Crypto.UCPPT
import CslibFrontierTests.Crypto.UCPPTLink

/-!
# UC PPT wrappers and execution tests
-/

set_option linter.privateModule false

/-!
## Tests for `UC.PPT.Wrappers`

Non-degenerate witnesses for `CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers`:

1. Length-changing `PortMap` witness (`prependFalseMap`): a strict-PPT adapter with `replyMap`
   growing words by `1` bit (`w ↦ false :: w`) and distinct `r = 2` vs `capIn = 3`. Against an
   overlong `[true, true, true]` reply, the adapted computation evaluates to `[false, true, true]`,
   sensitive to taking the `r = 2` outer prefix before translation (`≠ [false, true]` and
   `≠ [false, true, true, true]`).
2. `corruptRouter` over the shared `coinStore` protocol from `UCPPT`: blocked environment inputs
   at corrupted party `1` drop without mutating state, adversary-routed inputs to party `1` and
   honest party-`0` inputs reach `coinStore`, an adversary poll returns `Sum.inl (some s)`, and
   `Protocol.IsPPT.corruptRouter` certifies the routed protocol via
   `WordPort.computable_partyIndex`.
3. `logAdv` and `liftAdversary`: a stateful unary-counter adversary forwarding `List Bool` queries
   is certified via `WordInterface.isOraclePPTOn_lowerWith_decodeQuery`, lifted via
   `Adversary.IsPPT.liftAdversary`, and evaluated on an off-image state word `[false]` to confirm
   left-channel forwarding and state-word normalization.
-/
namespace CslibFrontierTests.Crypto.UCPPTWrappers

open Cslib Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCPPT

/-- Unary `WordCodec` for `ℕ`, shared by counter-bearing test fixtures. -/
def unaryCodec : WordCodec ℕ where
  enc := encUnary
  decode := Decoder.unary.decode
  decode_enc := Decoder.unary.decode_enc

/-- Shared `normalize` witness for `unaryCodec`. -/
theorem computable_normalize_unary (n : ℕ) :
    ComputableInPolyTime
      (fun x : PPTParam n × List Bool => unaryCodec.enc (unaryCodec.decode x.2))
      (encProd (encPPTParam n) encBits) encBits :=
  (ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits) (fun _ => rfl)).comp
    (Decoder.unary.computableInPolyTime.comp (ComputableInPolyTime.snd _ _))

/-- Shared handler step for unary-counter forwarding machines (`logAdvCert`, `relayHybridCert`):
forwards the decoded request word on channel `cN` of `iN` and increments the unary state word. -/
theorem isOraclePPTOn_forwardAndIncUnary {n : ℕ} {ι : Type} {I : ι → Type}
    {chOut : Type} [Finite chOut] (iN : WordInterface I) (cN : iN.Channel) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam n) (encFinite chOut) encBits)
      (encProd encBits encBits)
      (fun x : PPTParam n × (chOut × List Bool) × List Bool =>
        (fun r => (r, encUnary (Decoder.unary.decode x.2.2 + 1))) <$>
          (iN.reply (iN.decodeQuery cN x.2.1.2) <$>
            ProbOracleComp.lowerWith iN x.1.replyBound
              (ProbOracleComp.query (iN.decodeQuery cN x.2.1.2)))) := by
  let EIn := encHandlerCall (encPPTParam n) (encFinite chOut) encBits
  have hq : IsOraclePPTOn EIn encBits
      (fun x : PPTParam n × (chOut × List Bool) × List Bool =>
        iN.reply (iN.decodeQuery cN x.2.1.2) <$>
          ProbOracleComp.lowerWith iN x.1.replyBound
            (ProbOracleComp.query (iN.decodeQuery cN x.2.1.2))) :=
    iN.isOraclePPTOn_lowerWith_decodeQuery (ComputableInPolyTime.const cN)
      (by unfold EIn encHandlerCall; fun_prop) (by unfold EIn encHandlerCall; fun_prop)
  have hsucc : ComputableInPolyTime
      (fun pair : (PPTParam n × (chOut × List Bool) × List Bool) × List Bool =>
        (pair.2, encUnary (Decoder.unary.decode pair.1.2.2 + 1)))
      (encProd EIn encBits) (encProd encBits encBits) := by
    have hsw : ComputableInPolyTime
        (fun pair : (PPTParam n × (chOut × List Bool) × List Bool) × List Bool =>
          Decoder.unary.decode pair.1.2.2)
        (encProd EIn encBits) encUnary := by
      refine Decoder.unary.computableInPolyTime.comp ?_
      unfold EIn encHandlerCall; fun_prop
    have hinc := (ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits)
      (fun _ => rfl)).comp
      (ComputableInPolyTime.unary_add.comp (hsw.prod (ComputableInPolyTime.const 1)))
    exact (ComputableInPolyTime.snd EIn encBits).prod hinc
  exact (hq.keep_input.map hsucc).congr fun x State oracle s => by
    simp only [ProbOracleComp.runWith_map, PMF.map_comp, Function.comp_def, Prod.map, id_eq]

/-! ### 1. Length-changing `PortMap` adapter witness -/

section LengthChangingAdapterWitness

private def prependFalseMap :
    WordInterface.PortMap (WordInterface.net msgPort) (WordInterface.net msgPort) where
  queryMap := id
  replyBack _ r := false :: r
  channelMap := id
  wordMap _ w := w
  replyMap _ w := false :: w
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap _ _ := rfl
  wordMap_poly := ComputableInPolyTime.snd (encFinite (WordInterface.net msgPort).Channel) encBits
  replyMap_poly := ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false)
    (ComputableInPolyTime.snd (encFinite (WordInterface.net msgPort).Channel) encBits)

private noncomputable def tripleOracle :
    (WordInterface.net msgPort).Channel × List Bool → StateT Unit PMF (List Bool)
  | _, s => PMF.pure ([true, true, true], s)

/-- `WordInterface.isOraclePPTOn_lowerWith_adapt` certifies `prependFalseMap.adapt` at `r = 2`
from an inner certificate at `capIn = 3` (`r ≠ capIn`). -/
theorem prependFalseMap_adapt_isOraclePPTOn :
    IsOraclePPTOn encUnit encBits (fun _ : Unit =>
      ProbOracleComp.lowerWith (WordInterface.net msgPort) 2
        (prependFalseMap.adapt
          (ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) []))) := by
  have hinner : IsOraclePPTOn encUnit encBits (fun _ : Unit =>
      ProbOracleComp.lowerWith (WordInterface.net msgPort) 3
        (ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) [])) := by
    have hq := (WordInterface.net msgPort).isOraclePPTOn_lowerWith_query
      (input := encUnit) (query := fun _ : Unit => ([] : List Bool)) (limit := fun _ => 3)
      (ComputableInPolyTime.const ()) (ComputableInPolyTime.const []) (ComputableInPolyTime.const 3)
    exact hq.congr fun _ State oracle s => rfl
  refine WordInterface.isOraclePPTOn_lowerWith_adapt prependFalseMap hinner
    (ComputableInPolyTime.const 2) fun _ _ w => ?_
  simp only [prependFalseMap, List.length_cons]
  have hlen : (List.take 2 w).length ≤ 2 := List.length_take_le 2 w
  omega

/-- Against an overlong `[true, true, true]` oracle reply, adapting at outer prefix `r = 2`
returns `[false, true, true]`: taking the `2`-bit prefix before translation differs from
truncating after translation (`[false, true]`) and from using `capIn = 3`
(`[false, true, true, true]`). -/
theorem prependFalseMap_adapt_prefix_before_translate :
    ProbOracleComp.runWith tripleOracle
        (ProbOracleComp.lowerWith (WordInterface.net msgPort) 2
          (prependFalseMap.adapt
            (ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) []))) () =
      PMF.pure ([false, true, true], ()) ∧
    ([false, true, true] ≠ [false, true] ∧ [false, true, true] ≠ [false, true, true, true]) := by
  refine ⟨?_, by decide, by decide⟩
  simp only [prependFalseMap, WordInterface.PortMap.adapt, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, tripleOracle, PMF.pure_map]
  rfl

end LengthChangingAdapterWitness

/-! ### 2. `corruptRouter` branches and certificate witness on `coinStore` -/

section CorruptRouterWitness

/-- Under `corruptRouter {1} (coinStore.toProtocol κ {1})`, environment inputs to corrupted party
`1` return `none` without changing state, adversary-routed inputs to party `1` forward to
`coinStore`, and environment inputs to honest party `0` reach `coinStore`. -/
theorem coinStore_corruptRouter_branches (κ : ℕ) (b : Bool) :
    (corruptRouter ({1} : Finset (Fin 2)) (coinStore.toProtocol κ {1})).handle
        (Sum.inl ((1 : Fin 2), b)) = pure none ∧
    (corruptRouter ({1} : Finset (Fin 2)) (coinStore.toProtocol κ {1})).handle
        (Sum.inr (.inl ((1 : Fin 2), b))) =
      Sum.inl <$> (coinStore.toProtocol κ {1}).handle (Sum.inl ((1 : Fin 2), b)) ∧
    (corruptRouter ({1} : Finset (Fin 2)) (coinStore.toProtocol κ {1})).handle
        (Sum.inl ((0 : Fin 2), b)) =
      (coinStore.toProtocol κ {1}).handle (Sum.inl ((0 : Fin 2), b)) := by
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp [corruptRouter, h1]; rfl
  · simp [corruptRouter, h1]
  · simp [corruptRouter, h0]

/-- Concrete routed poll evaluation on `corruptRouter {1} (coinStore.toProtocol κ {1})`: an
adversary-routed poll at corrupted party `1` returns `Sum.inl (some s)` without modifying state. -/
theorem coinStore_corruptRouter_adv_poll_eval (κ : ℕ) (b : Bool) (s : List Bool) :
    ProbOracleComp.runWith emptyFunctionOracle
        (ProbOracleComp.lowerWith WordInterface.empty 0
          (((corruptRouter ({1} : Finset (Fin 2)) (coinStore.toProtocol κ {1})).handle
            (Sum.inr (.inl ((1 : Fin 2), b)))).run s)) () =
      PMF.pure (((Sum.inl (some s) : RoutedNetR (List Bool) Unit), s), ()) := by
  rw [(coinStore_corruptRouter_branches κ b).2.1]
  let s' : coinStore.State := s
  have hev : ((coinStore.onInput (1 : Fin 2) b).run s').eval =
      PMF.pure ((some s : Option (List Bool)), s') :=
    coinStore_onInput_one_eval b s
  change ProbOracleComp.runWith emptyFunctionOracle
      (ProbOracleComp.lowerWith WordInterface.empty 0
        (Prod.map Sum.inl id <$>
          ProbOracleComp.sample ((coinStore.onInput (1 : Fin 2) b).run s'))) () = _
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, ProbOracleComp.simulate_sample,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, hev, PMF.pure_map, PMF.pure_map]
  rfl

/-- Static-corruption routing around `coinStore.toProtocol` preserves `Protocol.IsPPT`, using
`WordPort.computable_partyIndex` to extract the party index from `coinPartyPort`. -/
theorem coinStore_corruptRouter_isPPT :
    Protocol.IsPPT (fun κ C => corruptRouter C (coinStore.toProtocol κ C))
      coinPartyPort (WordPort.sum coinPartyPort unitPort) :=
  coinStore_toProtocol_isPPT.corruptRouter (WordPort.computable_partyIndex coinInputPort)

end CorruptRouterWitness

/-! ### 3. Logging adversary and `liftAdversary` witness -/

section LiftAdversaryWitness

/-- Stateful adversary keeping a unary call counter, forwarding every `List Bool` query to the
network port and incrementing its counter by `1` on each activation. -/
private def logAdv : Adversary 2 (List Bool) (List Bool) (List Bool) (List Bool) :=
  fun _ _ =>
    { State := ℕ
      init := pure 0
      handle := fun q c => do
        let r ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
        pure (r, c + 1) }

private theorem logAdv_wordHandle_eq (p : PPTParam 2) (w sw : List Bool) :
    wordHandle logAdv (WordInterface.net msgPort) (WordInterface.net msgPort)
        (fun _ _ => unaryCodec) p ((), w) sw =
      (fun r => (r, encUnary (Decoder.unary.decode sw + 1))) <$>
        ProbOracleComp.lowerWith (WordInterface.net msgPort) p.replyBound
          (ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) w) := by
  simp only [wordHandle, logAdv, unaryCodec, StateT.run, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
  rfl

private def logAdvCert :
    PPTCertificate logAdv (WordInterface.net msgPort) (WordInterface.net msgPort) where
  codec _ _ := unaryCodec
  init := by
    change IsPPTOn (encPPTParam 2) encBits (fun _ => pure (encUnary 0))
    exact (ComputableInPolyTime.const (encUnary 0)).isPPTOn
  handle := by
    refine (isOraclePPTOn_forwardAndIncUnary (n := 2)
        (chOut := (WordInterface.net msgPort).Channel) (WordInterface.net msgPort) ()).congr
      fun x State oracle s => ?_
    rcases x with ⟨p, ⟨⟨⟩, w⟩, sw⟩
    rw [logAdv_wordHandle_eq]
    rfl
  normalize := computable_normalize_unary 2
  growth _ _ := 1
  growth_poly := PolyBounded.const 1
  preserve p req s result hr := by
    rcases req with ⟨⟨⟩, w⟩
    rw [logAdv_wordHandle_eq] at hr
    simp only [OracleComp.mem_supportWith_map_iff] at hr
    rcases hr with ⟨_, _, rfl⟩
    let s' : ℕ := s
    have hdec : Decoder.unary.decode (encUnary s') = s' := Decoder.unary.decode_enc s'
    change (encUnary (Decoder.unary.decode (encUnary s') + 1)).length ≤ (encUnary s').length + 1
    rw [hdec]
    simp only [encUnary_apply, List.length_replicate]
    omega

/-- `logAdv` is strict PPT. -/
theorem logAdv_isPPT : logAdv.IsPPT msgPort msgPort :=
  ⟨logAdvCert⟩

/-- Lifting `logAdv` past the party port yields a strict-PPT machine family over
`WordInterface.exec coinPartyPort msgPort`. -/
theorem logAdv_liftAdversary_isPPT :
    Machine.IsPPTFamily (fun κ C => liftAdversary (In := Bool) (Out := List Bool) (logAdv κ C))
      (WordInterface.protocol coinPartyPort msgPort)
      (WordInterface.exec coinPartyPort msgPort) :=
  logAdv_isPPT.liftAdversary

/-- On `liftAdversary (logAdv κ C)`, a party-channel word activation forwards on the left channel
and re-encodes even an off-image state word `[false]` into `Set.range encUnary` (`≠ [false]`). -/
theorem logAdv_liftAdversary_forwards_party_and_normalizes (p : PPTParam 2) (w : List Bool) :
    let cert := logAdvCert.liftAdversary coinPartyPort
    let iIn := WordInterface.protocol coinPartyPort msgPort
    let iOut := WordInterface.exec coinPartyPort msgPort
    let noneOracle : iIn.Channel × List Bool → StateT Unit PMF (List Bool) :=
      fun _ _ => PMF.pure (coinPartyPort.reply none, ())
    (∀ sw : List Bool,
      wordHandle (fun κ C => liftAdversary (In := Bool) (Out := List Bool) (logAdv κ C))
          iIn iOut cert.codec p (.inl (), w) sw =
        (fun r => (coinPartyPort.reply r, encUnary (Decoder.unary.decode sw))) <$>
          ProbOracleComp.lowerWith iIn p.replyBound
            (ProbOracleComp.query
              (spec := protocolSpec 2 Bool (List Bool) (List Bool) (List Bool))
              (.inl (coinPartyPort.queryDecoder.decode w)))) ∧
    (encUnary (Decoder.unary.decode [false]) ≠ [false] ∧
      ProbOracleComp.runWith noneOracle
        (wordHandle (fun κ C => liftAdversary (In := Bool) (Out := List Bool) (logAdv κ C))
          iIn iOut cert.codec ⟨p.secParam, 1, p.corrupted⟩ (.inl (), w) [false]) () =
      PMF.pure ((coinPartyPort.reply none, encUnary (Decoder.unary.decode [false])), ())) := by
  have hfwd : ∀ (q : PPTParam 2) (sw : List Bool),
      wordHandle (fun κ C => liftAdversary (In := Bool) (Out := List Bool) (logAdv κ C))
          (WordInterface.protocol coinPartyPort msgPort)
          (WordInterface.exec coinPartyPort msgPort)
          (logAdvCert.liftAdversary coinPartyPort).codec q (.inl (), w) sw =
        (fun r => (coinPartyPort.reply r, encUnary (Decoder.unary.decode sw))) <$>
          ProbOracleComp.lowerWith (WordInterface.protocol coinPartyPort msgPort) q.replyBound
            (ProbOracleComp.query
              (spec := protocolSpec 2 Bool (List Bool) (List Bool) (List Bool))
              (.inl (coinPartyPort.queryDecoder.decode w))) := by
    intro q sw
    simp only [wordHandle, liftAdversary, Machine.liftRight, PPTCertificate.liftAdversary,
      PPTCertificate.liftRight, logAdvCert, StateT.run, ProbOracleComp.lowerWith]
    rfl
  refine ⟨hfwd p, ?_, ?_⟩
  · intro h
    have hmem : false ∈ ([false] : List Bool) := by simp
    rw [← h, encUnary_apply] at hmem
    simp at hmem
  · have hfwd2 := hfwd ⟨p.secParam, 1, p.corrupted⟩ [false]
    dsimp only at hfwd2
    change ProbOracleComp.runWith _
        (wordHandle (fun κ C => liftAdversary (In := Bool) (Out := List Bool) (logAdv κ C))
          (WordInterface.protocol coinPartyPort msgPort)
          (WordInterface.exec coinPartyPort msgPort)
          (logAdvCert.liftAdversary coinPartyPort).codec ⟨p.secParam, 1, p.corrupted⟩
          (.inl (), w) [false]) () = _
    rw [hfwd2, ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    rfl

end LiftAdversaryWitness

end CslibFrontierTests.Crypto.UCPPTWrappers

/-!
## Tests for `UC.PPT.Execution`

End-to-end execution witnesses for `CslibFrontier.Crypto.Protocols.UC.PPT.Execution`:

1. `windowEnv` writes `(0, true)` and polls `(1, false)`, outputting `decide (polled ≠ some [])`.
   `windowExec_isPPT` instantiates `isPPT_exec`, `Environment.IsPPT.isPPT_run`, and
   `Machine.isReplyBounded_id`; `windowExec_eval` checks that the output law is
   `PMF.pure (decide (0 < κ))`.
2. `relayHybrid`, `relayEnv`, `relayEnv_absorbHybrid_isPPT`, and `relayCompose_window_exec_isPPT`:
   a counter-bearing forwarding hybrid protocol `relayHybrid` (reusing `unaryCodec`,
   `computable_normalize_unary`, and `isOraclePPTOn_forwardAndIncUnary` from `UCPPTWrappers`)
   is certified for `HybridProtocol.IsPPT`, `Machine.IsReplyBounded`, `hybridWrap` transfers,
   `absorbHybrid`, and dummy-adversary execution `compose relayHybrid windowProtocol` with
   `κ`-dependent output `PMF.pure (decide (0 < κ))` (`relayCompose_window_exec_eval`).
-/
namespace CslibFrontierTests.Crypto.UCPPTExecution

open Cslib Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCPPT CslibFrontierTests.Crypto.UCPPTLink
open CslibFrontierTests.Crypto.UCPPTWrappers

/-! ### 1. Shared write-then-poll environment and `windowProtocol` execution -/

/-- Environment writing `(0, true)` and polling `(1, false)`, returning
`decide (polled ≠ some [])`. -/
private def writePollEnv {AdvQ AdvR : Type} : Environment 2 Bool (List Bool) AdvQ AdvR :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), true))
    let polled ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), false))
    return decide (polled ≠ some [])

/-- `writePollEnv` is uniform strict oracle PPT (`Environment.IsPPT`) for any adversary port. -/
private theorem writePollEnv_isPPT {AdvQ AdvR : Type} (adv : WordPort AdvQ AdvR) :
    (writePollEnv (AdvQ := AdvQ) (AdvR := AdvR)).IsPPT coinPartyPort adv := by
  let iE := WordInterface.exec coinPartyPort adv
  let sp := execSpec 2 Bool (List Bool) AdvQ AdvR
  have hq (q : (Fin 2 × Bool) ⊕ AdvQ) :
      IsOraclePPTOn encEnvParam encBits fun e : EnvParam =>
        iE.reply q <$> ProbOracleComp.lowerWith iE e.replyBound
          (ProbOracleComp.query (spec := sp) q) :=
    iE.isOraclePPTOn_lowerWith_query (query := fun _ => q) (limit := EnvParam.replyBound)
      (ComputableInPolyTime.const _) (ComputableInPolyTime.const _) (by fun_prop)
  have hpost : ComputableInPolyTime
      (fun w : List Bool => decide (coinPartyPort.replyDecoder.decode w ≠ some []))
      encBits encBool := by
    have hpos : ComputableInPolyTime (fun k : ℕ => decide (0 < k)) encUnary encBool := by fun_prop
    have hlist : ComputableInPolyTime
        (fun w : List Bool => (coinPartyPort.replyDecoder.decode w).getD [true]) encBits encBits :=
      (ComputableInPolyTime.optionGetD encBits).comp
        (coinPartyPort.replyDecoder.computableInPolyTime.prod (ComputableInPolyTime.const [true]))
    have heq : ((fun k : ℕ => decide (0 < k)) ∘ (fun l : List Bool => (encBits l).length) ∘
        fun w : List Bool => (coinPartyPort.replyDecoder.decode w).getD [true]) =
        fun w : List Bool => decide (coinPartyPort.replyDecoder.decode w ≠ some []) := by
      funext w; simp only [Function.comp_apply, encBits_apply, decide_eq_decide]
      rcases coinPartyPort.replyDecoder.decode w with _ | ⟨_ | ⟨_, _⟩⟩ <;> simp
    exact heq ▸ hpos.comp ((ComputableInPolyTime.encoding_length encBits).comp hlist)
  let qPoll : (Fin 2 × Bool) ⊕ AdvQ := Sum.inl ((1 : Fin 2), false)
  have h12 := (hq (Sum.inl ((0 : Fin 2), true))).bind_with
    (second := fun e _ => iE.reply qPoll <$> ProbOracleComp.lowerWith iE e.replyBound
      (ProbOracleComp.query qPoll))
    ((hq qPoll).preprocess (ComputableInPolyTime.fst encEnvParam encBits))
  have hdec (r : Option (List Bool)) :
      coinPartyPort.replyDecoder.decode (iE.reply (Sum.inl ((1 : Fin 2), false)) r) = r :=
    coinPartyPort.replyDecoder.decode_enc r
  refine (h12.map hpost).congr fun e State oracle s => ?_
  simp only [writePollEnv, iE, qPoll, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, hdec]

/-- Environment writing `(0, true)` and polling `(1, false)`, returning
`decide (polled ≠ some [])`. -/
private def windowEnv :
    Environment 2 Bool (List Bool) (RoutedNetQ 2 Bool Unit) (RoutedNetR (List Bool) Unit) :=
  writePollEnv

/-- `windowEnv` is uniform strict oracle PPT (`Environment.IsPPT`). -/
theorem windowEnv_isPPT :
    windowEnv.IsPPT coinPartyPort (WordPort.sum coinPartyPort unitPort) :=
  writePollEnv_isPPT _

/-- End-to-end execution of `windowProtocol`, `dummyAdversary`, and `windowEnv` is `IsPPT`. -/
theorem windowExec_isPPT :
    Cslib.Probability.IsPPT encBool
      (fun κ z => exec windowProtocol (dummyAdversary 2 _ _) ∅ windowEnv κ z) :=
  isPPT_exec (WordPort.computable_partyIndex coinInputPort) windowProtocol_isPPT
    windowProtocol_isReplyBounded (Adversary.isPPT_dummyAdversary 2 _)
    (Machine.isReplyBounded_id _) windowEnv_isPPT ∅

/-- Observable, `κ`-dependent execution output: party `0` stores `[true ^^ c]` and party `1` polls
`take κ [true ^^ c]`, which is non-empty iff `0 < κ`. -/
theorem windowExec_eval (κ : ℕ) (z : List Bool) :
    ProbComp.eval (exec windowProtocol (dummyAdversary 2 _ _) ∅ windowEnv κ z) =
      PMF.pure (decide (0 < κ)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, windowEnv, writePollEnv, corruptRouter, windowProtocol,
    ProbOracleComp.sample_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
    StateT.run, Finset.notMem_empty, ↓reduceIte, h10, Machine.closeProgram_bind,
    Machine.closeProgram_sample, Machine.closeProgram_pure, ProbComp.eval_bind, ProbComp.eval_pure]
  have htake (c : Bool) : decide (some (List.take κ [true ^^ c]) ≠ some []) = decide (0 < κ) := by
    cases κ <;> rfl
  simp only [htake, PMF.bind_const]

/-! ### 2. Hybrid protocol and subroutine absorption (`relayHybrid`, `relayEnv`) -/

/-- Counter-bearing forwarding hybrid protocol relaying every party call to the subroutine's party
port and answering network queries trivially. -/
private def relayHybrid : HybridProtocol 2 Bool (List Bool) Unit Unit Bool (List Bool) :=
  fun _ _ =>
    { State := ℕ
      init := pure 0
      handle := fun
        | Sum.inl (i, b), c => do
          let r ← ProbOracleComp.query (spec := netSpec (Fin 2 × Bool) (Option (List Bool))) (i, b)
          pure (r, c + 1)
        | Sum.inr (), c => pure ((), c) }

private theorem relayHybrid_wordHandle_inl (p : PPTParam 2) (w sw : List Bool) :
    wordHandle relayHybrid (WordInterface.net coinPartyPort)
        (WordInterface.protocol coinPartyPort unitPort) (fun _ _ => unaryCodec) p (.inl (), w) sw =
      (fun r => (r, encUnary (Decoder.unary.decode sw + 1))) <$>
        ((WordInterface.net coinPartyPort).reply
            ((WordInterface.net coinPartyPort).decodeQuery () w) <$>
          ProbOracleComp.lowerWith (WordInterface.net coinPartyPort) p.replyBound
            (ProbOracleComp.query ((WordInterface.net coinPartyPort).decodeQuery () w))) := by
  simp only [wordHandle, relayHybrid, unaryCodec, WordInterface.protocol, WordInterface.sum,
    WordInterface.net, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure]
  rfl

private def relayHybridCert :
    PPTCertificate relayHybrid (WordInterface.net coinPartyPort)
      (WordInterface.protocol coinPartyPort unitPort) where
  codec _ _ := unaryCodec
  init := by
    change IsPPTOn (encPPTParam 2) encBits (fun _ => pure (encUnary 0))
    exact (ComputableInPolyTime.const (encUnary 0)).isPPTOn
  handle := by
    let iP := WordInterface.protocol coinPartyPort unitPort
    let EIn := encHandlerCall (encPPTParam 2) (encFinite iP.Channel) encBits
    have htag : ComputableInPolyTime
        (fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool => x.2.1.1)
        EIn (encFinite iP.Channel) := by
      unfold EIn encHandlerCall; fun_prop
    have hparty : IsOraclePPTOn (Operation := (WordInterface.net coinPartyPort).Channel)
        EIn (encProd encBits encBits)
        (fun x => wordHandle relayHybrid (WordInterface.net coinPartyPort) iP
          (fun _ _ => unaryCodec) x.1 (.inl (), x.2.1.2) x.2.2) := by
      refine (isOraclePPTOn_forwardAndIncUnary (n := 2) (chOut := iP.Channel)
        (WordInterface.net coinPartyPort) ()).congr fun x State oracle s => ?_
      rcases x with ⟨p, ⟨_, w⟩, sw⟩
      rw [relayHybrid_wordHandle_inl]
    have hnet : IsOraclePPTOn (Operation := (WordInterface.net coinPartyPort).Channel)
        EIn (encProd encBits encBits)
        (fun x => wordHandle relayHybrid (WordInterface.net coinPartyPort) iP
          (fun _ _ => unaryCodec) x.1 (.inr (), x.2.1.2) x.2.2) := by
      have hpair : ComputableInPolyTime
          (fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool => (x.1, x.2.2))
          EIn (encProd (encPPTParam 2) encBits) := by
        unfold EIn encHandlerCall; fun_prop
      refine ((ComputableInPolyTime.const (unitPort.reply ())).prod
        ((computable_normalize_unary 2).comp hpair)).isPPTOn.isOraclePPTOn.congr
        fun x State oracle s => ?_
      rcases x with ⟨p, ⟨_, w⟩, sw⟩
      simp only [wordHandle, relayHybrid, iP, WordInterface.protocol, WordInterface.sum,
        WordInterface.net, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      rfl
    let branch : iP.Channel → PPTParam 2 × (iP.Channel × List Bool) × List Bool →
        FunctionOracleComp (WordInterface.net coinPartyPort).Channel (List Bool × List Bool) :=
      fun ch x => wordHandle relayHybrid (WordInterface.net coinPartyPort) iP
        (fun _ _ => unaryCodec) x.1 (ch, x.2.1.2) x.2.2
    refine (IsOraclePPTOn.finite_cases (branch := branch) htag ?_).congr
      fun x State oracle s => ?_
    · rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
      · exact hparty
      · exact hnet
    · rfl
  normalize := computable_normalize_unary 2
  growth _ _ := 1
  growth_poly := PolyBounded.const 1
  preserve p req s out hout := by
    let s' : ℕ := s
    rcases req with ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, w⟩
    · rw [relayHybrid_wordHandle_inl] at hout
      simp only [OracleComp.mem_supportWith_map_iff] at hout
      rcases hout with ⟨_, _, rfl⟩
      change (encUnary (Decoder.unary.decode (encUnary s') + 1)).length ≤ (encUnary s').length + 1
      rw [Decoder.unary.decode_enc s']
      simp only [encUnary_apply, List.length_replicate, le_refl]
    · simp only [wordHandle, relayHybrid, unaryCodec, WordInterface.protocol, WordInterface.sum,
        WordInterface.net, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure,
        OracleComp.support] at hout
      rcases OracleComp.mem_supportWith_map_iff.mp hout with ⟨y, hy, rfl⟩
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      change (encUnary (Decoder.unary.decode (encUnary s'))).length ≤ (encUnary s').length + 1
      rw [Decoder.unary.decode_enc s']
      exact Nat.le_add_right _ _

/-- `relayHybrid` is strict PPT (`HybridProtocol.IsPPT`). -/
theorem relayHybrid_isPPT : relayHybrid.IsPPT coinPartyPort unitPort coinPartyPort :=
  ⟨relayHybridCert⟩

/-- `relayHybrid` is `Machine.IsReplyBounded`, reusing `exists_polyBounded_reply_take`. -/
theorem relayHybrid_isReplyBounded :
    Machine.IsReplyBounded relayHybrid (WordInterface.net coinPartyPort)
      (WordInterface.protocol coinPartyPort unitPort) := by
  obtain ⟨bound, hpoly, hle⟩ :=
    (WordInterface.net coinPartyPort).exists_polyBounded_reply_take (n := 2)
  refine ⟨bound, hpoly, fun p q s x hx => ?_⟩
  let s' : ℕ := s
  rcases q with qp | ⟨⟩
  · change x ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net coinPartyPort)
      p.replyBound ((fun r => (r, s' + 1)) <$> ProbOracleComp.query qp)) at hx
    rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] at hx
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
    simp only [ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      OracleComp.mem_supportWith_map_iff, ProbOracleComp.supportWith_query, Set.mem_univ,
      true_and] at hy
    obtain ⟨w, ⟨a, rfl⟩, rfl⟩ := hy
    simpa only [WordInterface.protocol, WordInterface.sum, WordInterface.net] using hle p qp a
  · simp only [relayHybrid, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure,
      OracleComp.support] at hx
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    simp only [WordInterface.protocol, WordInterface.sum, WordInterface.net, unitPort,
      encUnit_apply, List.length_nil, Nat.zero_le]

/-- `hybridWrap` preserves `IsPPTFamily` for `relayHybrid`. -/
theorem relayHybrid_hybridWrap_isPPT :
    Machine.IsPPTFamily (fun κ C => hybridWrap (NQ := Unit) (NR := Unit) (relayHybrid κ C))
      (WordInterface.protocol coinPartyPort unitPort)
      (WordInterface.protocol coinPartyPort (WordPort.sum unitPort unitPort)) :=
  relayHybrid_isPPT.hybridWrap (nq := unitPort)

/-- `hybridWrap` preserves `Machine.IsReplyBounded` for `relayHybrid`. -/
theorem relayHybrid_hybridWrap_isReplyBounded :
    Machine.IsReplyBounded (fun κ C => hybridWrap (NQ := Unit) (NR := Unit) (relayHybrid κ C))
      (WordInterface.protocol coinPartyPort unitPort)
      (WordInterface.protocol coinPartyPort (WordPort.sum unitPort unitPort)) :=
  relayHybrid_isReplyBounded.hybridWrap (nq := unitPort)

/-- Environment for `compose relayHybrid windowProtocol` writing `(0, true)` and polling
`(1, false)`. -/
private def relayEnv :
    Environment 2 Bool (List Bool)
      (RoutedNetQ 2 Bool (Unit ⊕ RoutedNetQ 2 Bool Unit))
      (RoutedNetR (List Bool) (Unit ⊕ RoutedNetR (List Bool) Unit)) :=
  writePollEnv

/-- `relayEnv` is uniform strict oracle PPT (`Environment.IsPPT`). -/
theorem relayEnv_isPPT :
    relayEnv.IsPPT coinPartyPort
      (WordPort.sum coinPartyPort (WordPort.sum unitPort (WordPort.sum coinPartyPort unitPort))) :=
  writePollEnv_isPPT _

/-- Absorbing `relayHybrid` into `relayEnv` preserves `Environment.IsPPT`. -/
theorem relayEnv_absorbHybrid_isPPT :
    (absorbHybrid {1} relayHybrid relayEnv).IsPPT coinPartyPort
      (WordPort.sum coinPartyPort unitPort) :=
  relayEnv_isPPT.absorbHybrid (WordPort.computable_partyIndex coinInputPort)
    relayHybrid_isPPT relayHybrid_isReplyBounded {1}

/-- End-to-end execution of `compose relayHybrid windowProtocol` with `dummyAdversary` and
`relayEnv` is `IsPPT`, without `Machine.comp` closure. -/
theorem relayCompose_window_exec_isPPT :
    Cslib.Probability.IsPPT encBool (fun κ z =>
      exec (compose relayHybrid windowProtocol) (dummyAdversary 2 _ _) ∅ relayEnv κ z) :=
  (isPPT_exec (WordPort.computable_partyIndex coinInputPort) windowProtocol_isPPT
    windowProtocol_isReplyBounded (Adversary.isPPT_dummyAdversary 2 _)
    (Machine.isReplyBounded_id _)
    (relayEnv_isPPT.absorbHybrid (WordPort.computable_partyIndex coinInputPort)
      relayHybrid_isPPT relayHybrid_isReplyBounded ∅) ∅).congr
    fun κ z => by rw [exec_compose_dummy]

/-- Observable, `κ`-dependent output of `compose relayHybrid windowProtocol` against `relayEnv`:
party `0` writes `[true ^^ c]` through `relayHybrid` to `windowProtocol`, and party `1` polls
`take κ [true ^^ c]`. -/
theorem relayCompose_window_exec_eval (κ : ℕ) (z : List Bool) :
    ProbComp.eval
        (exec (compose relayHybrid windowProtocol) (dummyAdversary 2 _ _) ∅ relayEnv κ z) =
      PMF.pure (decide (0 < κ)) := by
  rw [exec_compose_dummy]
  have hlink : absorbHybrid ∅ relayHybrid relayEnv = windowEnv := by
    funext κ' z'
    simp only [absorbHybrid, Machine.link, routeCorrupt, hybridWrap, liftParty,
      relayEnv, writePollEnv, relayHybrid, windowEnv, ProbOracleComp.sample_pure, pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, StateT.run,
      Finset.notMem_empty, ↓reduceIte, OracleComp.interpret_bind,
      ProbOracleComp.interpret_query, OracleComp.interpret_pure, map_eq_bind_pure_comp,
      bind_assoc, Function.comp_apply]
  rw [hlink]
  exact windowExec_eval κ z

end CslibFrontierTests.Crypto.UCPPTExecution

/-!
## Tests for `MaliciousGMW.CircuitFamily.Simulator` and `CircuitFamily.SimPPT`

External `module`-mode witnesses for `maliciousGMWCircuitFamilySim` and its uniform strict-PPT
certificates across growing `κ`-indexed De Morgan circuit families (`κ = 1, 2, 3` and arbitrary
`κ : ℕ`), party counts `n = 0, 1, 2, 3`, zero-width circuits, wrong-length inputs, unreachable
oversized pre-states, and empty / partial / full static corruption sets:

1. Growing `n`-party bitwise-NOT family (`wIn κ = wOut κ = κ + 1`, `size = n * (κ + 1)`), growing
   2-party bitwise-AND family (`wIn κ = wOut κ = κ + 1`, `size = κ + 1`), and zero-width
   `Circuit.wiring` boundary family, with explicit `ComputableInPolyTime` code witnesses.
2. Concrete simulator component traces: `gmwFamilyExtractInput` (row-major indexing, exact length,
   default `false`, and `gmwFamilyExtractInput_eq_ofFn`), `gmwFamilyPollSubmitted` (status vs.
   non-status reply), `gmwFamilyFlushCorrupt`, `gmwFamilyCorruptOpenReply` (zero barrier, output-bit
   readout `(w - outBase) % wOut` including short-reply fallback and non-output fallback, unopened
   `aborted` vs. `none`), `maliciousGMWCircuitFamilySimHandle_inl` (wrong-length & valid-length
   outer-port queries normalizing an oversized unreachable `DenseAuthState`, and strict no-op on
   valid states), full-corruption `Finset.univ`, partial-corruption `{1}` (honest-party `0` ignored,
   abort propagation, `deliverOpen` flush/extraction/delivery), and `∅` (abort is a no-op).
3. Exact Hop 4 evaluations at `κ = 1, 2, 3` (and arbitrary `κ`): honest-run `PMF.pure true` after
   wrong-length probes via `eval_exec_maliciousGMWCircuitFamilySim_eq_typed`,
   `exec_maliciousGMWAuth_eq`, and `eval_exec_maliciousGMWAuthHonestEnv`; abort separation across
   `∅`, `{0}`, `{1}`, and `Finset.univ`; `eval_exec_compSim_maliciousGMWCircuitFamilySim_eq_typed`
   with a non-dummy stateful counter adversary; `absorbAdversary_maliciousGMWCircuitFamilySim`; and
   the `n = 0` boundary.
4. Uniform strict-PPT and bound instantiations: `DenseAuthState.computableInPolyTime_*`,
   `computableInPolyTime_gmwFamilyExtractInput`, `maliciousGMWCircuitFamilySim_boundedState`
   (including oversized unreachable states for arbitrary `κ` at `n = 2`, and `n = 0`),
   `polyBounded_maliciousGMWCircuitFamilySim_stateBound`,
   `maliciousGMWCircuitFamilySimCert_boundedState`, `length_reply_maliciousGMWCircuitFamilySim_le`,
   `maliciousGMWCircuitFamilySim_isReplyBounded` (including on a super-polynomial-`wOut` family with
   no `PolynomiallyBounded` hypothesis), `queriesSatisfy_maliciousGMWCircuitFamilySimHandle`,
   `isQueryBounded_maliciousGMWCircuitFamilySimHandle`, `maliciousGMWCircuitFamilySim_polyBounded`,
   `maliciousGMWCircuitFamilySim_isPPT`, unrestricted `isPPT_compSim_maliciousGMWCircuitFamilySim`
   for `n = 1, 2, 3` on `dummyAdversary`, a non-dummy stateful counter adversary (reusing
   `UCPPTWrappers.unaryCodec` and `isOraclePPTOn_forwardAndIncUnary`), and an arbitrary strict-PPT
   adversary, plus `IsEmpty (WordPort (Fin 0 × SFEInput (List Bool)) R)`.
-/
namespace CslibFrontierTests.Crypto.MaliciousGMWCircuitFamilySimTests

open Cslib Cslib.Circuits Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCPPTWrappers

/-! ### 1. Growing uniform circuit families and stateful counter adversary -/

private def simNotProg (m : ℕ) : (k : ℕ) → k ≤ m → Program Boolean.signature m k
  | 0, _ => .empty
  | k + 1, hk =>
    (simNotProg m k (Nat.le_of_succ_le hk)).gate ⟨.not, fun _ => .input ⟨k, hk⟩⟩

private theorem code_simNotProg (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (simNotProg m k hk).code = (List.range k).map fun j => (Boolean.Op.not, [j])
  | 0, _ => rfl
  | k + 1, hk => by
    rw [simNotProg, Program.code_gate, code_simNotProg m k (Nat.le_of_succ_le hk),
      List.range_succ, List.map_append, List.map_singleton]
    rfl

/-- Growing `n`-party bitwise-NOT family (`wIn κ = wOut κ = κ + 1`, `size = n * (κ + 1)`). -/
private def simNotFamily (n κ : ℕ) :
    Circuit Boolean.signature (n * (κ + 1)) (n * (κ + 1)) where
  size := n * (κ + 1)
  program := simNotProg (n * (κ + 1)) (n * (κ + 1)) le_rfl
  outputs u := .gate u

private def simAndProg (w : ℕ) : (k : ℕ) → k ≤ w → Program Boolean.signature (2 * w) k
  | 0, _ => .empty
  | k + 1, hk =>
    (simAndProg w k (Nat.le_of_succ_le hk)).gate
      ⟨.and, fun s => if s = 0 then .input ⟨k, by omega⟩ else .input ⟨w + k, by omega⟩⟩

private theorem code_simAndProg (w : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ w),
      (simAndProg w k hk).code = (List.range k).map fun j => (Boolean.Op.and, [j, w + j])
  | 0, _ => rfl
  | k + 1, hk => by
    rw [simAndProg, Program.code_gate, code_simAndProg w k (Nat.le_of_succ_le hk),
      List.range_succ, List.map_append, List.map_singleton]
    rfl

/-- Growing 2-party bitwise-AND family (`wIn κ = wOut κ = κ + 1`, `size = κ + 1`): both parties
receive the bitwise AND of their `(κ + 1)`-bit inputs. -/
private def simAndFamily (κ : ℕ) :
    Circuit Boolean.signature (2 * (κ + 1)) (2 * (κ + 1)) where
  size := κ + 1
  program := simAndProg (κ + 1) (κ + 1) le_rfl
  outputs u := .gate ⟨u.val % (κ + 1), Nat.mod_lt _ (Nat.succ_pos κ)⟩

/-- Zero-width `n`-party boundary circuit family (`wIn κ = wOut κ = 0`, `size = 0`). -/
private def simZeroFamily (n _ : ℕ) : Circuit Boolean.signature (n * 0) (n * 0) :=
  Circuit.wiring Boolean.signature _root_.id

/-- Exponential-output-width wiring family witnessing that `maliciousGMWCircuitFamilySim`'s global
reply bound needs no `PolynomiallyBounded wOut` hypothesis. -/
private def simExpOutFamily (κ : ℕ) : Circuit Boolean.signature (2 * 1) (2 * 2 ^ κ) :=
  Circuit.wiring Boolean.signature fun _ => ⟨0, by omega⟩

private theorem computable_succWidth :
    ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary :=
  ComputableInPolyTime.unary_add' .id' (.const 1)

private theorem computable_simNotFamily_code (n : ℕ) :
    ComputableInPolyTime (fun κ => (simNotFamily n κ).code) encUnary Boolean.encCode := by
  have hm := ComputableInPolyTime.unary_mul' (.const n) computable_succWidth
  have hgates : ComputableInPolyTime
      (fun κ : ℕ => (List.range (n * (κ + 1))).map fun j => (Boolean.Op.not, [j]))
      encUnary (encList Boolean.encGate) :=
    ComputableInPolyTime.listTabulate hm
      ((ComputableInPolyTime.const Boolean.Op.not).prod
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.unary_to_binary.comp (.snd _ _)) (.const [])))
  have houts : ComputableInPolyTime
      (fun κ : ℕ => (List.range (n * (κ + 1))).map fun u => n * (κ + 1) + u)
      encUnary (encList encNat) :=
    ComputableInPolyTime.listTabulate hm
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (hm.comp (.fst _ _)) (.snd _ _)))
  refine (hgates.prod houts).of_enc_eq fun κ => congrArg Boolean.encCode (Prod.ext ?_ ?_)
  · exact code_simNotProg (n * (κ + 1)) (n * (κ + 1)) le_rfl
  · refine List.ext_getElem (by simp [simNotFamily, Circuit.code]) fun u _ _ => ?_
    simp [simNotFamily, Circuit.code, Wire.toNat_gate]

private theorem computable_simAndFamily_code :
    ComputableInPolyTime (fun κ => (simAndFamily κ).code) encUnary Boolean.encCode := by
  have hw := computable_succWidth
  have hgates : ComputableInPolyTime
      (fun κ : ℕ => (List.range (κ + 1)).map fun j => (Boolean.Op.and, [j, κ + 1 + j]))
      encUnary (encList Boolean.encGate) :=
    ComputableInPolyTime.listTabulate hw
      ((ComputableInPolyTime.const Boolean.Op.and).prod
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.unary_to_binary.comp (.snd _ _))
          (ComputableInPolyTime.cons'
            (ComputableInPolyTime.unary_to_binary.comp
              (ComputableInPolyTime.unary_add' (hw.comp (.fst _ _)) (.snd _ _))) (.const []))))
  have hhalf : ComputableInPolyTime
      (fun κ : ℕ => (List.range (κ + 1)).map fun j => 2 * (κ + 1) + j)
      encUnary (encList encNat) :=
    ComputableInPolyTime.listTabulate hw
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (.const 2) (hw.comp (.fst _ _))) (.snd _ _)))
  refine (hgates.prod (ComputableInPolyTime.listAppend' hhalf hhalf)).of_enc_eq fun κ =>
    congrArg Boolean.encCode (Prod.ext (code_simAndProg (κ + 1) (κ + 1) le_rfl) ?_)
  refine List.ext_getElem (by simp [simAndFamily, Circuit.code, Nat.two_mul, Nat.add_assoc])
    fun u hu _ => ?_
  have hu' : u < 2 * (κ + 1) := by
    simpa only [simAndFamily, Circuit.code, List.length_ofFn] using hu
  simp only [simAndFamily, Circuit.code, List.getElem_ofFn, Wire.toNat_gate]
  by_cases hlt : u < κ + 1
  · rw [List.getElem_append_left (by simpa using hlt)]
    simp [Nat.mod_eq_of_lt hlt]
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hlt)]
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt), Nat.mod_eq_of_lt (by omega)]

private theorem computable_simZeroFamily_code (n : ℕ) :
    ComputableInPolyTime (fun κ => (simZeroFamily n κ).code) encUnary Boolean.encCode :=
  ComputableInPolyTime.const (simZeroFamily n 0).code

/-- Stateful non-dummy adversary forwarding every query on `Q`/`R` while incrementing a unary
activation counter (not `dummyAdversary`). -/
private def countForwardAdv (n : ℕ) (Q R : Type) : Adversary n Q R Q R :=
  fun _ _ =>
    { State := ℕ
      init := pure 0
      handle := fun q c => do
        let r ← ProbOracleComp.query (spec := netSpec Q R) q
        pure (r, c + 1) }

private theorem countForwardAdv_wordHandle_eq {n : ℕ} {Q R : Type} (port : WordPort Q R)
    (p : PPTParam n) (w sw : List Bool) :
    wordHandle (countForwardAdv n Q R) (WordInterface.net port) (WordInterface.net port)
        (fun _ _ => unaryCodec) p ((), w) sw =
      (fun r => (r, encUnary (Decoder.unary.decode sw + 1))) <$>
        (port.reply <$> ProbOracleComp.lowerWith (WordInterface.net port) p.replyBound
          (ProbOracleComp.query (spec := netSpec Q R) (port.queryDecoder.decode w))) := by
  simp only [wordHandle, countForwardAdv, unaryCodec, WordInterface.net, StateT.run,
    ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
  rfl

private theorem countForwardAdv_isPPT (n : ℕ) {Q R : Type} (port : WordPort Q R) :
    (countForwardAdv n Q R).IsPPT port port := by
  refine ⟨{
    codec := fun _ _ => unaryCodec
    init := by
      change IsPPTOn (encPPTParam n) encBits (fun _ => pure (encUnary 0))
      exact (ComputableInPolyTime.const (encUnary 0)).isPPTOn
    handle := by
      refine (isOraclePPTOn_forwardAndIncUnary (n := n)
          (chOut := (WordInterface.net port).Channel) (WordInterface.net port) ()).congr
        fun ⟨p, ⟨⟨⟩, w⟩, sw⟩ _ _ _ => ?_
      rw [countForwardAdv_wordHandle_eq]
      rfl
    normalize := computable_normalize_unary n
    growth := fun _ _ => 1
    growth_poly := PolyBounded.const 1
    preserve := fun p ⟨⟨⟩, w⟩ s result hr => by
      rw [countForwardAdv_wordHandle_eq] at hr
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      let s' : ℕ := s
      change (encUnary (Decoder.unary.decode (encUnary s') + 1)).length ≤ (encUnary s').length + 1
      rw [Decoder.unary.decode_enc s']
      simp only [encUnary_apply, List.length_replicate, le_refl]
  }⟩

/-! ### 2. Concrete simulator component and multi-size (`κ = 1, 2, 3`) trace tests -/

/-- Pure deterministic oracle runner recording issued ideal-network queries in execution order,
returning `none` if any private coin-sampling query were ever issued. -/
private def traceIdeal {n : ℕ} {α : Type}
    (reply : GMWCircuitFamilyIdealQ n → GMWCircuitFamilyIdealR n)
    (prog : ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n)) α) :
    Option (α × List (GMWCircuitFamilyIdealQ n)) :=
  ((OracleComp.interpret (m := StateT (List (GMWCircuitFamilyIdealQ n)) Option)
    (fun q => match q with
      | .inl _ => fun _ => none
      | .inr iq => fun rev => some (reply iq, iq :: rev)) prog).run []).map
    fun (a, rev) => (a, rev.reverse)

/-- `gmwFamilyExtractInput` reads row-major committed bits across `wIn = 0, 2, 3, 4` (corresponding
to `κ = 1, 2, 3` and zero-width), defaults uncommitted/out-of-range slots to `false`, and satisfies
`length_gmwFamilyExtractInput` and `gmwFamilyExtractInput_eq_ofFn`. -/
private example :
    let s : DenseAuthState 2 :=
      ((DenseAuthState.empty 10 true).stepInput 10 1 (.commitInput 3 1 true)).2
    let s' := (s.stepInput 10 1 (.commitInput 5 1 true)).2
    gmwFamilyExtractInput 3 s' 1 = [true, false, true] ∧
    gmwFamilyExtractInput 3 s' 0 = [false, false, false] ∧
    gmwFamilyExtractInput 0 s' 1 = [] ∧
    (gmwFamilyExtractInput 4 s' 1).length = 4 ∧
    gmwFamilyExtractInput 3 s' 1 =
      List.ofFn (fun k : Fin 3 =>
        ((s'.toBoundedAuthState 10).toAuthState.inputVal (gmwInputWire 2 3 1 k) 1).getD false) := by
  have hv : (((DenseAuthState.empty (n := 2) 10 true).stepInput 10 1
      (.commitInput 3 1 true)).2.stepInput 10 1 (.commitInput 5 1 true)).2.Valid 10 :=
    ((DenseAuthState.valid_empty 10 true).stepInput 1 _).stepInput 1 _
  exact ⟨by decide, by decide, by decide, length_gmwFamilyExtractInput 4 _ 1,
    gmwFamilyExtractInput_eq_ofFn 3 hv 1⟩

/-- `gmwFamilyPollSubmitted` extracts `st.submitted` on `.inr (.status st)` and defaults to all
`false` on `.inr .ack` or `.inl none`; `gmwFamilyFlushCorrupt` queries only corrupted parties in
`List.finRange n` order with exact-length extracted inputs. -/
private example :
    let st : SFEStatus 2 :=
      { submitted := ![true, false], delivered := ![false, false], aborted := false }
    let s := ((DenseAuthState.empty (n := 2) 8 true).stepInput 8 1 (.commitInput 2 1 true)).2
    (traceIdeal (fun _ => .inr (.status st)) (gmwFamilyPollSubmitted 2)).map (fun p => p.1 0) =
      some true ∧
    (traceIdeal (fun _ => .inr (.status st)) (gmwFamilyPollSubmitted 2)).map (fun p => p.1 1) =
      some false ∧
    (traceIdeal (fun _ => .inr .ack) (gmwFamilyPollSubmitted 2)).map (fun p => p.1 0) =
      some false ∧
    (traceIdeal (fun _ => .inl none) (gmwFamilyPollSubmitted 2)).map (fun p => p.1 0) =
      some false ∧
    traceIdeal (fun _ => .inl none) (gmwFamilyFlushCorrupt 2 ({1} : Finset (Fin 2)) s) =
      some ((), [.inl (1, .input [true, false])]) ∧
    traceIdeal (fun _ => .inl none) (gmwFamilyFlushCorrupt 2 (∅ : Finset (Fin 2)) s) =
      some ((), []) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `gmwFamilyCorruptOpenReply` trace at `κ = 1` (`wIn = wOut = 2`): zero barrier returns
`some (.opened false)` with zero queries; output wire reads `(w - outBase) % wOut` from
`.inl (some (.output y))`, defaults to `false` on a short reply, and falls back to `s.wires` on a
non-output reply; non-output opened wire reads `s.wires`; unopened wire returns `some .aborted` or
`none`. -/
private example :
    let code := (simAndFamily 1).code
    let M := gmwCodeCap 2 2 code
    let ob := gmwCodeOutBase 2 2 code
    let zb := gmwZeroBarrier 2 2
    let sOpen : DenseAuthState 2 :=
      { DenseAuthState.empty M true with
        wires := List.replicate M (some true)
        opened := List.replicate M (fun _ => true) }
    let sClosed := DenseAuthState.empty (n := 2) M true
    traceIdeal (fun _ => .inl none) (gmwFamilyCorruptOpenReply 2 code sOpen 1 zb) =
      some (some (.opened false), []) ∧
    traceIdeal (fun _ => .inl (some (.output [false, true])))
      (gmwFamilyCorruptOpenReply 2 code sOpen 1 (ob + 3)) =
      some (some (.opened true), [.inl (1, .query)]) ∧
    traceIdeal (fun _ => .inl (some (.output [true])))
      (gmwFamilyCorruptOpenReply 2 code sOpen 1 (ob + 1)) =
      some (some (.opened false), [.inl (1, .query)]) ∧
    traceIdeal (fun _ => .inl none)
      (gmwFamilyCorruptOpenReply 2 code sOpen 1 (ob + 1)) =
      some (some (.opened true), [.inl (1, .query)]) ∧
    traceIdeal (fun _ => .inl none) (gmwFamilyCorruptOpenReply 2 code sOpen 1 0) =
      some (some (.opened true), []) ∧
    traceIdeal (fun _ => .inl none) (gmwFamilyCorruptOpenReply 2 code sClosed 1 0) =
      some (none, []) ∧
    traceIdeal (fun _ => .inl none)
      (gmwFamilyCorruptOpenReply 2 code { sClosed with aborted := true } 1 0) =
      some (some .aborted, []) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Outer-port queries (wrong-length and valid-length) normalize an oversized unreachable
`DenseAuthState` to `Valid M` with zero oracle calls for arbitrary `κ : ℕ` at `n = 2`, and act as
a strict no-op on already-valid states. -/
private example (κ : ℕ) (Cset : Finset (Fin 2)) (payload : List Bool) :
    let w := fun k => k + 1
    let M := gmwCircuitFamilyCap 2 w w simAndFamily κ
    let bogus : DenseAuthState 2 :=
      { wires := List.replicate (M + 50) (some true)
        wireCmd := List.replicate (M + 50) (fun _ => some (.gate (.not (M + 999)))) }
    let sValid := DenseAuthState.empty (n := 2) M (decide Cset.Nonempty)
    (maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily κ Cset (.inl (1, .input payload))).run
        bogus = pure (.inl none, bogus.normalizeCap M) ∧
    (bogus.normalizeCap M).Valid M ∧
    (encDenseAuthState 2 (bogus.normalizeCap M)).length ≤ denseAuthStateBound 2 M ∧
    (maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily κ Cset (.inl (1, .input payload))).run
        sValid = pure (.inl none, sValid) := by
  intro w M bogus sValid
  have hrun := maliciousGMWCircuitFamilySimHandle_inl 2 w w simAndFamily κ Cset 1 (.input payload)
    bogus
  have hmem : (Sum.inl none, bogus.normalizeCap M) ∈ OracleComp.support
      ((maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily κ Cset
        (.inl (1, .input payload))).run bogus) := by
    rw [hrun]
    simp [OracleComp.support, M]
  exact ⟨hrun,
    (allOut_maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily κ Cset _ bogus _ hmem).1,
    maliciousGMWCircuitFamilySim_boundedState 2 w w simAndFamily κ Cset _ bogus hmem,
    maliciousGMWCircuitFamilySimHandle_inl_of_valid 2 w w simAndFamily κ Cset 1 (.input payload)
      (DenseAuthState.valid_empty M _)⟩

/-- Concrete handler traces at `κ = 1`: full-corruption `Finset.univ` steps locally with zero
ideal queries; partial-corruption `{1}` ignores honest-party `0`, propagates `.abort`, and on a
newly opened `deliverOpen` flushes party `1`'s extracted input and sends `.deliver 1`; `∅` treats
`.abort` as a non-aborting no-op (only polling status). -/
private example :
    let w := fun k => k + 1
    let M1 := gmwCodeCap 2 2 (simAndFamily 1).code
    let s0 := DenseAuthState.empty (n := 2) M1 true
    let stNone : GMWCircuitFamilyIdealR 2 :=
      .inr (.status
        { submitted := ![false, false], delivered := ![false, false], aborted := false })
    let sReady : DenseAuthState 2 :=
      { (s0.stepInput M1 1 (.commitInput 2 1 true)).2 with
        wires := List.replicate M1 (some false)
        openVote := List.replicate M1 (fun _ _ => true) }
    (traceIdeal (fun _ => stNone)
      ((maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily 1 Finset.univ
        (.inr (.inr (.inr .abort)))).run s0)).map (fun p => (p.1.2.aborted, p.2)) =
      some (true, []) ∧
    (traceIdeal (fun _ => stNone)
      ((maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily 1 {1}
        (.inr (.inr (.inl (0, .commitInput 0 0 true))))).run s0)).map Prod.snd =
      some [] ∧
    (traceIdeal (fun _ => stNone)
      ((maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily 1 {1}
        (.inr (.inr (.inr .abort)))).run s0)).map (fun p => (p.1.2.aborted, p.2)) =
      some (true, [.inr .query, .inr .abort]) ∧
    (traceIdeal (fun _ => stNone)
      ((maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily 1 ∅
        (.inr (.inr (.inr .abort)))).run (DenseAuthState.empty M1 false))).map
        (fun p => (p.1.2.aborted, p.2)) =
      some (false, [.inr .query]) ∧
    (traceIdeal (fun _ => stNone)
      ((maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily 1 {1}
        (.inr (.inr (.inr (.deliverOpen 0 1))))).run sReady)).map Prod.snd =
      some [.inr .query, .inl (1, .input [true, false]), .inr (.deliver 1)] := by
  have h1u : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have h0u : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
  have h1ne : ({1} : Finset (Fin 2)).Nonempty := ⟨1, Finset.mem_singleton_self 1⟩
  have h0n1 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  dsimp only [maliciousGMWCircuitFamilySimHandle, StateT.run]
  simp only [↓reduceIte, h1u, h0u, h1ne, h0n1, Finset.not_nonempty_empty,
    DenseAuthState.normalizeCap_eq, DenseAuthState.syncHonest_eq]
  exact ⟨by decide, rfl, rfl, rfl, rfl⟩

/-- Strictly growing wire capacities across `κ = 1, 2, 3` (non-degenerate growing-circuit check). -/
private example :
    let w := fun k => k + 1
    gmwCircuitFamilyCap 2 w w simAndFamily 1 < gmwCircuitFamilyCap 2 w w simAndFamily 2 ∧
    gmwCircuitFamilyCap 2 w w simAndFamily 2 < gmwCircuitFamilyCap 2 w w simAndFamily 3 := by
  simp only [gmwCircuitFamilyCap_eq_code]
  decide

/-! ### 3. Concrete Hop 4 execution bridges (`κ = 1, 2, 3`, abort separation, `compSim`) -/

private def simSfeOutputToBitString (w : ℕ) : SFEOutput (List Bool) → SFEOutput (BitString w)
  | .output v => .output (BitString.ofList w v)
  | .aborted => .aborted

/-- Wrap `maliciousGMWAuthHonestEnv` into a `List Bool` circuit-family environment preceded by a
wrong-length empty-input probe on both the honest party port and the routed adversary port. -/
private def simProbedHonestEnv (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (x : (κ : ℕ) → Fin n → BitString (wIn κ)) (target : Fin n) :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n) := fun κ z => do
  let _ ← queryParty target (.input [])
  let _ ← queryAdv (.inl (target, .input []))
  ProbOracleComp.simulate (fun q => match q with
    | .inl (i, xi) =>
      Option.map (simSfeOutputToBitString (wOut κ)) <$>
        ProbOracleComp.query (Sum.inl (i, sfeInputOfBitString xi))
    | .inr (.inl (i, xi)) =>
      Sum.map (Option.map (simSfeOutputToBitString (wOut κ))) _root_.id <$>
        ProbOracleComp.query (Sum.inr (.inl (i, sfeInputOfBitString xi)))
    | .inr (.inr cq) =>
      Sum.map (Option.map (simSfeOutputToBitString (wOut κ))) _root_.id <$>
        ProbOracleComp.query (Sum.inr (.inr cq)))
    (maliciousGMWAuthHonestEnv n (wIn κ) (wOut κ) (C κ) (x κ) target κ z)

private theorem eval_exec_sim_probedHonestEnv {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (x : (κ : ℕ) → Fin n → BitString (wIn κ)) (target : Fin n)
    (κ : ℕ) (hpos : wIn κ ≠ 0) (z : List Bool) :
    (exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (maliciousGMWCircuitFamilySim n wIn wOut C) ∅
        (simProbedHonestEnv n wIn wOut C x target) κ z).eval = PMF.pure true := by
  rw [eval_exec_maliciousGMWCircuitFamilySim_eq_typed, ← exec_maliciousGMWAuth_eq]
  have hin : ∀ xi : SFEInput (BitString (wIn κ)),
      sfeInputToBitString? (wIn κ) (sfeInputOfBitString xi) = some xi := fun xi => by
    cases xi <;> simp [sfeInputOfBitString, sfeInputToBitString?, BitString.ofList_ofFn]
  have hopt : ∀ o : Option (SFEOutput (BitString (wOut κ))),
      (o.map sfeOutputOfBitString).map (simSfeOutputToBitString (wOut κ)) = o := fun o => by
    rcases o with _ | (_ | _) <;>
      simp [sfeOutputOfBitString, simSfeOutputToBitString, BitString.ofList_ofFn]
  have hsum : ∀ r : GMWAuthRealR n (wOut κ),
      Sum.map (Option.map (simSfeOutputToBitString (wOut κ))) _root_.id
        (Sum.map (Option.map sfeOutputOfBitString) _root_.id r) = r := fun r => by
    cases r <;> simp [hopt]
  have henv : gmwToTypedRealEnv (wIn κ) (wOut κ) (simProbedHonestEnv n wIn wOut C x target) κ z =
      maliciousGMWAuthHonestEnv n (wIn κ) (wOut κ) (C κ) (x κ) target κ z := by
    have hnil : sfeInputToBitString? (wIn κ) (.input []) = none := by
      simp [sfeInputToBitString?, hpos.symm]
    dsimp only [gmwToTypedRealEnv, simProbedHonestEnv]
    simp only [ProbOracleComp.simulate_bind, queryParty, queryAdv, ProbOracleComp.simulate_query,
      hnil, pure_bind, ProbOracleComp.simulate_simulate]
    refine Eq.trans (congrArg (ProbOracleComp.simulate · _) (funext fun q => ?_))
      (ProbOracleComp.simulate_query_self _)
    rcases q with ⟨_, _⟩ | (⟨_, _⟩ | _) <;>
      simp [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, hin, Functor.map_map,
        hopt, hsum]
  rw [exec_dummyAdversary, henv, ← exec_dummyAdversary]
  exact eval_exec_maliciousGMWAuthHonestEnv n (wIn κ) (wOut κ) (C κ) (x κ) target κ z

/-- Concrete Hop 4 multi-size evaluations at `κ = 1, 2, 3` on `simAndFamily` (2-party) and
`simNotFamily 3` (3-party), returning `PMF.pure true` after wrong-length probes. -/
private example (z : List Bool) :
    let w := fun k => k + 1
    let x2 : (κ : ℕ) → Fin 2 → BitString (κ + 1) := fun _ i j => i.val == 0 || j.val % 2 == 1
    let x3 : (κ : ℕ) → Fin 3 → BitString (κ + 1) := fun _ i j => (i.val + j.val) % 2 == 0
    (∀ κ ∈ ([1, 2, 3] : List ℕ),
      (exec (fsfeCircuitFamily 2 w w simAndFamily).toProtocol
        (maliciousGMWCircuitFamilySim 2 w w simAndFamily) ∅
        (simProbedHonestEnv 2 w w simAndFamily x2 0) κ z).eval = PMF.pure true) ∧
    (∀ κ ∈ ([1, 2, 3] : List ℕ),
      (exec (fsfeCircuitFamily 3 w w (simNotFamily 3)).toProtocol
        (maliciousGMWCircuitFamilySim 3 w w (simNotFamily 3)) ∅
        (simProbedHonestEnv 3 w w (simNotFamily 3) x3 2) κ z).eval = PMF.pure true) :=
  ⟨fun κ _ => eval_exec_sim_probedHonestEnv _ _ _ _ 0 κ (Nat.succ_ne_zero κ) z,
   fun κ _ => eval_exec_sim_probedHonestEnv _ _ _ _ 2 κ (Nat.succ_ne_zero κ) z⟩

private def simAbortEnv (target : Fin 2) (expected : Option (SFEOutput (List Bool))) :
    Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWCircuitFamilyRealQ 2) (GMWCircuitFamilyRealR 2) := fun _ _ => do
  let _ ← queryAdv (.inl (0, .input []))
  let _ ← queryAdv (.inr (.inr (.inr .abort)))
  let out ← queryParty target .query
  return decide (out = expected)

/-- `compSim` Hop 4 with `countForwardAdv`, direct `absorbAdversary_maliciousGMWCircuitFamilySim`,
and `n = 0` boundary checks. -/
private example (κ : ℕ) (z : List Bool) :
    let w := fun k => k + 1
    let A := countForwardAdv 2 (GMWCircuitFamilyRealQ 2) (GMWCircuitFamilyRealR 2)
    let S := maliciousGMWCircuitFamilySim 2 w w simAndFamily
    let Z := simAbortEnv 1 (some .aborted)
    (exec (fsfeCircuitFamily 2 w w simAndFamily).toProtocol (compSim S A) {0} Z κ z).eval =
      (exec (fsfe (Cslib.Crypto.Protocols.MPC.circuitFunctionality
          2 (w κ) (w κ) (simAndFamily κ))).toProtocol
        (compSim (maliciousGMWAuthSim 2 (w κ) (w κ) (simAndFamily κ))
          (gmwToTypedAdv 2 (w κ) (w κ) A))
        {0} (sfePartyToTypedEnv (w κ) (w κ) Z) κ z).eval ∧
    absorbAdversary {1} (maliciousGMWAuthSim 2 (w κ) (w κ) (simAndFamily κ))
        (gmwToTypedRealEnv (w κ) (w κ) Z) κ z =
      sfeToTypedEnv (w κ) (w κ) (absorbAdversary {1} S Z) κ z ∧
    (exec (fsfeCircuitFamily 0 w w (simNotFamily 0)).toProtocol
        (maliciousGMWCircuitFamilySim 0 w w (simNotFamily 0)) ∅
        (fun _ _ => pure true) κ z).eval =
      (exec (fsfe (Cslib.Crypto.Protocols.MPC.circuitFunctionality
          0 (w κ) (w κ) (simNotFamily 0 κ))).toProtocol
        (maliciousGMWAuthSim 0 (w κ) (w κ) (simNotFamily 0 κ)) ∅
        (gmwToTypedRealEnv (w κ) (w κ) (fun _ _ => pure true)) κ z).eval :=
  ⟨eval_exec_compSim_maliciousGMWCircuitFamilySim_eq_typed 2 _ _ simAndFamily _ {0} _ κ z,
   absorbAdversary_maliciousGMWCircuitFamilySim 2 _ _ simAndFamily {1} _ κ z,
   eval_exec_maliciousGMWCircuitFamilySim_eq_typed 0 _ _ (simNotFamily 0) ∅ _ κ z⟩

private theorem eval_exec_simAbortEnv (Cset : Finset (Fin 2)) (target : Fin 2) (κ : ℕ)
    (z : List Bool) :
    let w := fun k => k + 1
    let expected : Option (SFEOutput (List Bool)) :=
      if target ∈ Cset then none else if Cset.Nonempty then some .aborted else none
    (exec (fsfeCircuitFamily 2 w w simAndFamily).toProtocol
        (maliciousGMWCircuitFamilySim 2 w w simAndFamily) Cset
        (simAbortEnv target expected) κ z).eval = PMF.pure true := by
  intro w expected
  rw [eval_exec_maliciousGMWCircuitFamilySim_eq_typed, ← exec_maliciousGMWAuth_eq,
    exec_dummyAdversary]
  let a₀ : AuthGMWState 2 :=
    { cap := gmwCapVal 2 (w κ) (w κ) (simAndFamily κ), canAbort := decide Cset.Nonempty }
  let a₁ : AuthGMWState 2 := (a₀.onBackdoor .abort).2
  have ha₁ : a₁ = { a₀ with aborted := decide Cset.Nonempty } := by
    dsimp only [a₁, a₀, AuthGMWState.onBackdoor]
    cases decide Cset.Nonempty <;> simp
  have hbad : ([] : List Bool).length ≠ κ + 1 := by simp
  have hab := gmwRealMachine_handle_inr_inr_inr_inr (simAndFamily κ) κ Cset .abort
    (fun _ => false) a₀
  have hq : ((gmwRealMachine 2 (κ + 1) (κ + 1) (simAndFamily κ) κ Cset).handle
        (.inl (target, .query))).run (gmwRealState (simAndFamily κ) κ Cset (fun _ => false) a₁) =
      pure (if target ∈ Cset then none else if Cset.Nonempty then some .aborted else none,
        gmwRealState (simAndFamily κ) κ Cset (fun _ => false) a₁) := by
    by_cases ht : target ∈ Cset
    · rw [ite_eq_left ht]
      exact gmwRealMachine_handle_inl_mem (simAndFamily κ) κ Cset ht .query (fun _ => false) a₁
    · rw [ite_eq_right ht, gmwRealMachine_handle_inl_notMem_query (simAndFamily κ) κ Cset ht _ a₁
        (by simp [ha₁, a₀, w]) (fun _ _ h => by simp [ha₁, a₀] at h),
        gmwDecodedOpenOut_of_not_all fun h => by
          have := h (gmwZeroBarrier 2 (κ + 1)) (mem_gmwPartyOpenWires_iff.mpr (.inl rfl))
          simp [ha₁, a₀] at this]
      simp [ha₁]
  dsimp only [a₁] at hq
  dsimp only [Machine.run, Machine.link, gmwToTypedRealEnv, simAbortEnv, queryAdv, queryParty, w]
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, sfeInputToBitString?, hbad, ↓reduceIte, pure_bind,
    show (corruptRouter Cset
        (maliciousGMWAuthProtocol 2 (κ + 1) (κ + 1) (simAndFamily κ) κ Cset)).init =
      pure (gmwRealState (simAndFamily κ) κ Cset (fun _ => false) a₀) from
      gmwRealMachine_init (simAndFamily κ) κ Cset,
    ProbOracleComp.sample_pure, Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query,
    Machine.runFrom_pure, hab, map_pure, Prod.map_apply, id_eq, hq]
  have hdec : decide (Option.map (@sfeOutputOfBitString (κ + 1))
      (if target ∈ Cset then none else if Cset.Nonempty then some .aborted else none) =
      expected) = true := by
    dsimp only [expected]
    by_cases ht : target ∈ Cset <;> by_cases hne : Cset.Nonempty <;>
      simp [ht, hne, sfeOutputOfBitString]
  change (Machine.closeProgram (pure _)).eval = PMF.pure true
  rw [hdec]
  simp

/-- Abort separation across `∅`, `{0}`, `{1}`, and `Finset.univ` for every `κ : ℕ` in the ideal
world with `maliciousGMWCircuitFamilySim`. -/
private example (κ : ℕ) (z : List Bool) :
    let w := fun k => k + 1
    let run (Cset : Finset (Fin 2)) (t : Fin 2) (e : Option (SFEOutput (List Bool))) :=
      (exec (fsfeCircuitFamily 2 w w simAndFamily).toProtocol
        (maliciousGMWCircuitFamilySim 2 w w simAndFamily) Cset (simAbortEnv t e) κ z).eval
    run ∅ 1 none = PMF.pure true ∧
    run {0} 1 (some .aborted) = PMF.pure true ∧
    run {1} 0 (some .aborted) = PMF.pure true ∧
    run {1} 1 none = PMF.pure true ∧
    run Finset.univ 1 none = PMF.pure true :=
  ⟨by simpa using eval_exec_simAbortEnv ∅ 1 κ z,
   by simpa using eval_exec_simAbortEnv {0} 1 κ z,
   by simpa using eval_exec_simAbortEnv {1} 0 κ z,
   by simpa using eval_exec_simAbortEnv {1} 1 κ z,
   by simpa using eval_exec_simAbortEnv Finset.univ 1 κ z⟩

/-! ### 4. Uniform `IsPPT`, `boundedState`, `IsReplyBounded`, and unrestricted `compSim` -/

/-- `Adversary.IsPPT`, global `Machine.IsReplyBounded` (including exponential `wOut`),
`PolyBounded`, and unrestricted `isPPT_compSim` for `n = 1, 2, 3`, zero-width, `dummyAdversary`
(at `n = 2`), and non-dummy stateful `countForwardAdv` (at `n = 1, 2, 3`). -/
private example :
    let w := fun k => k + 1
    let z0 := fun _ : ℕ => 0
    (maliciousGMWCircuitFamilySim 1 w w (simNotFamily 1)).IsPPT
      (sfeFamilyIdealNetPort 1) (gmwCircuitFamilyRealNetPort 1) ∧
    (maliciousGMWCircuitFamilySim 2 w w simAndFamily).IsPPT
      (sfeFamilyIdealNetPort 2) (gmwCircuitFamilyRealNetPort 2) ∧
    (maliciousGMWCircuitFamilySim 3 w w (simNotFamily 3)).IsPPT
      (sfeFamilyIdealNetPort 3) (gmwCircuitFamilyRealNetPort 3) ∧
    (maliciousGMWCircuitFamilySim 2 z0 z0 (simZeroFamily 2)).IsPPT
      (sfeFamilyIdealNetPort 2) (gmwCircuitFamilyRealNetPort 2) ∧
    Machine.IsReplyBounded (maliciousGMWCircuitFamilySim 2 (fun _ => 1) (fun κ => 2 ^ κ)
        simExpOutFamily)
      (WordInterface.net (sfeFamilyIdealNetPort 2))
      (WordInterface.net (gmwCircuitFamilyRealNetPort 2)) ∧
    (maliciousGMWCircuitFamilySim 2 w w simAndFamily).PolyBounded (Polynomial.C 4) ∧
    (compSim (maliciousGMWCircuitFamilySim 2 w w simAndFamily)
        (dummyAdversary 2 _ _)).IsPPT
      (sfeFamilyIdealNetPort 2) (gmwCircuitFamilyRealNetPort 2) ∧
    (compSim (maliciousGMWCircuitFamilySim 1 w w (simNotFamily 1))
        (countForwardAdv 1 _ _)).IsPPT
      (sfeFamilyIdealNetPort 1) (gmwCircuitFamilyRealNetPort 1) ∧
    (compSim (maliciousGMWCircuitFamilySim 2 w w simAndFamily)
        (countForwardAdv 2 _ _)).IsPPT
      (sfeFamilyIdealNetPort 2) (gmwCircuitFamilyRealNetPort 2) ∧
    (compSim (maliciousGMWCircuitFamilySim 3 w w (simNotFamily 3))
        (countForwardAdv 3 _ _)).IsPPT
      (sfeFamilyIdealNetPort 3) (gmwCircuitFamilyRealNetPort 3) :=
  ⟨maliciousGMWCircuitFamilySim_isPPT 1 (simNotFamily 1) computable_succWidth
      (computable_simNotFamily_code 1),
   maliciousGMWCircuitFamilySim_isPPT 2 simAndFamily computable_succWidth
      computable_simAndFamily_code,
   maliciousGMWCircuitFamilySim_isPPT 3 (simNotFamily 3) computable_succWidth
      (computable_simNotFamily_code 3),
   maliciousGMWCircuitFamilySim_isPPT 2 (simZeroFamily 2) (.const 0)
      (computable_simZeroFamily_code 2),
   maliciousGMWCircuitFamilySim_isReplyBounded 2 _ _ simExpOutFamily,
   maliciousGMWCircuitFamilySim_polyBounded 2 _ _ simAndFamily,
   isPPT_compSim_maliciousGMWCircuitFamilySim 2 simAndFamily computable_succWidth
      computable_simAndFamily_code _ (Adversary.isPPT_dummyAdversary 2 _),
   isPPT_compSim_maliciousGMWCircuitFamilySim 1 (simNotFamily 1) computable_succWidth
      (computable_simNotFamily_code 1) _ (countForwardAdv_isPPT 1 _),
   isPPT_compSim_maliciousGMWCircuitFamilySim 2 simAndFamily computable_succWidth
      computable_simAndFamily_code _ (countForwardAdv_isPPT 2 _),
   isPPT_compSim_maliciousGMWCircuitFamilySim 3 (simNotFamily 3) computable_succWidth
      (computable_simNotFamily_code 3) _ (countForwardAdv_isPPT 3 _)⟩

/-- Direct checks for `maliciousGMWCircuitFamilySimCert_boundedState`,
`polyBounded_maliciousGMWCircuitFamilySim_stateBound`,
`length_reply_maliciousGMWCircuitFamilySim_le`, `queriesSatisfy`, `isQueryBounded`, and `n = 0`
`boundedState` and `WordPort` emptiness. -/
private example (p : PPTParam 2) (q : GMWCircuitFamilyRealQ 2) (s : DenseAuthState 2)
    (s0 : DenseAuthState 0) (q0 : GMWCircuitFamilyRealQ 0) :
    let w := fun k => k + 1
    let cert := maliciousGMWCircuitFamilySimCert 2 simAndFamily computable_succWidth
      computable_simAndFamily_code
    PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      (fun p => denseAuthStateBound 2 (gmwCircuitFamilyCap 2 w w simAndFamily p.secParam)) ∧
    (∀ y ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.net (sfeFamilyIdealNetPort 2)) p.replyBound
          (((maliciousGMWCircuitFamilySim 2 w w simAndFamily p.secParam p.corrupted).handle q).run
            s)),
      ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
        denseAuthStateBound 2 (gmwCircuitFamilyCap 2 w w simAndFamily p.secParam)) ∧
    (∀ y ∈ OracleComp.support
        ((maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily p.secParam p.corrupted q).run s),
      ((gmwCircuitFamilyRealNetPort 2).reply y.1).length ≤ 20) ∧
    (∀ y ∈ OracleComp.support
        ((maliciousGMWCircuitFamilySimHandle 0 w w (simNotFamily 0) p.secParam ∅ q0).run s0),
      (encDenseAuthState 0 y.2).length ≤
        denseAuthStateBound 0 (gmwCircuitFamilyCap 0 w w (simNotFamily 0) p.secParam)) ∧
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
      ((maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily p.secParam p.corrupted q).run s) ∧
    OracleComp.IsQueryBounded
      ((maliciousGMWCircuitFamilySimHandle 2 w w simAndFamily p.secParam p.corrupted q).run s) 4 ∧
    (∀ R : Type, IsEmpty (WordPort (Fin 0 × SFEInput (List Bool)) R)) :=
  ⟨polyBounded_maliciousGMWCircuitFamilySim_stateBound 2 simAndFamily
      (computableInPolyTime_gmwCircuitFamilyCap_unary 2 computable_succWidth
        computable_simAndFamily_code).polynomiallyBounded,
   fun _ hy => maliciousGMWCircuitFamilySimCert_boundedState 2 simAndFamily computable_succWidth
      computable_simAndFamily_code p q s hy,
   fun _ hy => length_reply_maliciousGMWCircuitFamilySim_le 2 _ _ simAndFamily p.secParam
      p.corrupted q s hy,
   fun _ hy => maliciousGMWCircuitFamilySim_boundedState 0 _ _ (simNotFamily 0) p.secParam ∅ q0 s0
      hy,
   queriesSatisfy_maliciousGMWCircuitFamilySimHandle 2 _ _ simAndFamily p.secParam p.corrupted q s,
   isQueryBounded_maliciousGMWCircuitFamilySimHandle 2 _ _ simAndFamily p.secParam p.corrupted q s,
   fun _ => ⟨fun wp => (wp.queryDecoder.decode []).1.elim0⟩⟩

/-- Direct checks for the `DenseAuthState` and `gmwFamilyExtractInput` polynomial-time certificates
(including `n = 0` for `evalWireOp` and `syncHonest`, exponential binary-encoded `wIn κ = 2 ^ κ` for
`syncHonest` at `n = 2`, and `polyBounded_maliciousGMWCircuitFamilySim_stateBound` under a pure
`PolynomiallyBounded` capacity premise with no computability hypothesis, including an arbitrary
non-uniform `b : ℕ → Bool` growing wiring family). -/
private example (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap n wIn wOut C)) (b : ℕ → Bool) :
    let w := fun κ : ℕ => κ + 1
    let Cnonunif : (κ : ℕ) → Circuit Boolean.signature (2 * w κ) (2 * w κ) := fun κ =>
      Circuit.wiring Boolean.signature fun u =>
        if b κ then u else ⟨0, Nat.mul_pos (by decide) (Nat.succ_pos κ)⟩
    ComputableInPolyTime
      (fun s : DenseAuthState 0 => s.evalWireOp 0 (.gate (.const true)))
      (encDenseAuthState 0) (encSilentOption encBool) ∧
    ComputableInPolyTime
      (fun s : DenseAuthState 2 => s.stepInput 8 0 (.queryWire 0))
      (encDenseAuthState 2) (encProd (authGMWPartyPort 2).reply (encDenseAuthState 2)) ∧
    ComputableInPolyTime
      (fun s : DenseAuthState 2 => s.stepBackdoor 8 .abort)
      (encDenseAuthState 2) (encProd (authGMWBackPort 2).reply (encDenseAuthState 2)) ∧
    ComputableInPolyTime
      (fun s : DenseAuthState 0 => s.syncHonest 2 0 [] Fin.elim0 ∅ Fin.elim0)
      (encDenseAuthState 0) (encDenseAuthState 0) ∧
    ComputableInPolyTime
      (fun p : ℕ × DenseAuthState 2 =>
        p.2.syncHonest (p.1 + 1) (2 ^ p.1) [] (fun _ => []) {1} (fun _ => true))
      (encProd encUnary (encDenseAuthState 2)) (encDenseAuthState 2) ∧
    PolyBounded (fun p : PPTParam n => (encPPTParam n p).length)
      (fun p => denseAuthStateBound n (gmwCircuitFamilyCap n wIn wOut C p.secParam)) ∧
    PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      (fun p => denseAuthStateBound 2 (gmwCircuitFamilyCap 2 w w Cnonunif p.secParam)) ∧
    ComputableInPolyTime
      (fun s : DenseAuthState 2 => gmwFamilyExtractInput 3 s 1)
      (encDenseAuthState 2) encBits :=
  ⟨DenseAuthState.computableInPolyTime_evalWireOp 0 .id' (.const 0) (.const _),
   DenseAuthState.computableInPolyTime_stepInput 2 (.const 8) (.const 0) (.const _) .id',
   DenseAuthState.computableInPolyTime_stepBackdoor 2 (.const 8) (.const _) .id',
   DenseAuthState.computableInPolyTime_syncHonest 0 (.const 2) (.const 0) (.const [])
      (.const Fin.elim0) (.const ∅) (.const Fin.elim0) .id',
   DenseAuthState.computableInPolyTime_syncHonest 2
      (computable_succWidth.comp (.fst _ _))
      (ComputableInPolyTime.binary_two_pow.comp (.fst _ _))
      (.const []) (.const fun _ => []) (.const {1}) (.const fun _ => true) (.snd _ _),
   polyBounded_maliciousGMWCircuitFamilySim_stateBound n C hcap,
   polyBounded_maliciousGMWCircuitFamilySim_stateBound 2 _
      (polynomiallyBounded_iff_le.mpr ⟨8, 1, fun κ => by
        simp only [gmwCircuitFamilyCap_eq_code, gmwCodeCap, gmwCodeOutBase, gmwGateBase,
          Circuit.code, Circuit.wiring, Program.code, List.length_nil, List.length_ofFn, pow_one]
        omega⟩),
   computableInPolyTime_gmwFamilyExtractInput 2 (.const 3) .id' (.const 1)⟩

end CslibFrontierTests.Crypto.MaliciousGMWCircuitFamilySimTests
