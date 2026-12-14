/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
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
