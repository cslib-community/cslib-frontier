/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Protocols.UC.Execution
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Crypto.Protocols.UC.PPT.Execution
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontierTests.Crypto.UCPPT
import CslibFrontierTests.Crypto.UCPPTLink
import Mathlib.Tactic.NormNum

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
    ProbOracleComp.runWith emptyWordOracle
        (ProbOracleComp.lowerWith WordInterface.empty 0
          (((corruptRouter ({1} : Finset (Fin 2)) (coinStore.toProtocol κ {1})).handle
            (Sum.inr (.inl ((1 : Fin 2), b)))).run s)) () =
      PMF.pure (((Sum.inl (some s) : RoutedNetR (List Bool) Unit), s), ()) := by
  rw [(coinStore_corruptRouter_branches κ b).2.1]
  let s' : coinStore.State := s
  have hev : ((coinStore.onInput (1 : Fin 2) b).run s').eval =
      PMF.pure ((some s : Option (List Bool)), s') :=
    coinStore_onInput_one_eval b s
  change ProbOracleComp.runWith emptyWordOracle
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
        WordOracleComp (WordInterface.net coinPartyPort).Channel (List Bool × List Bool) :=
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
## Concrete budget and statistical-closeness checks for `UC.ExecutionConcrete`

Compact boundary, tightness, simulation, and `< 1` sharpness witnesses for
`CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete`. All helpers are `private` and all top-level
checks are anonymous `example`s (`0` new user exports).
-/
section ConcreteExecutionTests

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

private noncomputable def flip4Coin : ProbComp Bool := do
  let x ← ProbComp.unifFin 3
  pure (decide (x.val = 0))

private theorem ennreal_inv_four : (4 : ℝ≥0∞)⁻¹ = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  rw [show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) from rfl, ← ENNReal.coe_inv (by norm_num)]
  congr 1
  norm_num

private theorem flip4Coin_eval_true : flip4Coin.eval true = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  dsimp only [flip4Coin]
  rw [ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.bind_apply]
  simp only [ProbComp.eval_pure, PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [tsum_fintype, Fin.sum_univ_four]
  have h10 : (true = decide ((1 : Fin 4).val = 0)) = False := by decide
  have h20 : (true = decide ((2 : Fin 4).val = 0)) = False := by decide
  have h30 : (true = decide ((3 : Fin 4).val = 0)) = False := by decide
  simp only [Fin.val_zero, decide_true, h10, h20, h30, ↓reduceIte, mul_one, mul_zero, add_zero]
  exact ennreal_inv_four

private theorem flip4Coin_eval_false : flip4Coin.eval false = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have hsum := flip4Coin.eval.tsum_coe
  rw [tsum_bool, flip4Coin_eval_true] at hsum
  have hsub := ENNReal.eq_sub_of_add_eq (by simp) hsum
  rw [hsub, show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) from rfl, ← ENNReal.coe_sub]
  congr 1
  exact NNReal.coe_inj.mp (by
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num)

private theorem flip4Coin_closeTo_pure_false :
    CloseTo (PMF.pure false) flip4Coin.eval ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  refine CloseTo.symm ((CloseTo.of_le_off_event ({true} : Set Bool) fun b hb => ?_).mono ?_)
  · cases b
    · rw [flip4Coin_eval_false, PMF.pure_apply, show (false = false) = True by decide, ite_true,
        show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) from rfl, ENNReal.coe_le_coe]
      exact NNReal.coe_le_coe.mp (by norm_num)
    · exact False.elim (hb rfl)
  · rw [PMF.toOuterMeasure_apply, tsum_bool]
    simp only [Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)),
      Set.indicator_of_mem (by decide : true ∈ ({true} : Set Bool)), zero_add]
    exact flip4Coin_eval_true.le

private theorem probComp_eval_true_zero_or_one {p : ProbComp Bool}
    (h : OracleComp.IsQueryBounded p 0) : p.eval true = 0 ∨ p.eval true = 1 := by
  cases h with
  | pure b _ =>
    rw [ProbComp.eval_pure, PMF.pure_apply]
    cases b <;> simp

private theorem exec_eval_of_pure_init
    (π : Protocol 2 Unit Bool Unit Bool) (A : ExecAdversary 2 Unit Bool Unit Bool Unit Bool)
    (C : Finset (Fin 2)) (Z : Environment 2 Unit Bool Unit Bool) (κ : ℕ) (z : List Bool)
    (s₀ : (execMachine π A κ C).State) {sP : (π κ C).State} {sA : (A κ C).State}
    (hs₀ : s₀ = (sA, sP)) (hPi : (π κ C).init = pure sP) (hAi : (A κ C).init = pure sA) :
    (exec π A C Z κ z).eval =
      (ProbOracleComp.runWith
        (fun q t => Machine.closeEval (((execMachine π A κ C).handle q).run t))
        (Z κ z) s₀).map Prod.fst := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have hinit : (execMachine π A κ C).init.eval = PMF.pure s₀ := by
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter]
    rw [hPi, hAi, hs₀]
    uc_norm
  rw [hinit, PMF.pure_bind, Machine.closeEval_runFrom]

private theorem closeEval_handle_inl_of_pure
    (π : Protocol 2 Unit Bool Unit Bool) (A : ExecAdversary 2 Unit Bool Unit Bool Unit Bool)
    (κ : ℕ) (C : Finset (Fin 2)) {i : Fin 2} (hi : i ∉ C) (x : Unit)
    (s : (execMachine π A κ C).State) {o : Option Bool} {sP' : (π κ C).State}
    (hp : ((π κ C).handle (.inl (i, x))).run s.2 = pure (o, sP')) :
    Machine.closeEval (((execMachine π A κ C).handle (.inl (i, x))).run s) =
      PMF.pure (o, (s.1, sP')) := by
  rw [execMachine_handle_inl_of_notMem π A κ C hi, hp]
  uc_norm

private def zeroProto : Protocol 2 Unit Bool Unit Bool :=
  fun _ _ =>
    { State := Unit, init := pure ()
      handle
        | .inl (_, _) => fun () => pure (some false, ())
        | .inr () => fun () => pure (false, ()) }

private noncomputable def flipProto : Protocol 2 Unit Bool Unit Bool :=
  fun _ _ =>
    { State := Unit, init := pure ()
      handle
        | .inl (i, _) => fun () =>
          if i = 0 then do
            let b ← ProbOracleComp.sample flip4Coin
            return (some b, ())
          else pure (some false, ())
        | .inr () => fun () => pure (false, ()) }

private def oneProto : Protocol 2 Unit Bool Unit Bool :=
  fun _ _ =>
    { State := Unit, init := pure ()
      handle
        | .inl (i, _) => fun () => pure (some (decide (i = 0)), ())
        | .inr () => fun () => pure (false, ()) }

private theorem flipProto_isBounded (κ : ℕ) (C : Finset (Fin 2)) : (flipProto κ C).IsBounded 1 := by
  refine ⟨(OracleComp.IsCostBounded.pure () 0).mono (Nat.zero_le 1), fun q () => ?_⟩
  rcases q with ⟨i, _⟩ | ⟨⟩
  · by_cases hi : i = 0
    · simp only [flipProto, hi, ↓reduceIte, flip4Coin]
      exact ((OracleComp.IsCostBounded.query (Sum.inl 3)).bind fun _ =>
        .pure _ 0).mono (by simp)
    · simp only [flipProto, hi, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)

private def idleAdv : ExecAdversary 2 Unit Bool Unit Bool Unit Bool :=
  fun _ _ => { State := Unit, init := pure (), handle := fun () () => pure (false, ()) }

private noncomputable def probeParty0Adv : ExecAdversary 2 Unit Bool Unit Bool Unit Bool :=
  fun _ _ =>
    { State := Unit, init := pure ()
      handle := fun () () => do
        let r ← queryNet (NetR := RoutedNetR Bool Bool) (Sum.inl (0, ()))
        return (match r with | .inl (some b) => b | _ => false, ()) }

private theorem probeParty0Adv_bounds (κ : ℕ) (C : Finset (Fin 2)) :
    (probeParty0Adv κ C).IsBounded 1 ∧
      ∀ a sA, ProbOracleComp.IsQueryBounded (((probeParty0Adv κ C).handle a).run sA) 1 := by
  refine ⟨⟨(OracleComp.IsCostBounded.pure () 0).mono (Nat.zero_le 1), fun () () => ?_⟩,
    fun () () => ?_⟩ <;>
  · dsimp only [probeParty0Adv, queryNet, ProbOracleComp.query]
    exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun _ =>
      .pure _ 0).mono (by simp)

private noncomputable def privateCoinEnv : Environment 2 Unit Bool Unit Bool := fun _ _ => do
  let u ← ProbOracleComp.sample (ProbComp.unifFin 1)
  pure (decide (u.val = 0))

private noncomputable def party0Env : Environment 2 Unit Bool Unit Bool := fun _ _ => do
  let r ← queryParty (0 : Fin 2) ()
  return r.getD false

private noncomputable def oneAdvEnv : Environment 2 Unit Bool Unit Bool := fun _ _ => queryAdv ()

private theorem privateCoinEnv_bounds (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (privateCoinEnv κ z) 1 ∧
      ProbOracleComp.IsQueryBounded (privateCoinEnv κ z) 0 := by
  dsimp only [privateCoinEnv, ProbOracleComp.sample]
  exact ⟨((OracleComp.IsCostBounded.query (Sum.inl 1)).bind fun _ => .pure _ 0).mono (by simp),
    ((OracleComp.IsCostBounded.query (Sum.inl 1)).bind fun _ => .pure _ 0).mono (by simp)⟩

private theorem party0Env_extBounded (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (party0Env κ z) 1 := by
  dsimp only [party0Env, queryParty, ProbOracleComp.query]
  exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun _ =>
    .pure _ 0).mono (by simp)

private theorem oneAdvEnv_bounds (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (oneAdvEnv κ z) 1 ∧
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) (oneAdvEnv κ z) 1 := by
  dsimp only [oneAdvEnv, queryAdv, ProbOracleComp.query]
  exact ⟨((OracleComp.IsCostBounded.query (Sum.inr (Sum.inr ()))).bind fun _ => .pure _ 0).mono
      (by simp),
    ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inr ()))).bind fun _ => .pure _ 0).mono
      (by simp)⟩

private theorem exec_flipProto_probeParty0Adv_oneAdvEnv :
    (exec flipProto probeParty0Adv {0} oneAdvEnv 0 []).eval = flip4Coin.eval := by
  let s₀ : (execMachine flipProto probeParty0Adv 0 {0}).State := ((), ())
  rw [exec_eval_of_pure_init flipProto probeParty0Adv {0} oneAdvEnv 0 [] s₀ rfl rfl rfl]
  have h0mem : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have hinr : ∀ s : (execMachine flipProto probeParty0Adv 0 {0}).State,
      Machine.closeEval (((execMachine flipProto probeParty0Adv 0 {0}).handle (.inr ())).run s) =
        flip4Coin.eval.map fun b => (b, ((), ())) := fun s => by
    rw [execMachine_handle_inr, Machine.closeEval_map, closeEval_runFrom_liftNet]
    have hinner : ProbOracleComp.runWith
        (fun q t => Machine.closeEval (((corruptRouter ({0} : Finset (Fin 2))
          (flipProto 0 {0})).handle (.inr q)).run t))
        (((probeParty0Adv 0 {0}).handle ()).run s.1) s.2 =
        flip4Coin.eval.map fun b => ((b, ()), ()) := by
      dsimp only [probeParty0Adv, queryNet, StateT.run]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      dsimp only [corruptRouter, routeNet, flipProto, Functor.map, StateT.run]
      simp only [h0mem, ↓reduceIte, StateT.map]
      uc_norm [ProbOracleComp.runWith_pure]
    have hm := congrArg (PMF.map fun p : (Bool × (probeParty0Adv 0 {0}).State) ×
        (flipProto 0 {0}).State => (p.1.1, (p.1.2, p.2))) hinner
    uc_norm at hm
    exact hm
  dsimp only [oneAdvEnv, queryAdv]
  rw [ProbOracleComp.runWith_query]
  uc_norm [hinr]
  exact PMF.map_id _

/-- Tight execution budgets `isBounded_execMachine` (`2`) and `isQueryBounded_exec` (`3`), paired
with `¬ OracleComp.IsQueryBounded ... 0` since `(exec ...).eval true = 1 / 4`. -/
example :
    (execMachine flipProto probeParty0Adv 0 {0}).IsBounded 2 ∧
      OracleComp.IsQueryBounded (exec flipProto probeParty0Adv {0} oneAdvEnv 0 []) 3 ∧
      ¬ OracleComp.IsQueryBounded (exec flipProto probeParty0Adv {0} oneAdvEnv 0 []) 0 := by
  have hM : (execMachine flipProto probeParty0Adv 0 {0}).IsBounded 2 := by
    simpa only [Nat.max_self, Nat.one_mul] using
      isBounded_execMachine (flipProto_isBounded 0 {0}) (probeParty0Adv_bounds 0 {0}).1
  have hE : OracleComp.IsQueryBounded (exec flipProto probeParty0Adv {0} oneAdvEnv 0 []) 3 := by
    simpa only [Nat.max_self, Nat.one_mul] using
      isQueryBounded_exec (flipProto_isBounded 0 {0}) (probeParty0Adv_bounds 0 {0}).1
        (oneAdvEnv_bounds 0 []).1
  refine ⟨hM, hE, fun h0 => ?_⟩
  rcases probComp_eval_true_zero_or_one h0 with hz | ho
  · rw [exec_flipProto_probeParty0Adv_oneAdvEnv, flip4Coin_eval_true] at hz
    have hco : (1 / 4 : ℝ≥0) = 0 := ENNReal.coe_injective hz
    norm_num at hco
  · rw [exec_flipProto_probeParty0Adv_oneAdvEnv, flip4Coin_eval_true] at ho
    have hco : (1 / 4 : ℝ≥0) = 1 := ENNReal.coe_injective (by simp at ho)
    norm_num at hco

/-- Party permutation `Equiv.swap 0 1` preserves `IsQueryBounded` (`1`) and `0` external query
cost for `privateCoinEnv`; `eval_exec_eq_of_isExtQueryBounded_zero` gives `0` advantage across
arbitrary `(π, A, C)`, whereas `party0Env` achieves advantage `1`, refuting `1 / 2`. -/
example :
    OracleComp.IsQueryBounded (permuteEnv (Equiv.swap 0 1) privateCoinEnv 0 []) 1 ∧
      ProbOracleComp.IsQueryBounded (permuteEnv (Equiv.swap 0 1) privateCoinEnv 0 []) 0 ∧
      Game.advantage
        (exec flipProto probeParty0Adv {0} (permuteEnv (Equiv.swap 0 1) privateCoinEnv) 0 []).eval
        (exec oneProto idleAdv {1} (permuteEnv (Equiv.swap 0 1) privateCoinEnv) 0 []).eval = 0 ∧
      ¬ Game.IndistinguishableWithin (ucGame zeroProto idleAdv) (ucGame oneProto idleAdv)
        (fun κ (_ : Unit) test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) 1)
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hQ := isQueryBounded_permuteEnv (Equiv.swap 0 1) (privateCoinEnv_bounds 0 []).1
  have hExt := isExtQueryBounded_permuteEnv (Equiv.swap 0 1) (privateCoinEnv_bounds 0 []).2
  have hEq := eval_exec_eq_of_isExtQueryBounded_zero flipProto oneProto probeParty0Adv idleAdv
    {0} {1} hExt
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hzeroEval : (exec zeroProto idleAdv {1} party0Env 0 []).eval = PMF.pure false := by
    let s₀ : (execMachine zeroProto idleAdv 0 {1}).State := ((), ())
    rw [exec_eval_of_pure_init zeroProto idleAdv {1} party0Env 0 [] s₀ rfl rfl rfl]
    have hs := closeEval_handle_inl_of_pure zeroProto idleAdv 0 {1} h0 () s₀
      (o := some false) (sP' := ()) rfl
    dsimp only [party0Env, queryParty]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    uc_norm [hs, ProbOracleComp.runWith_pure]
  have honeEval : (exec oneProto idleAdv {1} party0Env 0 []).eval = PMF.pure true := by
    let s₀ : (execMachine oneProto idleAdv 0 {1}).State := ((), ())
    rw [exec_eval_of_pure_init oneProto idleAdv {1} party0Env 0 [] s₀ rfl rfl rfl]
    have hs := closeEval_handle_inl_of_pure oneProto idleAdv 0 {1} h0 () s₀
      (o := some true) (sP' := ()) rfl
    dsimp only [party0Env, queryParty]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    uc_norm [hs, ProbOracleComp.runWith_pure]
  refine ⟨hQ, hExt, by rw [hEq, Game.advantage_self], ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt (Resource := Unit) 0 () ⟨{1}, party0Env, []⟩
    (party0Env_extBounded 0 []) ?_
  change ((1 / 2 : ℝ≥0) : ℝ) < _
  rw [ucGame, ucGame, hzeroEval, honeEval, Game.advantage_pure_false_left,
    Game.succProbability, PMF.pure_apply]
  norm_num

private theorem zero_flip_step_closeTo (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × Unit) ⊕ Unit) (s : (zeroProto κ C).State) :
    CloseTo
      ((Machine.closeEval (((zeroProto κ C).handle q).run s)).map (Prod.map _root_.id _root_.id))
      (Machine.closeEval (((flipProto κ C).handle q).run s))
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  dsimp only [zeroProto, flipProto] at *
  rcases s with ⟨⟩
  rcases q with ⟨i, _⟩ | ⟨⟩
  · by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, StateT.run]
      have hL : (Machine.closeEval (pure ((some false : Option Bool), ()))).map
          (Prod.map _root_.id _root_.id) =
          (PMF.pure false).map fun b : Bool => ((some b : Option Bool), ()) := by uc_norm
      have hR :
          Machine.closeEval (do let b ← ProbOracleComp.sample flip4Coin; return (some b, ())) =
            flip4Coin.eval.map fun b : Bool => ((some b : Option Bool), ()) := by uc_norm
      rw [hL, hR]
      exact flip4Coin_closeTo_pure_false.map _
    · simp only [hi, ↓reduceIte, StateT.run]
      uc_norm
      exact (CloseTo.refl _).mono zero_le
  · simp only [StateT.run]
    uc_norm
    exact (CloseTo.refl _).mono zero_le

/-- Port-asymmetric closeness via `closeTo_closeEval_execMachine_handle_of_protocol`: `0` on
corrupted party queries (`0 ∈ {0}`), `1 / 4` on honest party queries (`0 ∉ {1}`), and `1 / 4`
on adversary `.inr ()` queries (`qA = 1`). -/
example (s0 : (execMachine zeroProto probeParty0Adv 0 {0}).State)
    (s1 : (execMachine zeroProto probeParty0Adv 0 {1}).State) :
    CloseTo
        ((Machine.closeEval (((execMachine zeroProto probeParty0Adv 0 {0}).handle
          (.inl (0, ()))).run s0)).map (Prod.map _root_.id (Prod.map _root_.id _root_.id)))
        (Machine.closeEval (((execMachine flipProto probeParty0Adv 0 {0}).handle
          (.inl (0, ()))).run (Prod.map _root_.id _root_.id s0))) 0 ∧
      CloseTo
        ((Machine.closeEval (((execMachine zeroProto probeParty0Adv 0 {1}).handle
          (.inl (0, ()))).run s1)).map (Prod.map _root_.id (Prod.map _root_.id _root_.id)))
        (Machine.closeEval (((execMachine flipProto probeParty0Adv 0 {1}).handle
          (.inl (0, ()))).run (Prod.map _root_.id _root_.id s1))) ((1 / 4 : ℝ≥0) : ℝ≥0∞) ∧
      CloseTo
        ((Machine.closeEval (((execMachine zeroProto probeParty0Adv 0 {0}).handle
          (.inr ())).run s0)).map (Prod.map _root_.id (Prod.map _root_.id _root_.id)))
        (Machine.closeEval (((execMachine flipProto probeParty0Adv 0 {0}).handle
          (.inr ())).run (Prod.map _root_.id _root_.id s0))) ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have hC0 := closeTo_closeEval_execMachine_handle_of_protocol zeroProto flipProto probeParty0Adv
    0 {0} (id : (zeroProto 0 {0}).State → (flipProto 0 {0}).State)
    (probeParty0Adv_bounds 0 {0}).2 (zero_flip_step_closeTo 0 {0})
  have hC1 := closeTo_closeEval_execMachine_handle_of_protocol zeroProto flipProto probeParty0Adv
    0 {1} (id : (zeroProto 0 {1}).State → (flipProto 0 {1}).State)
    (probeParty0Adv_bounds 0 {1}).2 (zero_flip_step_closeTo 0 {1})
  have h0m : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have h0nm : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  refine ⟨(hC0 (.inl (0, ())) s0).mono (le_of_eq (by simp [h0m])),
    (hC1 (.inl (0, ())) s1).mono (le_of_eq (by simp [h0nm])),
    (hC0 (.inr ()) s0).mono (le_of_eq (by simp))⟩

private def toggleBoolProto : Protocol 2 Unit Bool Unit Bool :=
  fun _ _ =>
    { State := Bool, init := pure false
      handle
        | .inl (_, _) => fun b => pure (some b, !b)
        | .inr () => fun b => pure (b, b) }

private def toggleFinProto : Protocol 2 Unit Bool Unit Bool :=
  fun _ _ =>
    { State := Fin 2, init := pure 0
      handle
        | .inl (_, _) => fun k => pure (some (decide (k = 1)), 1 - k)
        | .inr () => fun k => pure (decide (k = 1), k) }

private def repBoolFin : Bool → Fin 2 := fun b => if b then 1 else 0

/-- Unbounded-query `0`-error simulation `eval_exec_eq_of_protocol_represent`: equates
`toggleBoolProto` (`State := Bool`) and `toggleFinProto` (`State := Fin 2`) for arbitrary
adversaries and environments without a query bound. -/
example (A : ExecAdversary 2 Unit Bool Unit Bool Unit Bool) (C : Finset (Fin 2))
    (Z : Environment 2 Unit Bool Unit Bool) (κ : ℕ) (z : List Bool) :
    (exec toggleBoolProto A C Z κ z).eval = (exec toggleFinProto A C Z κ z).eval := by
  refine eval_exec_eq_of_protocol_represent toggleBoolProto toggleFinProto A C Z κ z repBoolFin
    (by dsimp only [toggleBoolProto, toggleFinProto, repBoolFin]; uc_norm) fun q b => ?_
  dsimp only [toggleBoolProto, toggleFinProto, StateT.run] at b ⊢
  rcases q with ⟨i, _⟩ | ⟨⟩ <;> cases b <;> uc_norm [repBoolFin]

private noncomputable def flipAdv : ExecAdversary 2 Unit Bool Unit Bool Unit Bool :=
  fun _ _ =>
    { State := Unit, init := pure ()
      handle := fun () () => do
        let b ← ProbOracleComp.sample flip4Coin
        return (b, ()) }

private theorem flipAdv_step_closeTo {σ : Type}
    (O : (q : RoutedNetQ 2 Unit Unit) → StateT σ PMF (RoutedNetR Bool Bool))
    (a : Unit) (sA : Unit) (sσ : σ) :
    CloseTo
      ((ProbOracleComp.runWith O (((idleAdv 0 {1}).handle a).run sA) sσ).map
        (Prod.map (Prod.map _root_.id _root_.id) _root_.id))
      (ProbOracleComp.runWith O (((flipAdv 0 {1}).handle a).run sA) sσ)
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  dsimp only [idleAdv, flipAdv, StateT.run]
  rw [ProbOracleComp.runWith_pure, ProbOracleComp.runWith_sample_bind]
  simp only [ProbOracleComp.runWith_pure]
  have h := (flip4Coin_closeTo_pure_false).map fun b => ((b, ()), sσ)
  uc_norm at h
  uc_norm
  exact h

private noncomputable def partyAndAdvEnv : Environment 2 Unit Bool Unit Bool := fun _ _ => do
  let r₁ ← queryParty (0 : Fin 2) ()
  let r₂ ← queryAdv ()
  return r₁.getD false || r₂

private noncomputable def twoParty0Env : Environment 2 Unit Bool Unit Bool := fun _ _ => do
  let r₁ ← queryParty (0 : Fin 2) ()
  let r₂ ← queryParty (0 : Fin 2) ()
  return r₁.getD false || r₂.getD false

private noncomputable def threeParty0Env : Environment 2 Unit Bool Unit Bool := fun _ _ => do
  let r₁ ← queryParty (0 : Fin 2) ()
  let r₂ ← queryParty (0 : Fin 2) ()
  let r₃ ← queryParty (0 : Fin 2) ()
  return r₁.getD false || r₂.getD false || r₃.getD false

private theorem twoParty0Env_extBounded (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (twoParty0Env κ z) 2 := by
  dsimp only [twoParty0Env, queryParty, ProbOracleComp.query]
  exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun _ =>
    (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun _ =>
      .pure _ 0).mono (by simp)

private theorem threeParty0Env_advCostZero (κ : ℕ) (z : List Bool) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
      (threeParty0Env κ z) 0 := by
  dsimp only [threeParty0Env, queryParty, ProbOracleComp.query]
  exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun _ =>
    (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun _ =>
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun _ =>
        .pure _ 0).mono (by simp)

private theorem closeTo_exec_twoParty0 :
    Game.advantage
      (ucGame zeroProto idleAdv ⟨{1}, twoParty0Env, []⟩ 0)
      (ucGame flipProto idleAdv ⟨{1}, twoParty0Env, []⟩ 0) = (7 / 16 : ℝ≥0) := by
  have h0not : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hzero : ucGame zeroProto idleAdv ⟨{1}, twoParty0Env, []⟩ 0 = PMF.pure false := by
    let s₀ : (execMachine zeroProto idleAdv 0 {1}).State := ((), ())
    rw [ucGame, exec_eval_of_pure_init zeroProto idleAdv {1} twoParty0Env 0 [] s₀ rfl rfl rfl]
    have hs := fun s : (execMachine zeroProto idleAdv 0 {1}).State =>
      closeEval_handle_inl_of_pure zeroProto idleAdv 0 {1} h0not () s (o := some false)
        (sP' := ()) rfl
    dsimp only [twoParty0Env, queryParty]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    uc_norm [hs, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure]
  have hflipStep : ∀ s : (execMachine flipProto idleAdv 0 {1}).State,
      Machine.closeEval (((execMachine flipProto idleAdv 0 {1}).handle (.inl (0, ()))).run s) =
        flip4Coin.eval.map fun b => (some b, (s.1, ())) := fun s => by
    rw [execMachine_handle_inl_of_notMem flipProto idleAdv 0 {1} h0not]
    dsimp only [flipProto, StateT.run]
    simp only [ite_true]
    uc_norm
  have hflip : ucGame flipProto idleAdv ⟨{1}, twoParty0Env, []⟩ 0 =
      (flip4Coin.eval.bind fun b₁ => flip4Coin.eval.bind fun b₂ => PMF.pure (b₁ || b₂)) := by
    let s₀ : (execMachine flipProto idleAdv 0 {1}).State := ((), ())
    rw [ucGame, exec_eval_of_pure_init flipProto idleAdv {1} twoParty0Env 0 [] s₀ rfl rfl rfl]
    dsimp only [twoParty0Env, queryParty]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    uc_norm [hflipStep, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure]
  rw [hzero, hflip, Game.advantage_pure_false_left, Game.succProbability]
  have htrue : (flip4Coin.eval.bind fun b₁ => flip4Coin.eval.bind fun b₂ =>
      PMF.pure (b₁ || b₂)) true = ((7 / 16 : ℝ≥0) : ℝ≥0∞) := by
    rw [PMF.bind_apply, tsum_bool]
    simp only [PMF.bind_apply, tsum_bool, PMF.pure_apply, Bool.true_or, Bool.false_or,
      ite_true, mul_one, flip4Coin_eval_true, flip4Coin_eval_false]
    norm_cast
    norm_num
  rw [htrue, ENNReal.toNNReal_coe]

/-- Two-hop `< 1` statistical hybrid (`closeTo_eval_exec_of_protocol` +
`closeTo_eval_exec_of_adversary`): `2 * (1 / 4) + 1 / 4 = 3 / 4 < 1`. -/
example :
    CloseTo (exec zeroProto idleAdv {1} partyAndAdvEnv 0 []).eval
      (exec flipProto flipAdv {1} partyAndAdvEnv 0 []).eval ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have hZ2 : ProbOracleComp.IsQueryBounded (partyAndAdvEnv 0 []) 2 := by
    dsimp only [partyAndAdvEnv, queryParty, queryAdv, ProbOracleComp.query]
    exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun _ =>
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr ()))).bind fun _ => .pure _ 0).mono
        (by simp)
  have hZAdv1 : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) (partyAndAdvEnv 0 []) 1 := by
    dsimp only [partyAndAdvEnv, queryParty, queryAdv, ProbOracleComp.query]
    exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun _ =>
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr ()))).bind fun _ => .pure _ 0).mono
        (by simp)
  have hop1 := closeTo_eval_exec_of_protocol zeroProto flipProto idleAdv {1} partyAndAdvEnv 0 []
    _root_.id (by uc_norm [zeroProto, flipProto]; exact CloseTo.refl _)
    (zero_flip_step_closeTo 0 {1})
    (fun () () => (OracleComp.IsCostBounded.pure _ 0 : ProbOracleComp.IsQueryBounded _ _)) hZ2
  have hop2 := closeTo_eval_exec_of_adversary flipProto idleAdv flipAdv {1} partyAndAdvEnv 0 []
    _root_.id (by uc_norm [idleAdv, flipAdv]; exact CloseTo.refl _)
    (fun {σ} O a sA sσ => flipAdv_step_closeTo O a sA sσ) hZAdv1
  have h34 : 0 + (2 : ℕ) * (((max 1 0 : ℕ) : ℝ≥0∞) * ((1 / 4 : ℝ≥0) : ℝ≥0∞)) +
      (0 + (1 : ℕ) * ((1 / 4 : ℝ≥0) : ℝ≥0∞)) = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
    simp only [Nat.cast_ofNat, max_eq_left (Nat.zero_le 1), Nat.cast_one, zero_add, one_mul]
    rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    congr 1
    norm_num
  exact h34 ▸ (hop1.trans hop2)

/-- `{Resource : Type*}`-polymorphic UC protocol transfer: proves `(q : ℝ≥0) * (1 / 4)` while
`twoParty0Env` witnesses exact `7 / 16` advantage refuting `1 / 4`. -/
example :
    Game.IndistinguishableWithin (ucGame zeroProto idleAdv) (ucGame flipProto idleAdv)
        (fun κ q test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) q)
        (fun _ (q : ℕ) => (q : ℝ≥0) * (1 / 4)) ∧
      ¬ Game.IndistinguishableWithin (ucGame zeroProto idleAdv) (ucGame flipProto idleAdv)
        (fun κ q test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) q)
        (fun _ (_ : ℕ) => (1 / 4 : ℝ≥0)) := by
  have hUpper :
      Game.IndistinguishableWithin (ucGame zeroProto idleAdv) (ucGame flipProto idleAdv)
        (fun κ q test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) q)
        (fun _ (q : ℕ) => (q : ℝ≥0) * (1 / 4)) := by
    have h := ucGame_indistinguishableWithin_of_protocol_closeTo (Resource := ℕ)
      (π₁ := zeroProto) (π₂ := flipProto) (A := idleAdv)
      (Within := fun κ q test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) q)
      (qZ := fun _ q => q) (qA := fun _ => 0) (δ := fun _ => 0) (ε := fun _ => 1 / 4)
      (fun _ _ => _root_.id)
      (fun _ _ => by uc_norm [zeroProto, flipProto]; exact CloseTo.refl _)
      zero_flip_step_closeTo
      (fun _ _ () () => (OracleComp.IsCostBounded.pure _ 0 : ProbOracleComp.IsQueryBounded _ _))
      (fun _ _ _ hw => hw)
    simpa only [zero_add, max_eq_left (Nat.zero_le 1), Nat.cast_one, one_mul] using h
  refine ⟨hUpper, Game.IndistinguishableWithin.not_of_lt (Resource := ℕ) 0 2
    ⟨{1}, twoParty0Env, []⟩ (twoParty0Env_extBounded 0 []) ?_⟩
  change ((1 / 4 : ℝ≥0) : ℝ) < _
  rw [closeTo_exec_twoParty0]
  norm_num

private theorem adv_oneAdvEnv_advantage :
    Game.advantage
      (ucGame zeroProto idleAdv ⟨{1}, oneAdvEnv, []⟩ 0)
      (ucGame zeroProto flipAdv ⟨{1}, oneAdvEnv, []⟩ 0) = (1 / 4 : ℝ≥0) := by
  have hI : ucGame zeroProto idleAdv ⟨{1}, oneAdvEnv, []⟩ 0 = PMF.pure false := by
    let s₀ : (execMachine zeroProto idleAdv 0 {1}).State := ((), ())
    rw [ucGame, exec_eval_of_pure_init zeroProto idleAdv {1} oneAdvEnv 0 [] s₀ rfl rfl rfl]
    have hinr : ∀ s : (execMachine zeroProto idleAdv 0 {1}).State,
        Machine.closeEval (((execMachine zeroProto idleAdv 0 {1}).handle (.inr ())).run s) =
          PMF.pure (false, s) := fun s => by
      dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        idleAdv, zeroProto, liftNet, StateT.run]
      uc_norm
    dsimp only [oneAdvEnv, queryAdv]
    rw [ProbOracleComp.runWith_query]
    uc_norm [hinr]
  have hF : ucGame zeroProto flipAdv ⟨{1}, oneAdvEnv, []⟩ 0 = flip4Coin.eval := by
    let s₀ : (execMachine zeroProto flipAdv 0 {1}).State := ((), ())
    rw [ucGame, exec_eval_of_pure_init zeroProto flipAdv {1} oneAdvEnv 0 [] s₀ rfl rfl rfl]
    have hinr : ∀ s : (execMachine zeroProto flipAdv 0 {1}).State,
        Machine.closeEval (((execMachine zeroProto flipAdv 0 {1}).handle (.inr ())).run s) =
          flip4Coin.eval.map fun b => (b, s) := fun s => by
      dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        flipAdv, zeroProto, liftNet, StateT.run]
      uc_norm
    dsimp only [oneAdvEnv, queryAdv]
    rw [ProbOracleComp.runWith_query]
    uc_norm [hinr]
    exact PMF.map_id _
  rw [hI, hF, Game.advantage_pure_false_left, Game.succProbability, flip4Coin_eval_true,
    ENNReal.toNNReal_coe]

/-- `{Resource : Type*}`-polymorphic UC adversary transfer: adversary error
`(qAdv : ℝ≥0) * (1 / 4)` leaves `threeParty0Env` (`3` party calls, `qAdv = 0`) at `0` advantage
while `oneAdvEnv` (`qAdv = 1`) achieves `1 / 4`, refuting `1 / 8`. -/
example :
    Game.IndistinguishableWithin (ucGame zeroProto idleAdv) (ucGame zeroProto flipAdv)
        (fun κ qAdv test => OracleComp.IsCostBounded
          (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
          (test.env κ test.aux) qAdv)
        (fun _ (qAdv : ℕ) => (qAdv : ℝ≥0) * (1 / 4)) ∧
      Game.advantage
        (ucGame zeroProto idleAdv ⟨{1}, threeParty0Env, []⟩ 0)
        (ucGame zeroProto flipAdv ⟨{1}, threeParty0Env, []⟩ 0) = 0 ∧
      ¬ Game.IndistinguishableWithin (ucGame zeroProto idleAdv) (ucGame zeroProto flipAdv)
        (fun κ qAdv test => OracleComp.IsCostBounded
          (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
          (test.env κ test.aux) qAdv)
        (fun _ (_ : ℕ) => (1 / 8 : ℝ≥0)) := by
  have hUpper :
      Game.IndistinguishableWithin (ucGame zeroProto idleAdv) (ucGame zeroProto flipAdv)
        (fun κ qAdv test => OracleComp.IsCostBounded
          (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
          (test.env κ test.aux) qAdv)
        (fun _ (qAdv : ℕ) => (qAdv : ℝ≥0) * (1 / 4)) := by
    have h := ucGame_indistinguishableWithin_of_adversary_closeTo (Resource := ℕ)
      (π := zeroProto) (A₁ := idleAdv) (A₂ := flipAdv)
      (Within := fun κ qAdv test => OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
        (test.env κ test.aux) qAdv)
      (qAdv := fun _ qAdv => qAdv) (δA := fun _ => 0) (εA := fun _ => 1 / 4)
      (fun _ _ => _root_.id)
      (fun _ _ => by uc_norm [idleAdv, flipAdv]; exact CloseTo.refl _)
      (fun _ _ {σ} O a sA sσ => flipAdv_step_closeTo O a sA sσ)
      (fun _ _ _ hw => hw)
    simpa only [zero_add] using h
  have hZero :
      Game.advantage
        (ucGame zeroProto idleAdv ⟨{1}, threeParty0Env, []⟩ 0)
        (ucGame zeroProto flipAdv ⟨{1}, threeParty0Env, []⟩ 0) = 0 := by
    have hle := hUpper 0 0 ⟨{1}, threeParty0Env, []⟩ (threeParty0Env_advCostZero 0 [])
    simp only [CharP.cast_eq_zero, zero_mul] at hle
    exact le_antisymm hle zero_le
  refine ⟨hUpper, hZero, Game.IndistinguishableWithin.not_of_lt (Resource := ℕ) 0 1
    ⟨{1}, oneAdvEnv, []⟩ (oneAdvEnv_bounds 0 []).2 ?_⟩
  change ((1 / 8 : ℝ≥0) : ℝ) < _
  rw [adv_oneAdvEnv_advantage]
  norm_num

end ConcreteExecutionTests
