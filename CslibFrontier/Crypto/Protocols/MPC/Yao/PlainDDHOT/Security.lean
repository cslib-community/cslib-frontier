/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.Efficient
public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Asymptotic
public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.DrawnTransfer
public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT

/-!
# Plain-model semi-honest security of Yao's protocol for a corrupted evaluator

This module certifies the corrupted-evaluator simulator and the reductions in
`Cslib.Crypto.Protocols.MPC.Yao.advantage_idealGame_realGame_kdfDDHProbFamily_evaluator_le_mul`,
and proves plain-model semi-honest security of `Yao.kdfDDHProbFamily` against a corrupted
evaluator (`{1}`) as a step toward Theorem 7 of [LindellPinkas2009] (#6045, criterion 2).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Garbling Turing.MultiTapeTM
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

private abbrev evalCoal : Finset (Fin 2) := {1}

/-! ### Word-level view assembly for a corrupted evaluator -/

/-- Per-transfer word transcript of the evaluator (receiver) in `kdfDDHProbFamily`:
the receiver's raw fair-coin bit string and the three received message words
(`ddhOT` round 1, `ddhOT` round 3 ciphertexts, and `maskedOT` masked pair). -/
structure PlainTransferWords where
  /-- Receiver's raw coin bit string `bBits`. -/
  coin : List Bool
  /-- DDH OT round 1 message word `F.encode d (a • g)`. -/
  msg1 : List Bool
  /-- DDH OT round 3 message word `((c₀₁, c₀₂), (c₁₁, c₁₂))`. -/
  msg3 : List Bool
  /-- Masked OT message word `(m₀', m₁')`. -/
  masked : List Bool

/-- Encoding of `PlainTransferWords`. -/
enc_structure encPlainTransferWords : PlainTransferWords where
  coin : encBits, msg1 : encBits, msg3 : encBits, masked : encBits

/-- Encoded composed coin word of party `1` (evaluator) in `kdfDDHProbFamily` from the per-transfer
receiver coin bit strings. -/
@[expose] def kdfDDHProbEvalCoinsWord (coins : List (List Bool)) : List Bool :=
  encProd encBits (encList encBits)
    (encUnit (), [encProd encBits (encList encBits)
      (encUnit (), coins.map fun b => encProd encBits (encList encBits) (encUnit (), [b]))])

/-- List of encoded received message words of party `1` (evaluator) in `kdfDDHProbFamily` from
the garbler's `Yao.Message` and the per-transfer `(msg1, msg3, masked)` triples. -/
@[expose] def kdfDDHProbEvalReceived (gMsg : Message) (ts : List PlainTransferWords) :
    List (List Bool) :=
  encMessage gMsg :: ts.flatMap fun w => [w.msg1, w.msg3, w.masked]

/-- Word representation of party `1`'s `PartyView` in `kdfDDHProbFamily` assembled directly from
the evaluator's input bits, the garbler's message, and the list of `PlainTransferWords`. -/
@[expose] def evalViewWordsFromTransfers (x₁ : List Bool) (gMsg : Message)
    (ts : List PlainTransferWords) : PlainViewWords where
  input := x₁
  coins := kdfDDHProbEvalCoinsWord (ts.map (·.coin))
  received := kdfDDHProbEvalReceived gMsg ts

attribute [local fun_prop] encParams_fn_polyTime encParams_garblerLen_polyTime
  Scheme.encGarbled_fn_polyTime Scheme.encGarbled_encInfo_polyTime
  Scheme.encGarbled_decInfo_polyTime PrimeOrderGroupFamily.isPPTOn_sampleExpBits

@[local fun_prop]
private theorem kdfDDHProbEvalCoinsWord_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {coins : γ → List (List Bool)} (hcoins : ComputableInPolyTime coins enc (encList encBits)) :
    ComputableInPolyTime (fun a => kdfDDHProbEvalCoinsWord (coins a)) enc encBits := by
  unfold kdfDDHProbEvalCoinsWord
  have hmap : ComputableInPolyTime
      (fun a => (coins a).map fun b => encProd encBits (encList encBits) (encUnit (), [b]))
      enc (encList encBits) := by
    refine ComputableInPolyTime.mapWithInput hcoins ?_
    have hb : ComputableInPolyTime (fun q : γ × List Bool => q.snd)
        (encProd enc encBits) encBits := ComputableInPolyTime.snd enc encBits
    exact ComputableInPolyTime.encoding_comp
      ((ComputableInPolyTime.const (encUnit ())).prod
        ((ComputableInPolyTime.cons encBits).comp (hb.prod (.const []))))
  exact ComputableInPolyTime.encoding_comp
    ((ComputableInPolyTime.const (encUnit ())).prod
      ((ComputableInPolyTime.cons encBits).comp
        ((ComputableInPolyTime.encoding_comp
          ((ComputableInPolyTime.const (encUnit ())).prod hmap)).prod (.const []))))

@[local fun_prop]
private theorem evalViewWordsFromTransfers_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {x₁ : γ → List Bool} {gMsg : γ → Message} {ts : γ → List PlainTransferWords}
    (hx : ComputableInPolyTime x₁ enc encBits)
    (hg : ComputableInPolyTime gMsg enc encMessage)
    (hts : ComputableInPolyTime ts enc (encList encPlainTransferWords)) :
    ComputableInPolyTime (fun a => evalViewWordsFromTransfers (x₁ a) (gMsg a) (ts a))
      enc encPlainViewWords := by
  unfold evalViewWordsFromTransfers kdfDDHProbEvalReceived
  have hcoins : ComputableInPolyTime (fun a => kdfDDHProbEvalCoinsWord ((ts a).map (·.coin)))
      enc encBits :=
    kdfDDHProbEvalCoinsWord_polyTime (ComputableInPolyTime.mapWithInput hts (by fun_prop))
  have hflat : ComputableInPolyTime
      (fun a => (ts a).flatMap fun w => [w.msg1, w.msg3, w.masked])
      enc (encList encBits) := by
    refine ComputableInPolyTime.flatMapWithInput hts ?_
    polytime
  exact encPlainViewWords_mk_polyTime hx hcoins
    ((ComputableInPolyTime.cons encBits).comp ((ComputableInPolyTime.encoding_comp hg).prod hflat))

/-! ### Structural decomposition of `kdfDDHProbViewWords` for the evaluator (`1`) -/

private def ddhOTPairWords (F : PrimeOrderGroupFamily) (d : F.Desc)
    (c₀ c₁ : F.Carrier d × F.Carrier d) : List Bool :=
  let g : F.Carrier d ↪ List Bool := ⟨F.encode d, F.encode_injective d⟩
  encProd (encProd g g) (encProd g g) (c₀, c₁)

private def ddhOTPairWordsRaw (c₀₀ c₀₁ c₁₀ c₁₁ : List Bool) : List Bool :=
  encProd (encProd encBits encBits) (encProd encBits encBits) ((c₀₀, c₀₁), (c₁₀, c₁₁))

private theorem ddhOTPairWords_eq_raw (F : PrimeOrderGroupFamily) (d : F.Desc)
    (c₀ c₁ : F.Carrier d × F.Carrier d) :
    ddhOTPairWords F d c₀ c₁ =
      ddhOTPairWordsRaw (F.encode d c₀.fst) (F.encode d c₀.snd)
        (F.encode d c₁.fst) (F.encode d c₁.snd) := rfl

@[local fun_prop]
private theorem ddhOTPairWordsRaw_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {c₀₀ c₀₁ c₁₀ c₁₁ : γ → List Bool}
    (h₀₀ : ComputableInPolyTime c₀₀ enc encBits) (h₀₁ : ComputableInPolyTime c₀₁ enc encBits)
    (h₁₀ : ComputableInPolyTime c₁₀ enc encBits) (h₁₁ : ComputableInPolyTime c₁₁ enc encBits) :
    ComputableInPolyTime (fun a => ddhOTPairWordsRaw (c₀₀ a) (c₀₁ a) (c₁₀ a) (c₁₁ a))
      enc encBits :=
  ComputableInPolyTime.encoding_comp ((h₀₀.prod h₀₁).prod (h₁₀.prod h₁₁))

private def transferWordsOfMaskedDDH (F : PrimeOrderGroupFamily) (d : F.Desc)
    (coins : Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)) 1)
    (recv : Schedule.Received
      (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool))) 1) : PlainTransferWords :=
  let sp := Schedule.Received.split
    (sc₁ := (ddhOTSchedule (F.Carrier d)).map (Round.embed (Function.Embedding.refl (Fin 2))))
    (sc₂ := [Round.message (spec := noOracleSpec) 0 1 (List Bool × List Bool)]) recv
  { coin := coins.snd.fst 1 rfl
    msg1 := F.encode d (sp.fst.fst rfl)
    msg3 := ddhOTPairWords F d (sp.fst.snd.snd.fst rfl).fst (sp.fst.snd.snd.fst rfl).snd
    masked := encProd encBits encBits (sp.snd.fst rfl) }

private theorem receivedWords_maskedOT_ddhOT_one (F : PrimeOrderGroupFamily) (d : F.Desc)
    (c : Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)) 1)
    (r : Schedule.Received
      (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool))) 1) :
    let g : F.Carrier d ↪ List Bool := ⟨F.encode d, F.encode_injective d⟩
    let w := transferWordsOfMaskedDDH F d c r
    Schedule.receivedWords _
        (Schedule.MessageEncodings.append _
          (Schedule.MessageEncodings.embed _ _
            (g, encProd g g, encProd (encProd g g) (encProd g g), ()))
          (encProd encBits encBits, ())) r =
      [w.msg1, w.msg3, w.masked] := by
  let sp := Schedule.Received.split
    (sc₁ := (ddhOTSchedule (F.Carrier d)).map (Round.embed (Function.Embedding.refl (Fin 2))))
    (sc₂ := [Round.message (spec := noOracleSpec) 0 1 (List Bool × List Bool)]) r
  have hr : r = Schedule.Received.append sp.fst sp.snd := (Schedule.Received.append_split r).symm
  dsimp only
  rw [hr, Schedule.receivedWords_append]
  simp only [ddhOTSchedule, Round.embed, Schedule.receivedWords, Schedule.MessageEncodings.embed,
    dite_true, Fin.isValue, Schedule.compose, transferWordsOfMaskedDDH, ddhOTPairWords]
  rfl

private def embedReflReceived {m : ℕ} {spec : MultiOracleSpec} {i : Fin m} :
    (sc : Schedule m spec) → sc.MessageEncodings → sc.Received i →
      Schedule.Received (sc.map (Round.embed (Function.Embedding.refl (Fin m)))) i
  | [], _, r => r
  | .message _ _ _ :: rest, e, r => (fun h => r.1 h, embedReflReceived rest e.2 r.2)
  | .oracle _ _ :: _, e, _ => Empty.elim e

private theorem receivedWords_embedRefl {m : ℕ} {spec : MultiOracleSpec} {i : Fin m} :
    (sc : Schedule m spec) → (e : sc.MessageEncodings) → (r : sc.Received i) →
      Schedule.receivedWords (sc.map (Round.embed (Function.Embedding.refl (Fin m))))
        (Schedule.MessageEncodings.embed (Function.Embedding.refl (Fin m)) sc e)
        (embedReflReceived sc e r) = Schedule.receivedWords sc e r
  | [], _, _ => rfl
  | .message _ receiver _ :: rest, e, r => by
    change Schedule.receivedWords (Round.message _ receiver _ :: _) (e.1, _)
      (fun h => r.1 h, embedReflReceived rest e.2 r.2) = _
    by_cases hi : i = receiver <;>
      simp only [Schedule.receivedWords, hi, dite_true, dite_false,
        receivedWords_embedRefl rest e.2 r.2]
  | .oracle _ _ :: _, e, _ => Empty.elim e

private def transferWordsOfSeqOT (F : PrimeOrderGroupFamily) (d : F.Desc) :
    (k : ℕ) →
      Schedule.SubCoins
        (fun _ => Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
        (seqBatchOTSchedule k (List Bool)) 1 →
      Schedule.Received
        (Schedule.compose
          (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (maskedOTSchedule (F.Carrier d) (List Bool)))
          (seqBatchOTSchedule k (List Bool))) 1 →
      List PlainTransferWords
  | 0, _, _ => []
  | k + 1, c, r =>
    let sp := Schedule.Received.split
      (sc₁ := (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool))).map
        (Round.embed (Function.Embedding.refl (Fin 2))))
      (sc₂ := Schedule.compose
        (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool)))
        (seqBatchOTSchedule k (List Bool))) r
    transferWordsOfMaskedDDH F d (c.fst 1 rfl) sp.fst ::
      transferWordsOfSeqOT F d k c.snd sp.snd

private theorem transferWordsOfSeqOT_append (F : PrimeOrderGroupFamily) (d : F.Desc) (k : ℕ)
    (cHead : Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)) 1)
    (cTail : Schedule.SubCoins
      (fun _ => Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
      (seqBatchOTSchedule k (List Bool)) 1)
    (rHead : Schedule.Received
      ((Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool))).map
        (Round.embed (Function.Embedding.refl (Fin 2)))) 1)
    (rTail : Schedule.Received
      (Schedule.compose
        (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool)))
        (seqBatchOTSchedule k (List Bool))) 1) :
    transferWordsOfSeqOT F d (k + 1) (fun s hs => (show s = 1 from hs).symm ▸ cHead, cTail)
        (Schedule.Received.append rHead rTail) =
      transferWordsOfMaskedDDH F d cHead rHead :: transferWordsOfSeqOT F d k cTail rTail := by
  simp [transferWordsOfSeqOT, Schedule.Received.split_append]

private theorem filterMap_refl_eq_one {β : Type}
    (f : (s : Fin 2) → (Function.Embedding.refl (Fin 2)) s = 1 → β) :
    (List.finRange 2).filterMap
        (fun s => if h : (Function.Embedding.refl (Fin 2)) s = 1 then some (f s h) else none) =
      [f 1 rfl] := by
  have hfin : List.finRange 2 = [0, 1] := by decide
  rw [hfin, List.filterMap_cons, List.filterMap_cons, List.filterMap_nil,
    dite_eq_right (by decide), dite_eq_left (show (Function.Embedding.refl (Fin 2)) 1 = 1 from rfl)]

private theorem subCoinsWords_seqOT (F : PrimeOrderGroupFamily) (d : F.Desc) :
    ∀ (k : ℕ)
      (c : Schedule.SubCoins
        (fun _ => Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
        (seqBatchOTSchedule k (List Bool)) 1)
      (r : Schedule.Received
        (Schedule.compose
          (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (maskedOTSchedule (F.Carrier d) (List Bool)))
          (seqBatchOTSchedule k (List Bool))) 1),
      Schedule.subCoinsWords (i := 1)
          (fun _ (s : Fin 2) => Schedule.encComposedCoins
            (Coins₁ := MaskedOTCoins (F.Carrier d))
            (Fin.cases (motive := fun s => MaskedOTCoins (F.Carrier d) s ↪ List Bool)
              (encProd ⟨F.encode d, F.encode_injective d⟩ ⟨F.encode d, F.encode_injective d⟩)
              (fun _ => encUnit) s)
            (fun _ (s : Fin 2) => Fin.cases
              (motive := fun s => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool) s ↪ List Bool)
              encDDHOTSenderBitCoins (fun _ => encBits) s))
          (seqBatchOTSchedule k (List Bool)) c =
        (transferWordsOfSeqOT F d k c r).map fun w =>
          encProd encBits (encList encBits) (encUnit (), [w.coin])
  | 0, _, _ => rfl
  | k + 1, c, r => by
    change Schedule.subCoinsWords (i := 1) _ (.oracle () (Function.Embedding.refl (Fin 2)) ::
      seqBatchOTSchedule k (List Bool)) c = _
    rw [Schedule.subCoinsWords.eq_3, filterMap_refl_eq_one, List.singleton_append,
      transferWordsOfSeqOT, List.map_cons]
    exact congrArg (_ :: ·) (subCoinsWords_seqOT F d k c.snd _)

private theorem receivedWords_seqOT (F : PrimeOrderGroupFamily) (d : F.Desc) :
    ∀ (k : ℕ)
      (c : Schedule.SubCoins
        (fun _ => Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
        (seqBatchOTSchedule k (List Bool)) 1)
      (r : Schedule.Received
        (Schedule.compose
          (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (maskedOTSchedule (F.Carrier d) (List Bool)))
          (seqBatchOTSchedule k (List Bool))) 1),
      let g : F.Carrier d ↪ List Bool := ⟨F.encode d, F.encode_injective d⟩
      let eSub : (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool))).MessageEncodings :=
        Schedule.MessageEncodings.append _
          (Schedule.MessageEncodings.embed _ _
            (g, encProd g g, encProd (encProd g g) (encProd g g), ()))
          (encProd encBits encBits, ())
      Schedule.receivedWords _ (seqBatchOTMessageEncodings eSub k) r =
        (transferWordsOfSeqOT F d k c r).flatMap fun w => [w.msg1, w.msg3, w.masked]
  | 0, _, _ => rfl
  | k + 1, c, r => by
    dsimp only [seqBatchOTSchedule, List.replicate_succ, Schedule.compose,
      seqBatchOTMessageEncodings, transferWordsOfSeqOT, List.flatMap_cons]
    let sc₁ := Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
      (maskedOTSchedule (F.Carrier d) (List Bool))
    let sp := Schedule.Received.split
      (sc₁ := sc₁.map (Round.embed (Function.Embedding.refl (Fin 2))))
      (sc₂ := Schedule.compose
        (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool)))
        (seqBatchOTSchedule k (List Bool))) r
    have hr : r = Schedule.Received.append sp.fst sp.snd := (Schedule.Received.append_split r).symm
    conv_lhs => rw [hr, Schedule.receivedWords_append]
    let g : F.Carrier d ↪ List Bool := ⟨F.encode d, F.encode_injective d⟩
    let eSub : sc₁.MessageEncodings :=
      Schedule.MessageEncodings.append _
        (Schedule.MessageEncodings.embed _ _
          (g, encProd g g, encProd (encProd g g) (encProd g g), ()))
        (encProd encBits encBits, ())
    have hhead : Schedule.receivedWords (sc₁.map (Round.embed (Function.Embedding.refl (Fin 2))))
        (Schedule.MessageEncodings.embed _ sc₁ eSub) sp.fst =
        [ (transferWordsOfMaskedDDH F d (c.fst 1 rfl) sp.fst).msg1,
          (transferWordsOfMaskedDDH F d (c.fst 1 rfl) sp.fst).msg3,
          (transferWordsOfMaskedDDH F d (c.fst 1 rfl) sp.fst).masked ] := by
      dsimp only [sc₁, eSub, ddhOTSchedule, maskedOTSchedule, Schedule.compose, List.map_cons,
        List.map_nil, Round.embed, Schedule.MessageEncodings.embed,
        Schedule.MessageEncodings.append]
      exact receivedWords_maskedOT_ddhOT_one F d (c.fst 1 rfl) sp.fst
    rw [hhead, receivedWords_seqOT F d k c.snd sp.snd]
    rfl

private theorem kdfDDHProbViewWords_one_eq {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (n : ℕ) (d : F.Desc) (x₁ : BitString (c n).evaluatorLen) (gMsg : Message)
    (c_seq : Schedule.SubCoins
      (fun _ => Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
      (seqBatchOTSchedule (c n).evaluatorLen (List Bool)) 1)
    (r_seq : Schedule.Received
      (Schedule.compose
        (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool)))
        (seqBatchOTSchedule (c n).evaluatorLen (List Bool))) 1)
    (r_last : Schedule.Received [Round.message (spec := noOracleSpec) 1 0 (List Bool)] 1) :
    let g : F.Carrier d ↪ List Bool := ⟨F.encode d, F.encode_injective d⟩
    let eSub : (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool))).MessageEncodings :=
      Schedule.MessageEncodings.append _
        (Schedule.MessageEncodings.embed _ _
          (g, encProd g g, encProd (encProd g g) (encProd g g), ()))
        (encProd encBits encBits, ())
    kdfDDHProbViewWords Gs F H c n d 1
        ⟨x₁, ((), (fun s hs => (show s = 1 from hs).symm ▸ ((), c_seq), ())),
          (fun _ => gMsg, Schedule.Received.append
            (embedReflReceived _ (seqBatchOTMessageEncodings eSub (c n).evaluatorLen) r_seq)
            r_last)⟩ =
      evalViewWordsFromTransfers (List.ofFn x₁) gMsg
        (transferWordsOfSeqOT F d (c n).evaluatorLen c_seq r_seq) := by
  let g : F.Carrier d ↪ List Bool := ⟨F.encode d, F.encode_injective d⟩
  let eSub : (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
      (maskedOTSchedule (F.Carrier d) (List Bool))).MessageEncodings :=
    Schedule.MessageEncodings.append _
      (Schedule.MessageEncodings.embed _ _
        (g, encProd g g, encProd (encProd g g) (encProd g g), ()))
      (encProd encBits encBits, ())
  change PlainViewWords.mk (List.ofFn x₁)
    (kdfDDHProbCoinsEnc Gs F H c n d 1
      ((), fun s hs => (show s = 1 from hs).symm ▸ ((), c_seq), ()))
    ((Schedule.compose _ (schedule (c n))).receivedWords (kdfDDHProbMessageEncodings Gs F H c n d)
      (fun _ => gMsg, Schedule.Received.append
        (embedReflReceived _ (seqBatchOTMessageEncodings eSub (c n).evaluatorLen) r_seq)
        r_last)) = _
  congr 1
  · refine (show kdfDDHProbCoinsEnc Gs F H c n d 1
        ((), fun s hs => (show s = 1 from hs).symm ▸ ((), c_seq), ()) =
        encProd encBits (encList encBits) (encUnit (),
          [encProd encBits (encList encBits) (encUnit (),
            Schedule.subCoinsWords (i := 1) _
              (seqBatchOTSchedule (c n).evaluatorLen (List Bool)) c_seq)]) from rfl).trans ?_
    dsimp only [kdfDDHProbEvalCoinsWord]
    refine congrArg (encProd encBits (encList encBits))
      (Prod.ext rfl (List.cons_eq_cons.mpr ⟨congrArg (encProd encBits (encList encBits))
        (Prod.ext rfl ?_), rfl⟩))
    exact (subCoinsWords_seqOT F d (c n).evaluatorLen c_seq r_seq).trans (by simp [List.map_map])
  · simp only [kdfDDHProbMessageEncodings, schedule, Schedule.compose, kdfDDHProbEvalReceived]
    change Schedule.receivedWords
        (Round.message (spec := noOracleSpec) 0 1 Message :: _)
        (encMessage, Schedule.MessageEncodings.append _ (Schedule.MessageEncodings.embed _ _ _) _)
        (fun _ => gMsg, Schedule.Received.append
          (embedReflReceived _ (seqBatchOTMessageEncodings eSub (c n).evaluatorLen) r_seq)
          r_last) = _
    simp only [Schedule.receivedWords, dite_true, List.cons.injEq, true_and]
    have heSub : eSub = (g, encProd g g, encProd (encProd g g) (encProd g g),
        encProd encBits encBits, ()) := rfl
    rw [heSub, Schedule.receivedWords_append, receivedWords_embedRefl, ← heSub,
      receivedWords_seqOT F d (c n).evaluatorLen c_seq r_seq]
    simp [Schedule.receivedWords]

/-! ### Word-level simulated transfer step and evaluator simulator PPT -/

private theorem encode_smul_gen_polyTime {α : Type} {enc : α ↪ List Bool}
    (F : PrimeOrderGroupFamily) {d : α → F.Desc} {x : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hx : ComputableInPolyTime x enc encBits) :
    ComputableInPolyTime (fun a => F.encode (d a)
      ((BitString.binaryValue (x a) : ZMod (F.order (d a))) • F.generator (d a)))
      enc encBits :=
  PrimeOrderGroupFamily.computableInPolyTime_encode_natCast_smul hd
    (ComputableInPolyTime.bitsBinaryValue.comp hx)
    (PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd)

private theorem encode_smul_add_polyTime {α : Type} {enc : α ↪ List Bool}
    (F : PrimeOrderGroupFamily) {d : α → F.Desc} {x : α → List Bool}
    {P Q : (a : α) → F.Carrier (d a)}
    (hd : ComputableInPolyTime d enc F.encDesc) (hx : ComputableInPolyTime x enc encBits)
    (hP : ComputableInPolyTime (fun a => F.encode (d a) (P a)) enc encBits)
    (hQ : ComputableInPolyTime (fun a => F.encode (d a) (Q a)) enc encBits) :
    ComputableInPolyTime (fun a => F.encode (d a)
      ((BitString.binaryValue (x a) : ZMod (F.order (d a))) • P a + Q a))
      enc encBits :=
  PrimeOrderGroupFamily.computableInPolyTime_encode_add hd
    (PrimeOrderGroupFamily.computableInPolyTime_encode_natCast_smul hd
      (ComputableInPolyTime.bitsBinaryValue.comp hx) hP) hQ

private noncomputable def simMaskedDDHTransferWordsWith (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (d : F.Desc) (σ : Bool) (y : List Bool)
    (r₀Bits r₁Bits u aBits bBits rBits sBits kBits cBits : List Bool) : PlainTransferWords :=
  let q := F.order d
  let g := F.generator d
  let padBits := if σ then r₁Bits else r₀Bits
  let padElem := (BitString.binaryValue padBits : ZMod q) • g
  let padWord := F.encode d padElem
  let key := H (d, padWord)
  let maskedVal := BitString.listXor key.length [key, y]
  let m₀ := if σ then u else maskedVal
  let m₁ := if σ then maskedVal else u
  let aElem := (BitString.binaryValue aBits : ZMod q) • g
  let eElem := (BitString.binaryValue rBits : ZMod q) • g +
    (BitString.binaryValue sBits : ZMod q) • aElem
  let ch₁ := F.encode d eElem
  let ch₂ := F.encode d ((BitString.binaryValue bBits : ZMod q) • eElem + padElem)
  let oth₁ := F.encode d ((BitString.binaryValue kBits : ZMod q) • g)
  let oth₂ := F.encode d ((BitString.binaryValue cBits : ZMod q) • g)
  let msg3 := ddhOTPairWordsRaw (if σ then oth₁ else ch₁) (if σ then oth₂ else ch₂)
    (if σ then ch₁ else oth₁) (if σ then ch₂ else oth₂)
  ⟨bBits, F.encode d aElem, msg3, encProd encBits encBits (m₀, m₁)⟩

private theorem simMaskedDDHTransferWordsWith_polyTime {α : Type} {enc : α ↪ List Bool}
    (F : PrimeOrderGroupFamily) {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    {d : α → F.Desc} {σ : α → Bool} {y r₀ r₁ u a b r s k c : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hσ : ComputableInPolyTime σ enc encBool)
    (hy : ComputableInPolyTime y enc encBits)
    (hr₀ : ComputableInPolyTime r₀ enc encBits) (hr₁ : ComputableInPolyTime r₁ enc encBits)
    (hu : ComputableInPolyTime u enc encBits) (ha : ComputableInPolyTime a enc encBits)
    (hb : ComputableInPolyTime b enc encBits) (hr : ComputableInPolyTime r enc encBits)
    (hs : ComputableInPolyTime s enc encBits) (hk : ComputableInPolyTime k enc encBits)
    (hc : ComputableInPolyTime c enc encBits) :
    ComputableInPolyTime (fun x => simMaskedDDHTransferWordsWith F H (d x) (σ x) (y x)
      (r₀ x) (r₁ x) (u x) (a x) (b x) (r x) (s x) (k x) (c x)) enc encPlainTransferWords := by
  have hpadBits : ComputableInPolyTime (fun x => if σ x then r₁ x else r₀ x) enc encBits :=
    ComputableInPolyTime.ite' hσ hr₁ hr₀
  have hpadWord : ComputableInPolyTime (fun x =>
      F.encode (d x) ((BitString.binaryValue (if σ x then r₁ x else r₀ x) :
        ZMod (F.order (d x))) • F.generator (d x))) enc encBits :=
    encode_smul_gen_polyTime F hd hpadBits
  have hkey : ComputableInPolyTime (fun x =>
      H (d x, F.encode (d x) ((BitString.binaryValue (if σ x then r₁ x else r₀ x) :
        ZMod (F.order (d x))) • F.generator (d x)))) enc encBits :=
    hH.comp (hd.prod hpadWord)
  have hmaskedVal : ComputableInPolyTime (fun x =>
      let key := H (d x, F.encode (d x) ((BitString.binaryValue (if σ x then r₁ x else r₀ x) :
        ZMod (F.order (d x))) • F.generator (d x)))
      BitString.listXor key.length [key, y x]) enc encBits :=
    ComputableInPolyTime.bitsXorWithInput (ComputableInPolyTime.length_bits.comp hkey)
      ((ComputableInPolyTime.cons encBits).comp
        (hkey.prod ((ComputableInPolyTime.cons encBits).comp (hy.prod (.const [])))))
  have hm₀ := ComputableInPolyTime.ite' hσ hu hmaskedVal
  have hm₁ := ComputableInPolyTime.ite' hσ hmaskedVal hu
  have haW := encode_smul_gen_polyTime F hd ha
  have heW : ComputableInPolyTime (fun x => F.encode (d x)
      ((BitString.binaryValue (r x) : ZMod (F.order (d x))) • F.generator (d x) +
        (BitString.binaryValue (s x) : ZMod (F.order (d x))) •
          ((BitString.binaryValue (a x) : ZMod (F.order (d x))) • F.generator (d x))))
      enc encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_add hd (encode_smul_gen_polyTime F hd hr)
      (PrimeOrderGroupFamily.computableInPolyTime_encode_natCast_smul hd
        (ComputableInPolyTime.bitsBinaryValue.comp hs) haW)
  have hch₂ := encode_smul_add_polyTime F hd hb heW hpadWord
  have hoth₁ := encode_smul_gen_polyTime F hd hk
  have hoth₂ := encode_smul_gen_polyTime F hd hc
  have hmsg3 := ddhOTPairWordsRaw_polyTime (ComputableInPolyTime.ite' hσ hoth₁ heW)
    (ComputableInPolyTime.ite' hσ hoth₂ hch₂) (ComputableInPolyTime.ite' hσ heW hoth₁)
    (ComputableInPolyTime.ite' hσ hch₂ hoth₂)
  exact encPlainTransferWords_mk_polyTime hb haW hmsg3
    (ComputableInPolyTime.encoding_comp (hm₀.prod hm₁))

private noncomputable def simMaskedDDHTransferWords (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n msgLen : ℕ) (d : F.Desc) (σ : Bool) (y : List Bool) :
    ProbComp PlainTransferWords := do
  let r₀Bits ← F.sampleExpBits n d
  let r₁Bits ← F.sampleExpBits n d
  let u ← BitString.sampleList msgLen
  let aBits ← F.sampleExpBits n d
  let bBits ← F.sampleExpBits n d
  let rBits ← F.sampleExpBits n d
  let sBits ← F.sampleExpBits n d
  let kBits ← F.sampleExpBits n d
  let cBits ← F.sampleExpBits n d
  return simMaskedDDHTransferWordsWith F H d σ y
    r₀Bits r₁Bits u aBits bBits rBits sBits kBits cBits

private theorem isPPTOn_simMaskedDDHTransferWords {α : Type} {enc : α ↪ List Bool}
    (F : PrimeOrderGroupFamily) {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    {n msgLen : α → ℕ} {d : α → F.Desc} {σ : α → Bool} {y : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hmsg : ComputableInPolyTime msgLen enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hσ : ComputableInPolyTime σ enc encBool)
    (hy : ComputableInPolyTime y enc encBits) :
    IsPPTOn enc encPlainTransferWords fun a =>
      simMaskedDDHTransferWords F H (n a) (msgLen a) (d a) (σ a) (y a) := by
  unfold simMaskedDDHTransferWords
  have hs {β : Type} {encB : β ↪ List Bool} {nB : β → ℕ} {dB : β → F.Desc}
      (hnB : ComputableInPolyTime nB encB encUnary) (hdB : ComputableInPolyTime dB encB F.encDesc) :
      IsPPTOn encB encBits fun b => F.sampleExpBits (nB b) (dB b) :=
    F.isPPTOn_sampleExpBits hnB hdB
  refine (hs hn hd).bind_with <| (hs (by fun_prop) (by fun_prop)).bind_with <|
    (ComputableInPolyTime.sampleList (by fun_prop)).bind_with <|
    (hs (by fun_prop) (by fun_prop)).bind_with <| (hs (by fun_prop) (by fun_prop)).bind_with <|
    (hs (by fun_prop) (by fun_prop)).bind_with <| (hs (by fun_prop) (by fun_prop)).bind_with <|
    (hs (by fun_prop) (by fun_prop)).bind_with <| (hs (by fun_prop) (by fun_prop)).bind_with <|
      ComputableInPolyTime.isPPTOn ?_
  exact simMaskedDDHTransferWordsWith_polyTime F hH (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop)

private theorem eval_coalSim_congr {spec : MultiOracleSpec} {sc : Schedule 2 spec}
    {In Coins Out : Fin 2 → Type} {α : Type}
    (S : (J : Finset (Fin 2)) → CoalitionSimulator sc In Coins Out J)
    {J₁ J₂ : Finset (Fin 2)} (hJ : J₁ = J₂)
    (xJ : (i : J₁) → In i.val) (yJ : (i : J₁) → Out i.val)
    (k : ((i : J₁) → PartyView In Coins sc i.val) → PMF α) :
    (ProbComp.eval (S J₁ xJ yJ)).bind k =
      (ProbComp.eval (S J₂ (fun i => xJ ⟨i.val, hJ ▸ i.property⟩)
        (fun i => yJ ⟨i.val, hJ ▸ i.property⟩))).bind
        (fun v => k fun i => v ⟨i.val, hJ.symm ▸ i.property⟩) := by
  subst hJ
  rfl

private theorem transferWords_maskedOT_ddhOT_sim (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n msgLen : ℕ) (d : F.Desc)
    (Sm : (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (OTOut (F.Carrier d)) J)
    (hSm : Sm evalCoal = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList msgLen))
    (hS₂ : S₂ evalCoal = F.ddhOTReceiverSimProb n d)
    (σ : Bool) (y : List Bool) :
    (ProbComp.eval (composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
        (Sm evalCoal) (fun _ => S₂)
        (fun i => (Finset.mem_singleton.mp i.property).symm ▸ (σ : OTIn (List Bool) 1))
        (fun i => (Finset.mem_singleton.mp i.property).symm ▸ (y : OTOut (List Bool) 1)))).map
      (fun v => transferWordsOfMaskedDDH F d
        (v ⟨1, Finset.mem_singleton_self 1⟩).coins
        (v ⟨1, Finset.mem_singleton_self 1⟩).received) =
      ProbComp.eval (simMaskedDDHTransferWords F H n msgLen d σ y) := by
  have hsubJ : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal = evalCoal := by decide
  simp only [composeSim, expandSimSteps, hSm, maskedOT, maskedOTReceiverSim,
    PrimeOrderGroupFamily.kdfPadsProb, PrimeOrderGroupFamily.kdfMask, maskedOTSimMsg,
    singletonView, simMaskedDDHTransferWords, simMaskedDDHTransferWordsWith, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun r₀ => congrArg (PMF.bind _) (funext fun r₁ => ?_))
  refine congrArg (PMF.bind _) (funext fun u => ?_)
  rw [eval_coalSim_congr S₂ hsubJ, hS₂]
  simp only [PrimeOrderGroupFamily.ddhOTReceiverSimProb,
    transferWordsOfMaskedDDH, pmf_norm, ddhOTPairWords_eq_raw]
  pmf_swap with aBits
  refine congrArg (PMF.bind _) (funext fun bBits => ?_)
  refine congrArg (PMF.bind _) (funext fun rBits => congrArg (PMF.bind _) (funext fun sBits => ?_))
  refine congrArg (PMF.bind _) (funext fun kBits => congrArg (PMF.bind _) (funext fun cBits => ?_))
  cases σ <;> rfl

private theorem receivedWords_pushScheduleReceivedRestrict_refl {m : ℕ}
    {spec : MultiOracleSpec} (I : Finset (Fin m)) (j : Fin m) (hj : j ∈ I)
    (hj' : j ∈ subCoalition (Function.Embedding.refl (Fin m)) I) :
    ∀ (sc : Schedule m spec) (e : sc.MessageEncodings)
      (f : (s : subCoalition (Function.Embedding.refl (Fin m)) I) → sc.Received s.val),
      Schedule.receivedWords (sc.map (Round.embed (Function.Embedding.refl (Fin m))))
          (Schedule.MessageEncodings.embed (Function.Embedding.refl (Fin m)) sc e)
          (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin m)) I sc f ⟨j, hj⟩) =
        Schedule.receivedWords sc e (f ⟨j, hj'⟩)
  | [], _, _ => rfl
  | .message s r Msg :: rest, e, f => by
    change Schedule.receivedWords (Round.message _ r _ :: _) (e.1, _)
      (pushRoundReceivedRestrict (Function.Embedding.refl (Fin m)) I (.message s r Msg)
        (fun t => (f t).1) ⟨j, hj⟩, _) = _
    by_cases hjr : j = r
    · subst hjr
      simp only [Schedule.receivedWords, pushRoundReceivedRestrict, dite_true,
        receivedWords_pushScheduleReceivedRestrict_refl I j hj hj' rest e.2 (fun t => (f t).2)]
    · simp only [Schedule.receivedWords, hjr, dite_false,
        receivedWords_pushScheduleReceivedRestrict_refl I j hj hj' rest e.2 (fun t => (f t).2)]
  | .oracle _ _ :: _, e, _ => Empty.elim e

private theorem pushTupleRestrict_refl {m : ℕ} {I : Finset (Fin m)}
    {T : Fin m → Type} (f : (s : subCoalition (Function.Embedding.refl (Fin m)) I) → T s.val)
    (j : Fin m) (hj : j ∈ I) (hj' : j ∈ subCoalition (Function.Embedding.refl (Fin m)) I)
    (s : Fin m) (hs : (Function.Embedding.refl (Fin m)) s = j) :
    pushTupleRestrict (Function.Embedding.refl (Fin m)) I f ⟨j, hj⟩ s hs =
      (show s = j from hs).symm ▸ f ⟨j, hj'⟩ := by
  have hsj : s = j := hs
  subst hsj
  rfl

private abbrev otOutCast {M : Type} {s : Fin 2} (h : s = 1) (y : M) : OTOut M s :=
  h.symm ▸ (y : OTOut M 1)

private theorem expandSimSteps_seqOT_step_head {F : PrimeOrderGroupFamily}
    {H : F.Desc × List Bool → List Bool} {n : ℕ} {d : F.Desc}
    (Sm : (J : Finset (Fin 2)) →
      CoalitionSimulator (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
        (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (simWord : Bool → List Bool → ProbComp PlainTransferWords)
    (k : ℕ) {State Out : Fin 2 → Type}
    (query : Fin (k + 1) → (s : Fin 2) → State s → OTIn (List Bool) s)
    (output : (s : Fin 2) → State s → (Fin (k + 1) → OTOut (List Bool) s) → Out s)
    (st : (i : evalCoal) → State i.val) (ans : Fin (k + 1) → List Bool)
    (hrec : (ProbComp.eval (expandSimSteps
        (fun _ K => composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
          (Sm K) (fun _ => S₂))
        evalCoal (seqOTSteps k
          (State := fun s => State s ×
            (Round.oracle (spec := otSpec (List Bool)) ()
              (Function.Embedding.refl (Fin 2))).Received s)
          (Out := Out) (fun j s st' => query j.succ s st'.fst)
          fun s st' ans' => output s st'.fst (Fin.cons (st'.snd s rfl) ans'))
        (fun i => (st i, (seqOTReceived (k + 1) i.val fun j =>
          otOutCast (Finset.mem_singleton.mp i.property) (ans j)).fst))
        fun i => seqOTReceived k i.val fun j =>
          otOutCast (Finset.mem_singleton.mp i.property) (ans j.succ))).map
        (fun sub => transferWordsOfSeqOT F d k
          (sub ⟨1, Finset.mem_singleton_self 1⟩).fst
          (sub ⟨1, Finset.mem_singleton_self 1⟩).snd) =
      ProbComp.eval ((List.finRange k).mapM fun j =>
        simWord (query j.succ 1 (st ⟨1, Finset.mem_singleton_self 1⟩)) (ans j.succ))) :
    ∀ v : (i : evalCoal) →
        PartyView (OTIn (List Bool))
          (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
            (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
          (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (maskedOTSchedule (F.Carrier d) (List Bool))) i.val,
      ((expandSimSteps
        (fun _ K => composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
          (Sm K) (fun _ => S₂))
        evalCoal (seqOTSteps k
          (State := fun s => State s ×
            (Round.oracle (spec := otSpec (List Bool)) ()
              (Function.Embedding.refl (Fin 2))).Received s)
          (Out := Out)
          (fun j s st' => query j.succ s st'.fst)
          (fun s st' ans' => output s st'.fst (Fin.cons (st'.snd s rfl) ans')))
        (fun i => (st i, (seqOTReceived (k + 1) i.val fun j =>
          otOutCast (Finset.mem_singleton.mp i.property) (ans j)).fst))
        (fun i => (seqOTReceived (k + 1) i.val fun j =>
          otOutCast (Finset.mem_singleton.mp i.property) (ans j)).snd)).eval.bind
        fun a => PMF.pure (transferWordsOfSeqOT F d (k + 1)
          (pushTupleRestrict (Function.Embedding.refl (Fin 2)) evalCoal
            (fun s => (v ⟨s.val, s.property⟩).coins) ⟨1, Finset.mem_singleton_self 1⟩,
            (a ⟨1, Finset.mem_singleton_self 1⟩).fst)
          ((pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) evalCoal
            (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
              (maskedOTSchedule (F.Carrier d) (List Bool)))
            (fun s => (v ⟨s.val, s.property⟩).received) ⟨1, Finset.mem_singleton_self 1⟩).append
            (a ⟨1, Finset.mem_singleton_self 1⟩).snd))) =
      ((List.finRange k).mapM fun j =>
        simWord (query j.succ 1 (st ⟨1, Finset.mem_singleton_self 1⟩)) (ans j.succ)).eval.bind
        fun a => PMF.pure (transferWordsOfMaskedDDH F d
          (v ⟨1, Finset.mem_singleton_self 1⟩).coins
          (v ⟨1, Finset.mem_singleton_self 1⟩).received :: a) := by
  intro v
  have h1 : ∀ a : Schedule.SubCoins (fun _ => Schedule.ComposedCoins
      (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (MaskedOTCoins (F.Carrier d))
      (maskedOTSchedule (F.Carrier d) (List Bool))) (seqBatchOTSchedule k (List Bool)) 1 ×
      (Schedule.compose (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
        (seqBatchOTSchedule k (List Bool))).Received 1,
      transferWordsOfSeqOT F d (k + 1)
        (pushTupleRestrict (Function.Embedding.refl (Fin 2)) evalCoal
          (fun s => (v ⟨s.val, s.property⟩).coins) ⟨1, Finset.mem_singleton_self 1⟩, a.fst)
        ((pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) evalCoal
          (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (maskedOTSchedule (F.Carrier d) (List Bool)))
          (fun s => (v ⟨s.val, s.property⟩).received)
          ⟨1, Finset.mem_singleton_self 1⟩).append a.snd) =
      transferWordsOfMaskedDDH F d (v ⟨1, Finset.mem_singleton_self 1⟩).coins
        (v ⟨1, Finset.mem_singleton_self 1⟩).received :: transferWordsOfSeqOT F d k a.fst a.snd :=
    fun a => (transferWordsOfSeqOT_append F d k _ _ _ _).trans rfl
  have htail : (fun i : evalCoal => (seqOTReceived (k + 1) i.val fun j =>
      otOutCast (Finset.mem_singleton.mp i.property) (ans j)).snd) =
      fun i : evalCoal => seqOTReceived k i.val fun j =>
        otOutCast (Finset.mem_singleton.mp i.property) (ans j.succ) := rfl
  simp only [h1]
  rw [htail, ← hrec]
  simp [pmf_norm]

private theorem expandSimSteps_seqOT_eval {F : PrimeOrderGroupFamily}
    {H : F.Desc × List Bool → List Bool} {n : ℕ} {d : F.Desc}
    (Sm : (J : Finset (Fin 2)) →
      CoalitionSimulator (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
        (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (simWord : Bool → List Bool → ProbComp PlainTransferWords)
    (hsim : ∀ σ y,
      (ProbComp.eval (composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
          (Sm evalCoal) (fun _ => S₂)
          (fun i => (Finset.mem_singleton.mp i.property).symm ▸ (σ : OTIn (List Bool) 1))
          (fun i => (Finset.mem_singleton.mp i.property).symm ▸ (y : OTOut (List Bool) 1)))).map
        (fun v => transferWordsOfMaskedDDH F d
          (v ⟨1, Finset.mem_singleton_self 1⟩).coins
          (v ⟨1, Finset.mem_singleton_self 1⟩).received) =
        ProbComp.eval (simWord σ y))
    (J : Finset (Fin 2)) (hJ : J = evalCoal) :
    ∀ (k : ℕ) {State Out : Fin 2 → Type}
      (query : Fin k → (s : Fin 2) → State s → OTIn (List Bool) s)
      (output : (s : Fin 2) → State s → (Fin k → OTOut (List Bool) s) → Out s)
      (st : (i : J) → State i.val)
      (ans : Fin k → List Bool),
      (ProbComp.eval (expandSimSteps
          (fun _ K => composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
            (Sm K) (fun _ => S₂))
          J (seqOTSteps k query output) st
          (fun i => seqOTReceived k i.val fun j =>
            otOutCast (Finset.mem_singleton.mp (Eq.mp (congrArg (i.val ∈ ·) hJ) i.property))
              (ans j)))).map
        (fun sub => transferWordsOfSeqOT F d k
          (sub ⟨1, hJ ▸ Finset.mem_singleton_self 1⟩).fst
          (sub ⟨1, hJ ▸ Finset.mem_singleton_self 1⟩).snd) =
        ProbComp.eval ((List.finRange k).mapM fun j =>
          simWord (query j 1 (st ⟨1, hJ ▸ Finset.mem_singleton_self 1⟩)) (ans j))
  | 0, _, _, _, _, _, _ => by
    subst hJ
    simp [expandSimSteps, seqOTSteps, transferWordsOfSeqOT, pmf_norm]
  | k + 1, State, Out, query, output, st, ans => by
    subst hJ
    dsimp only [seqOTSteps]
    simp only [expandSimSteps, List.finRange_succ, List.mapM_cons, pmf_norm]
    have hsubJ : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal = evalCoal := by decide
    have hrec := expandSimSteps_seqOT_eval Sm S₂ simWord hsim evalCoal rfl k
      (State := fun s => State s ×
        (Round.oracle (spec := otSpec (List Bool)) () (Function.Embedding.refl (Fin 2))).Received s)
      (Out := Out)
      (fun j s st' => query j.succ s st'.fst)
      (fun s st' ans' => output s st'.fst (Fin.cons (st'.snd s rfl) ans'))
      (fun i => (st i, (seqOTReceived (k + 1) i.val fun j =>
        otOutCast (Finset.mem_singleton.mp i.property) (ans j)).fst))
      (fun j => ans j.succ)
    simp only [pmf_norm, List.mapM_map, Function.comp_def] at hrec ⊢
    rw [eval_coalSim_congr (fun J => composeSim
      (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)) (Sm J) (fun _ => S₂)) hsubJ]
    simp_rw [expandSimSteps_seqOT_step_head Sm S₂ simWord k query output st ans hrec]
    have hhead : PMF.map (fun v => transferWordsOfMaskedDDH F d
        (v ⟨1, Finset.mem_singleton_self 1⟩).coins
        (v ⟨1, Finset.mem_singleton_self 1⟩).received)
        (composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)) (Sm evalCoal)
          (fun _ => S₂)
          (fun i => query 0 i.val (st ⟨(Function.Embedding.refl (Fin 2)) i.val, i.property⟩))
          fun i => (seqOTReceived (k + 1) ((Function.Embedding.refl (Fin 2)) i.val) fun j =>
            otOutCast (Finset.mem_singleton.mp i.property) (ans j)).fst i.val rfl).eval =
        (simWord (query 0 1 (st ⟨1, Finset.mem_singleton_self 1⟩)) (ans 0)).eval := by
      refine (congrArg (PMF.map _) (congrArg ProbComp.eval (congr (congrArg
        (composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
          (Sm evalCoal) (fun _ => S₂)) ?_) ?_))).trans
        (hsim (query 0 1 (st ⟨1, Finset.mem_singleton_self 1⟩)) (ans 0)) <;>
        · funext ⟨u, hu⟩
          obtain rfl : u = 1 := Finset.mem_singleton.mp hu
          rfl
    have hmap : ∀ {α β γ : Type} (P : PMF α) (f : α → β) (g : β → PMF γ),
        P.bind (fun v => g (f v)) = (P.map f).bind g := fun P f g => by simp [pmf_norm]
    exact (hmap _ _ fun x => ((List.finRange k).mapM fun j =>
        simWord (query j.succ 1 (st ⟨1, Finset.mem_singleton_self 1⟩)) (ans j.succ)).eval.bind
        fun a => PMF.pure (x :: a)).trans
      (congrArg (·.bind fun x => ((List.finRange k).mapM fun j =>
        simWord (query j.succ 1 (st ⟨1, Finset.mem_singleton_self 1⟩)) (ans j.succ)).eval.bind
        fun a => PMF.pure (x :: a)) hhead)

/-! ### Word-level view helper for `Yao.protocol` and evaluator simulator PPT -/

private def evalSimGMsg (N g : ℕ) (V : PrvView) : Message :=
  let tokens := BitString.listRows N (V.input.length / N) V.input
  ⟨V.fn, tokens.take g, V.decInfo⟩

private def evalSimTokens (N g : ℕ) (V : PrvView) : List (List Bool) :=
  let tokens := BitString.listRows N (V.input.length / N) V.input
  tokens.drop g

@[local fun_prop]
private theorem evalSimGMsg_polyTime {γ : Type} {enc : γ ↪ List Bool} {N g : γ → ℕ}
    {V : γ → PrvView} (hN : ComputableInPolyTime N enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary)
    (hV : ComputableInPolyTime V enc encPrvView) :
    ComputableInPolyTime (fun a => evalSimGMsg (N a) (g a) (V a)) enc encMessage := by
  polytime [evalSimGMsg]

@[local fun_prop]
private theorem evalSimTokens_polyTime {γ : Type} {enc : γ ↪ List Bool} {N g : γ → ℕ}
    {V : γ → PrvView} (hN : ComputableInPolyTime N enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary)
    (hV : ComputableInPolyTime V enc encPrvView) :
    ComputableInPolyTime (fun a => evalSimTokens (N a) (g a) (V a)) enc (encList encBits) := by
  polytime [evalSimTokens]

private noncomputable def simSeqTransfersWord (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n msgLen len : ℕ) (d : F.Desc)
    (x₁ : List Bool) (tokens : List (List Bool)) : ProbComp (List PlainTransferWords) :=
  (List.range len).mapM fun t =>
    simMaskedDDHTransferWords F H n msgLen d (x₁.getD t false) (tokens.getD t [])

private theorem isPPTOn_simSeqTransfersWord {α : Type} {enc : α ↪ List Bool}
    (F : PrimeOrderGroupFamily) {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    {n msgLen len : α → ℕ} {d : α → F.Desc} {x₁ : α → List Bool}
    {tokens : α → List (List Bool)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hmsg : ComputableInPolyTime msgLen enc encUnary)
    (hlen : ComputableInPolyTime len enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hx : ComputableInPolyTime x₁ enc encBits)
    (htok : ComputableInPolyTime tokens enc (encList encBits)) :
    IsPPTOn enc (encList encPlainTransferWords) fun a =>
      simSeqTransfersWord F H (n a) (msgLen a) (len a) (d a) (x₁ a) (tokens a) := by
  unfold simSeqTransfersWord
  refine IsPPTOn.mapMWith ?_ (ComputableInPolyTime.unary_range' hlen)
  have ha := ComputableInPolyTime.fst enc encUnary
  have ht := ComputableInPolyTime.snd enc encUnary
  refine isPPTOn_simMaskedDDHTransferWords F hH (hn.comp ha) (hmsg.comp ha) (hd.comp ha)
    (ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.bitsToList.comp (hx.comp ha))
      ht false)
    (ComputableInPolyTime.listGetDWithInput (htok.comp ha) ht [])

private theorem simSeqTransfersWord_eq_finRange {F : PrimeOrderGroupFamily}
    {H : F.Desc × List Bool → List Bool} (n msgLen : ℕ) :
    ∀ (len : ℕ) (d : F.Desc) (x₁ : BitString len) (tokens : List (List Bool)) (g : ℕ),
      simSeqTransfersWord F H n msgLen len d (List.ofFn x₁) (tokens.drop g) =
        (List.finRange len).mapM fun j =>
          simMaskedDDHTransferWords F H n msgLen d (x₁ j) (tokens.getD (g + j.val) [])
  | 0, d, x₁, tokens, g => by
    simp [simSeqTransfersWord]
  | len + 1, d, x₁, tokens, g => by
    have hdrop (k t : ℕ) : (tokens.drop k).getD t [] = tokens.getD (k + t) [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    have h0 : (List.ofFn x₁).getD 0 false = x₁ 0 := by simp [List.ofFn_succ]
    rw [simSeqTransfersWord, List.range_succ_eq_map, List.mapM_cons,
      List.finRange_succ, List.mapM_cons, List.mapM_map, List.mapM_map]
    simp only [Function.comp_def, h0, hdrop g 0, Fin.val_zero, add_zero]
    refine congrArg (Bind.bind _) (funext fun hd => ?_)
    refine congrArg (fun rest : ProbComp (List PlainTransferWords) =>
      rest >>= fun tl => pure (hd :: tl)) ?_
    have h1 : ∀ t, (List.ofFn x₁).getD (t + 1) false =
        (List.ofFn fun j : Fin len => x₁ j.succ).getD t false := fun t => by
      simp [List.ofFn_succ]
    have ih := simSeqTransfersWord_eq_finRange (H := H) n msgLen len d (fun j => x₁ j.succ)
      tokens (g + 1)
    simp only [simSeqTransfersWord, hdrop (g + 1)] at ih
    have hR : (List.finRange len).mapM (fun j =>
        simMaskedDDHTransferWords F H n msgLen d (x₁ j.succ) (tokens.getD (g + j.succ.val) [])) =
        (List.finRange len).mapM (fun j => simMaskedDDHTransferWords F H n msgLen d
          (x₁ j.succ) (tokens.getD (g + 1 + j.val) [])) := by
      congr 1
      funext j
      simp only [Fin.val_succ, show g + (j.val + 1) = g + 1 + j.val from by omega]
    rw [hR, ← ih]
    refine congrArg (fun f : ℕ → ProbComp PlainTransferWords => (List.range len).mapM f)
      (funext fun t => ?_)
    rw [h1, hdrop g, show g + (t + 1) = g + 1 + t from by omega]

private theorem kdfDDHProbViewWords_push_one_eq {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (n : ℕ) (d : F.Desc) (x₁ : BitString (c n).evaluatorLen) (gMsg : Message)
    (_hsubJ : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal = evalCoal)
    (hmem1 : (1 : Fin 2) ∈ subCoalition (Function.Embedding.refl (Fin 2)) evalCoal)
    (sub : (s : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal) →
      Schedule.SubCoins _ (seqBatchOTSchedule (c n).evaluatorLen (List Bool)) s.val ×
        (Schedule.compose _ (seqBatchOTSchedule (c n).evaluatorLen (List Bool))).Received s.val)
    (r_last : Schedule.Received [Round.message 1 0 (List Bool)] 1) :
    kdfDDHProbViewWords Gs F H c n d 1
        ⟨x₁, ((), pushTupleRestrict (Function.Embedding.refl (Fin 2)) evalCoal
          (fun t => ((), (sub t).fst)) ⟨1, Finset.mem_singleton_self 1⟩, ()),
          (fun _ => gMsg, Schedule.Received.append
            (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) evalCoal
              (Schedule.compose
                (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
                  (maskedOTSchedule (F.Carrier d) (List Bool)))
                (seqBatchOTSchedule (c n).evaluatorLen (List Bool)))
              (fun t => (sub t).snd) ⟨1, Finset.mem_singleton_self 1⟩)
            r_last)⟩ =
      evalViewWordsFromTransfers (List.ofFn x₁) gMsg
        (transferWordsOfSeqOT F d (c n).evaluatorLen
          (sub ⟨1, hmem1⟩).fst (sub ⟨1, hmem1⟩).snd) := by
  let g : F.Carrier d ↪ List Bool := ⟨F.encode d, F.encode_injective d⟩
  let eSub : (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
      (maskedOTSchedule (F.Carrier d) (List Bool))).MessageEncodings :=
    Schedule.MessageEncodings.append _
      (Schedule.MessageEncodings.embed _ _
        (g, encProd g g, encProd (encProd g g) (encProd g g), ()))
      (encProd encBits encBits, ())
  have hvw := kdfDDHProbViewWords_one_eq F H c n d x₁ gMsg
    (sub ⟨1, hmem1⟩).fst (sub ⟨1, hmem1⟩).snd r_last
  have hrecv := receivedWords_pushScheduleReceivedRestrict_refl evalCoal 1
    (Finset.mem_singleton_self 1) hmem1
    (Schedule.compose
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (seqBatchOTSchedule (c n).evaluatorLen (List Bool)))
    (seqBatchOTMessageEncodings eSub (c n).evaluatorLen) (fun t => (sub t).snd)
  rw [← hvw]
  change PlainViewWords.mk (List.ofFn x₁)
      (kdfDDHProbCoinsEnc Gs F H c n d 1
        ((), pushTupleRestrict (Function.Embedding.refl (Fin 2)) evalCoal
          (fun t => ((), (sub t).fst)) ⟨1, Finset.mem_singleton_self 1⟩, ()))
      (Schedule.receivedWords _ (kdfDDHProbMessageEncodings Gs F H c n d)
        (fun _ => gMsg, Schedule.Received.append
          (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) evalCoal
            (Schedule.compose
              (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
                (maskedOTSchedule (F.Carrier d) (List Bool)))
              (seqBatchOTSchedule (c n).evaluatorLen (List Bool)))
            (fun t => (sub t).snd) ⟨1, Finset.mem_singleton_self 1⟩)
          r_last)) =
    PlainViewWords.mk (List.ofFn x₁)
      (kdfDDHProbCoinsEnc Gs F H c n d 1
        ((), fun s hs => (show s = 1 from hs).symm ▸ ((), (sub ⟨1, hmem1⟩).fst), ()))
      (Schedule.receivedWords _ (kdfDDHProbMessageEncodings Gs F H c n d)
        (fun _ => gMsg, Schedule.Received.append
          (embedReflReceived _ (seqBatchOTMessageEncodings eSub (c n).evaluatorLen)
            (sub ⟨1, hmem1⟩).snd)
          r_last))
  refine congr (congrArg (PlainViewWords.mk (List.ofFn x₁)) ?_) ?_
  · refine congrArg (kdfDDHProbCoinsEnc Gs F H c n d 1) (Prod.ext rfl (Prod.ext ?_ rfl))
    funext s hs
    exact pushTupleRestrict_refl
      (T := fun s => Unit × Schedule.SubCoins
        (fun _ => Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
        (seqBatchOTSchedule (c n).evaluatorLen (List Bool)) s)
      (fun t => ((), (sub t).fst)) 1 (Finset.mem_singleton_self 1) hmem1 s hs
  · have heSub : eSub = (g, encProd g g, encProd (encProd g g) (encProd g g),
        encProd encBits encBits, ()) := rfl
    change Schedule.receivedWords
        (Round.message (spec := noOracleSpec) 0 1 Message :: _)
        (encMessage, Schedule.MessageEncodings.append _
          (Schedule.MessageEncodings.embed _ _ _) _) _ =
      Schedule.receivedWords
        (Round.message (spec := noOracleSpec) 0 1 Message :: _)
        (encMessage, Schedule.MessageEncodings.append _
          (Schedule.MessageEncodings.embed _ _ _) _) _
    simp only [Schedule.receivedWords, dite_true, List.cons.injEq, true_and]
    rw [heSub, Schedule.receivedWords_append, Schedule.receivedWords_append,
      receivedWords_embedRefl, ← heSub, hrecv]

private theorem expandSimSteps_seqOT_eval_congr {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (xn : ℕ) (xd : F.Desc)
    (st₁ st₂ : (i : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal) →
      (batchOTSpec (c xn).evaluatorLen (List Bool)).Query () i.val × Unit)
    (ans₁ ans₂ : (i : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal) →
      (seqBatchOTSchedule (c xn).evaluatorLen (List Bool)).Received i.val)
    (hst : st₁ = st₂) (hans : ans₁ = ans₂) :
    (expandSimSteps
      (fun _ J => composeSim (maskedOT (F.kdfMask H xd) (F.kdfMask H xd) (F.kdfPadsProb xn xd))
        (Sm xn xd J) (fun _ => S₂ xn xd))
      (subCoalition (Function.Embedding.refl (Fin 2)) evalCoal)
      (seqOTSteps (c xn).evaluatorLen
        (State := fun s => (batchOTSpec (c xn).evaluatorLen (List Bool)).Query () s × Unit)
        (Out := fun s => (batchOTSpec (c xn).evaluatorLen (List Bool)).Answer () s)
        (fun j s st => batchOTQueryAt j s st.fst)
        fun s _ ans => batchOTAnswerOfRounds s ans) st₁ ans₁).eval =
    (expandSimSteps
      (fun _ J => composeSim (maskedOT (F.kdfMask H xd) (F.kdfMask H xd) (F.kdfPadsProb xn xd))
        (Sm xn xd J) (fun _ => S₂ xn xd))
      (subCoalition (Function.Embedding.refl (Fin 2)) evalCoal)
      (seqOTSteps (c xn).evaluatorLen
        (State := fun s => (batchOTSpec (c xn).evaluatorLen (List Bool)).Query () s × Unit)
        (Out := fun s => (batchOTSpec (c xn).evaluatorLen (List Bool)).Answer () s)
        (fun j s st => batchOTQueryAt j s st.fst)
        fun s _ ans => batchOTAnswerOfRounds s ans) st₂ ans₂).eval := by
  subst hst hans
  rfl

private theorem eval_expandSimSteps_kdfDDHProb_enc {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (xn : ℕ) (xd : F.Desc)
    (hSm : Sm xn xd {1} = maskedOTReceiverSim (F.kdfMask H xd) (F.kdfPadsProb xn xd)
      (BitString.sampleList (msgLen xn)))
    (hS₂ : S₂ xn xd {1} = F.ddhOTReceiverSimProb xn xd)
    (x₁ : Input (c xn) 1)
    (V : PrvView) :
    (ProbComp.eval (expandSimSteps
        (fun _ J => composeSim (seqBatchOT (c xn).evaluatorLen (List Bool))
          (seqBatchOTSim (c xn).evaluatorLen (List Bool) J)
          (fun _ J => composeSim
            (maskedOT (F.kdfMask H xd) (F.kdfMask H xd) (F.kdfPadsProb xn xd))
            (Sm xn xd J) (fun _ => S₂ xn xd)))
        evalCoal (protocol Gs xn (c xn)).steps
        (fun i => (Finset.mem_singleton.mp i.property).symm ▸ (x₁, ()))
        (fun i => (Finset.mem_singleton.mp i.property).symm ▸
          (viewOfPrvView (c xn) x₁ V).received))).map
        (fun sub => (kdfDDHProbEncoding Gs F H c).view.encCoalition xn xd {1} fun i =>
          ⟨(Finset.mem_singleton.mp i.property).symm ▸ x₁,
            ((Finset.mem_singleton.mp i.property).symm ▸ (), (sub i).fst),
            (sub i).snd⟩) =
      (simSeqTransfersWord F H xn (msgLen xn) (c xn).evaluatorLen
          xd (List.ofFn x₁) (evalSimTokens (Gs.inLen (c xn).fn) (c xn).garblerLen V)).eval.map
        (fun ts => encPi encBits fun (_ : evalCoal) =>
          encPlainViewWords (evalViewWordsFromTransfers (List.ofFn x₁)
            (evalSimGMsg (Gs.inLen (c xn).fn) (c xn).garblerLen V) ts)) := by
  simp only [composeSim, protocol, expandSimSteps, seqBatchOT, seqBatchOTSim, batchOTRoundAnswers,
    pmf_norm]
  have hsubJ : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal = evalCoal := by decide
  have hmem1 : (1 : Fin 2) ∈ subCoalition (Function.Embedding.refl (Fin 2)) evalCoal := by decide
  have hi : ∀ i : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal, i.val = 1 := fun i =>
    Finset.mem_singleton.mp (Eq.mp (congrArg (i.val ∈ ·) hsubJ) i.property)
  have hsub := expandSimSteps_seqOT_eval (Sm xn xd) (S₂ xn xd)
    (simMaskedDDHTransferWords F H xn (msgLen xn) xd)
    (fun σ y => by
      convert transferWords_maskedOT_ddhOT_sim F H xn (msgLen xn) xd
        (Sm xn xd) (S₂ xn xd) hSm hS₂ σ y using 2)
    (subCoalition (Function.Embedding.refl (Fin 2)) evalCoal) hsubJ (c xn).evaluatorLen
    (State := fun s => (batchOTSpec (c xn).evaluatorLen (List Bool)).Query () s × Unit)
    (fun j s st => batchOTQueryAt j s st.fst)
    (fun s _ ans => batchOTAnswerOfRounds s ans)
    (fun i => (transferQuery Gs xn (c xn) i.val
      (((hi i).symm ▸ x₁, (hi i).symm ▸ ()),
        (hi i).symm ▸ fun _ => evalSimGMsg (Gs.inLen (c xn).fn) (c xn).garblerLen V), ()))
    (fun j => (BitString.listRows (Gs.inLen (c xn).fn)
      (V.input.length / Gs.inLen (c xn).fn) V.input).getD ((c xn).garblerLen + j.val) [])
  simp only [pmf_norm] at hsub ⊢
  have hrhs : (simSeqTransfersWord F H xn (msgLen xn) (c xn).evaluatorLen
      xd (List.ofFn x₁) (evalSimTokens (Gs.inLen (c xn).fn) (c xn).garblerLen V)).eval =
      ((List.finRange (c xn).evaluatorLen).mapM fun j =>
        simMaskedDDHTransferWords F H xn (msgLen xn) xd
          (batchOTQueryAt j 1 (transferQuery Gs xn (c xn) 1
            ((x₁, ()), fun _ => evalSimGMsg (Gs.inLen (c xn).fn) (c xn).garblerLen V)))
          ((BitString.listRows (Gs.inLen (c xn).fn)
            (V.input.length / Gs.inLen (c xn).fn) V.input).getD
              ((c xn).garblerLen + j.val) [])).eval := by
    dsimp only [evalSimTokens]
    rw [simSeqTransfersWord_eq_finRange (x₁ := x₁)]
    congr 2
  rw [hrhs, ← hsub]
  simp only [pmf_norm]
  have hb : ∀ {α β : Type} {p₁ p₂ : PMF α} {f₁ f₂ : α → PMF β},
      p₁ = p₂ → (∀ a, f₁ a = f₂ a) → p₁.bind f₁ = p₂.bind f₂ := by
    rintro _ _ _ _ _ _ rfl h
    exact congrArg (PMF.bind _) (funext h)
  refine hb ?_ (fun sub => congrArg PMF.pure ?_)
  · refine expandSimSteps_seqOT_eval_congr F H c Sm S₂ xn xd _ _ _ _ ?_ ?_ <;>
      · funext ⟨u, hu⟩
        obtain rfl : u = 1 := hi ⟨u, hu⟩
        rfl
  · rw [(kdfDDHProbEncoding Gs F H c).view.encCoalition_singleton xn xd 1]
    refine congrArg (encPi encBits) (funext fun _ => congrArg encPlainViewWords ?_)
    exact kdfDDHProbViewWords_push_one_eq F H c xn xd x₁
      (evalSimGMsg (Gs.inLen (c xn).fn) (c xn).garblerLen V) hsubJ hmem1 sub
      (fun h => absurd h (by decide), ())

private theorem eval_kdfDDHProbSim_evaluator {Fn Λ : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params Gs) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (T₁ : (n : ℕ) → (I : Finset (Fin 2)) →
      CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (n : ℕ) (d : F.Desc)
    (hT₁ : T₁ n {1} = evaluatorSim Gs Φ S n (c n))
    (hSm : Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (x : SimInput (kdfDDHProbFamily Gs F H c) {1})
    (hsec : x.secParam = n) (hdesc : x.desc = d) :
    (ProbComp.eval ((kdfDDHProbSim F H c T₁ Sm S₂ {1}) x.secParam x.desc x.inputs x.outputs)).map
        (fun v => (kdfDDHProbEncoding Gs F H c).view.encCoalition x.secParam x.desc {1} v) =
      ProbComp.eval (do
        let V ← S x.secParam (x.outputs ⟨1, Finset.mem_singleton_self 1⟩) (Φ.phi (c x.secParam).fn)
        let ts ← simSeqTransfersWord F H x.secParam (msgLen x.secParam) (c x.secParam).evaluatorLen
          x.desc (List.ofFn (x.inputs ⟨1, Finset.mem_singleton_self 1⟩))
          (evalSimTokens (Gs.inLen (c x.secParam).fn) (c x.secParam).garblerLen V)
        pure (encPi encBits fun (_ : evalCoal) =>
          encPlainViewWords (evalViewWordsFromTransfers
            (List.ofFn (x.inputs ⟨1, Finset.mem_singleton_self 1⟩))
            (evalSimGMsg (Gs.inLen (c x.secParam).fn) (c x.secParam).garblerLen V) ts))) := by
  rcases x with ⟨xn, xd, xin, xout⟩
  dsimp only at hsec hdesc
  subst hsec hdesc
  dsimp only [kdfDDHProbFamily, Yao.family] at xin xout
  simp only [kdfDDHProbSim, composeSim, hT₁, evaluatorSim, singletonView, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun V => ?_)
  have hsim := eval_expandSimSteps_kdfDDHProb_enc F H msgLen c Sm S₂ xn xd hSm hS₂
    (xin ⟨1, Finset.mem_singleton_self 1⟩) V
  simp only [pmf_norm] at hsim ⊢
  have hb : ∀ {α β : Type} {p₁ p₂ : PMF α} {f₁ f₂ : α → PMF β},
      p₁ = p₂ → (∀ a, f₁ a = f₂ a) → p₁.bind f₁ = p₂.bind f₂ := by
    rintro _ _ _ _ _ _ rfl h
    exact congrArg (PMF.bind _) (funext h)
  refine (hb ?_ fun sub => congrArg PMF.pure ?_).trans hsim
  · congr 2 <;> funext ⟨u, hu⟩ <;> obtain rfl : u = 1 := Finset.mem_singleton.mp hu <;> rfl
  · refine congrArg ((kdfDDHProbEncoding Gs F H c).view.encCoalition xn xd {1}) ?_
    funext ⟨u, hu⟩
    obtain rfl : u = 1 := Finset.mem_singleton.mp hu
    rfl

/-- **The corrupted-evaluator simulator family `kdfDDHProbSim` is uniform strict PPT** for
`kdfDDHProbEncoding`, when `c`, `H`, `msgLen`, `Gs.inLen`, and `Φ.phi` are computable in
polynomial time and `S` is a uniform strict PPT garbling simulator. -/
private theorem isPPTOn_evalSimWords {Fn Λ : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool}
    (F : PrimeOrderGroupFamily) {H : F.Desc × List Bool → List Bool}
    {msgLen : ℕ → ℕ} {c : ℕ → Params Gs} {Φ : SideInfo Fn Λ} {S : ℕ → PrvSimulator Λ}
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hΦ : ComputableInPolyTime Φ.phi encFn encΛ)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsg : ComputableInPolyTime msgLen encUnary encUnary)
    (hS : IsPPTOn (encProd encUnary (encProd encBits encΛ)) encPrvView
      (fun (k, y, φ) => S k y φ)) :
    IsPPTOn (encSimInput (I := {1}) (kdfDDHProbEncoding Gs F H c)) encBits (fun x => do
      let V ← S x.secParam (x.outputs ⟨1, Finset.mem_singleton_self 1⟩) (Φ.phi (c x.secParam).fn)
      let ts ← simSeqTransfersWord F H x.secParam (msgLen x.secParam)
        (c x.secParam).evaluatorLen x.desc
        (List.ofFn (x.inputs ⟨1, Finset.mem_singleton_self 1⟩))
        (evalSimTokens (Gs.inLen (c x.secParam).fn) (c x.secParam).garblerLen V)
      return encPi encBits fun (_ : evalCoal) =>
        encPlainViewWords (evalViewWordsFromTransfers
          (List.ofFn (x.inputs ⟨1, Finset.mem_singleton_self 1⟩))
          (evalSimGMsg (Gs.inLen (c x.secParam).fn) (c x.secParam).garblerLen V) ts)) := by
  let E := kdfDDHProbEncoding Gs F H c
  let encIn := encSimInput (I := {1}) E
  have hx₁ : ComputableInPolyTime (fun x : SimInput (kdfDDHProbFamily Gs F H c) {1} =>
      E.input.rep x.secParam x.desc 1 (x.inputs ⟨1, Finset.mem_singleton_self 1⟩))
      encIn encBits :=
    E.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime E .id')
      ⟨1, Finset.mem_singleton_self 1⟩
  have hy : ComputableInPolyTime (fun x : SimInput (kdfDDHProbFamily Gs F H c) {1} =>
      E.output.rep x.secParam x.desc 1 (x.outputs ⟨1, Finset.mem_singleton_self 1⟩))
      encIn encBits :=
    E.output.encCoalition_apply_polyTime (encSimInput_outputs_polyTime E .id')
      ⟨1, Finset.mem_singleton_self 1⟩
  have hV : IsPPTOn encIn encPrvView (fun x =>
      S x.secParam (x.outputs ⟨1, Finset.mem_singleton_self 1⟩) (Φ.phi (c x.secParam).fn)) :=
    hS.preprocess (prepare := fun x : SimInput (kdfDDHProbFamily Gs F H c) {1} =>
        (x.secParam, x.outputs ⟨1, Finset.mem_singleton_self 1⟩, Φ.phi (c x.secParam).fn))
      ((encSimInput_secParam_polyTime E .id').prod
        (hy.prod (hΦ.comp (encParams_fn_polyTime (hc.comp
          (encSimInput_secParam_polyTime E .id'))))))
  refine hV.bind_with ?_
  have hk := (encSimInput_secParam_polyTime E .id').comp (.fst encIn encPrvView)
  have hts := isPPTOn_simSeqTransfersWord F hH (hn := hk) (hmsg := hmsg.comp hk)
    (hlen := encParams_evaluatorLen_polyTime (hc.comp hk) hinLen)
    (hd := (encSimInput_desc_polyTime E .id').comp (.fst encIn encPrvView))
    (hx := hx₁.comp (.fst encIn encPrvView))
    (htok := evalSimTokens_polyTime (hinLen.comp (encParams_fn_polyTime (hc.comp hk)))
      (encParams_garblerLen_polyTime (hc.comp hk)) (.snd encIn encPrvView))
  have ha := ComputableInPolyTime.fst encIn encPrvView
  have hpa := ComputableInPolyTime.fst (encProd encIn encPrvView)
    (encList encPlainTransferWords)
  have hx' : ComputableInPolyTime (fun q : (SimInput (kdfDDHProbFamily Gs F H c) {1} × PrvView) ×
      List PlainTransferWords => List.ofFn (q.fst.fst.inputs ⟨1, Finset.mem_singleton_self 1⟩))
      (encProd (encProd encIn encPrvView) (encList encPlainTransferWords)) encBits :=
    hx₁.comp (ha.comp hpa)
  have hmsg' := evalSimGMsg_polyTime
    (hinLen.comp (encParams_fn_polyTime (hc.comp ((encSimInput_secParam_polyTime E .id').comp
      (ha.comp hpa)))))
    (encParams_garblerLen_polyTime (hc.comp ((encSimInput_secParam_polyTime E .id').comp
      (ha.comp hpa))))
    ((ComputableInPolyTime.snd encIn encPrvView).comp hpa)
  exact hts.bind_with (ComputableInPolyTime.isPPTOn (ComputableInPolyTime.encoding_comp
    (ComputableInPolyTime.pi fun (_ : evalCoal) =>
      ComputableInPolyTime.encoding_comp
        (evalViewWordsFromTransfers_polyTime hx' hmsg' (.snd _ _)))))

/-- **Certified evaluator simulator** for `kdfDDHProbFamily`: the composed simulator
`kdfDDHProbSim F H c T₁ Sm S₂ {1}` is uniform strict PPT whenever `Gs.inLen`, `Φ.phi`, `c`, `H`, and
`msgLen` are computable in polynomial time, `S` is a uniform strict PPT garbling simulator, and
`T₁`, `Sm`, `S₂` instantiate the evaluator/receiver simulators. -/
theorem isPPT_kdfDDHProbSim_evaluator {Fn Λ : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool}
    (F : PrimeOrderGroupFamily) {H : F.Desc × List Bool → List Bool}
    {msgLen : ℕ → ℕ} {c : ℕ → Params Gs} {Φ : SideInfo Fn Λ} {S : ℕ → PrvSimulator Λ}
    (T₁ : (n : ℕ) → (I : Finset (Fin 2)) →
      CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hT₁ : ∀ n, T₁ n {1} = evaluatorSim Gs Φ S n (c n))
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hΦ : ComputableInPolyTime Φ.phi encFn encΛ)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsg : ComputableInPolyTime msgLen encUnary encUnary)
    (hS : IsPPTOn (encProd encUnary (encProd encBits encΛ)) encPrvView
      (fun (k, y, φ) => S k y φ)) :
    (kdfDDHProbSim F H c T₁ Sm S₂ {1}).IsPPT (kdfDDHProbEncoding Gs F H c) := by
  have hprog := isPPTOn_evalSimWords F hinLen hΦ hc hH hmsg hS
  refine isPPTOn_iff_encoded.mpr (hprog.congr fun x => ?_)
  simp only [ProbComp.eval_map, PMF.map_comp]
  exact (eval_kdfDDHProbSim_evaluator F H msgLen c Φ S T₁ Sm S₂ x.secParam x.desc
    (hT₁ x.secParam) (hSm x.secParam x.desc) (hS₂ x.secParam x.desc) x rfl rfl).symm

/-! ### Certified `prv.sim` adversary reduction for `kdfDDHProbEnvToPrvSim` -/

/-- What `kdfDDHProbEnvToPrvSimWord` keeps between its choosing and guessing stages: the group
description, the environment's state, the evaluator's input word and the function output. -/
structure KdfDDHPrvSimState (F : PrimeOrderGroupFamily) where
  /-- The group description. -/
  desc : F.Desc
  /-- The environment's state. -/
  envState : List Bool
  /-- The evaluator's input word. -/
  evalInput : List Bool
  /-- The circuit's output word. -/
  output : List Bool

/-- Encoding of `KdfDDHPrvSimState`. -/
enc_structure encKdfDDHPrvSimState (F : PrimeOrderGroupFamily) : KdfDDHPrvSimState F where
  desc : F.encDesc, envState : encBits, evalInput : encBits, output : encBits

@[local fun_prop]
private theorem kdfDDHPrvSimState_mk_polyTime {F : PrimeOrderGroupFamily} {γ : Type}
    {enc : γ ↪ List Bool} {d : γ → F.Desc} {st x₁ out : γ → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hst : ComputableInPolyTime st enc encBits)
    (hx₁ : ComputableInPolyTime x₁ enc encBits) (hout : ComputableInPolyTime out enc encBits) :
    ComputableInPolyTime (fun a => (⟨d a, st a, x₁ a, out a⟩ : KdfDDHPrvSimState F))
      enc (encKdfDDHPrvSimState F) := by
  polytime

@[local fun_prop]
private theorem optionPrvView_getD_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {V? : γ → Option PrvView}
    (hV : ComputableInPolyTime V? enc (encSilentOption encPrvView)) :
    ComputableInPolyTime (fun a => (V? a).getD ⟨[], [], []⟩) enc encPrvView := by
  polytime

@[local fun_prop]
private theorem kdfDDHPrvSimState_desc_polyTime {F : PrimeOrderGroupFamily} {γ : Type}
    {enc : γ ↪ List Bool} {s : γ → KdfDDHPrvSimState F}
    (hs : ComputableInPolyTime s enc (encKdfDDHPrvSimState F)) :
    ComputableInPolyTime (fun a => (s a).desc) enc F.encDesc := by
  polytime

@[local fun_prop]
private theorem kdfDDHPrvSimState_envState_polyTime {F : PrimeOrderGroupFamily} {γ : Type}
    {enc : γ ↪ List Bool} {s : γ → KdfDDHPrvSimState F}
    (hs : ComputableInPolyTime s enc (encKdfDDHPrvSimState F)) :
    ComputableInPolyTime (fun a => (s a).envState) enc encBits := by
  polytime

@[local fun_prop]
private theorem kdfDDHPrvSimState_evalInput_polyTime {F : PrimeOrderGroupFamily} {γ : Type}
    {enc : γ ↪ List Bool} {s : γ → KdfDDHPrvSimState F}
    (hs : ComputableInPolyTime s enc (encKdfDDHPrvSimState F)) :
    ComputableInPolyTime (fun a => (s a).evalInput) enc encBits := by
  polytime

@[local fun_prop]
private theorem kdfDDHPrvSimState_output_polyTime {F : PrimeOrderGroupFamily} {γ : Type}
    {enc : γ ↪ List Bool} {s : γ → KdfDDHPrvSimState F}
    (hs : ComputableInPolyTime s enc (encKdfDDHPrvSimState F)) :
    ComputableInPolyTime (fun a => (s a).output) enc encBits := by
  polytime

@[local fun_prop]
private theorem bits_pad_take_polyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => (p.1 ++ List.replicate p.2 false).take p.2)
      (encProd encBits encUnary) encBits := by
  polytime

/-- Certified-type word-state `prv.sim` adversary equivalent to `kdfDDHProbEnvToPrvSim`
(Stage B1 of #5293 / #6045). Its state type `KdfDDHPrvSimState F` does not depend on `n`, so it
receives a uniform strict-PPT certificate `isPPT_kdfDDHProbEnvToPrvSimWord` without altering any
underlying distribution. -/
@[expose] noncomputable def kdfDDHProbEnvToPrvSimWord {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1}) (n : ℕ) :
    PrvSimAdversary Fn (KdfDDHPrvSimState F) where
  choose _ := do
    let d ← setup n
    let ch ← Z.choose n d
    return (⟨(c n).fn, circuitInput ch.inputs⟩,
      ⟨d, ch.state, List.ofFn (ch.inputs 1), Gs.ev (c n).fn (circuitInput ch.inputs)⟩)
  guess st V? :=
    let x₁ : BitString (c n).evaluatorLen := BitString.ofList _ st.evalInput
    let xin : (i : Fin 2) → Input (c n) i :=
      Fin.cases (motive := Input (c n)) (fun _ => false) (fun _ => x₁)
    composeDistinguisher (protocol Gs n (c n))
      (fun _ J => composeSim (seqBatchOT (c n).evaluatorLen (List Bool))
        (seqBatchOTSim (c n).evaluatorLen (List Bool) J)
        (fun _ J => composeSim
          (maskedOT (F.kdfMask H st.desc) (F.kdfMask H st.desc) (F.kdfPadsProb n st.desc))
          (Sm n st.desc J) (fun _ => S₂ n st.desc)))
      {1} xin (fun r => Z.guess n st.desc st.envState (r.fst, fun _ => st.output))
      (singletonView (viewOfPrvView (c n) x₁ (V?.getD ⟨[], [], []⟩)), fun _ => st.output)

/-- Replacing the input family passed to `composeDistinguisher` on `Yao.protocol` at coalition
`{1}` by any family agreeing on party `1` preserves the distribution. -/
private theorem composeDistinguisher_evalCoal_congr_input {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
    (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (n : ℕ) (d : F.Desc) (x₁ x₂ : (i : Fin 2) → Input (c n) i) (hx : x₁ 1 = x₂ 1)
    (v : (i : evalCoal) → PartyView (Input (c n)) Coins (schedule (c n)) i.val)
    (y : (i : Fin 2) → List Bool)
    {D₁ D₂ : ((i : evalCoal) → PartyView (Input (c n)) _ _ i.val) × ((i : Fin 2) → List Bool) →
      ProbComp Bool}
    (hD : ∀ r, D₁ (r, y) = D₂ (r, y)) :
    composeDistinguisher (protocol Gs n (c n))
      (fun _ J => composeSim (seqBatchOT (c n).evaluatorLen (List Bool))
        (seqBatchOTSim (c n).evaluatorLen (List Bool) J)
        (fun _ J => composeSim
          (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
          (Sm n d J) (fun _ => S₂ n d)))
      {1} x₁ D₁ (v, y) =
    composeDistinguisher (protocol Gs n (c n))
      (fun _ J => composeSim (seqBatchOT (c n).evaluatorLen (List Bool))
        (seqBatchOTSim (c n).evaluatorLen (List Bool) J)
        (fun _ J => composeSim
          (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
          (Sm n d J) (fun _ => S₂ n d)))
      {1} x₂ D₂ (v, y) := by
  simp only [composeDistinguisher]
  have hsub : expandSimSteps
      (fun _ J => composeSim (seqBatchOT (c n).evaluatorLen (List Bool))
        (seqBatchOTSim (c n).evaluatorLen (List Bool) J)
        (fun _ J => composeSim
          (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
          (Sm n d J) (fun _ => S₂ n d)))
      {1} (protocol Gs n (c n)).steps
      (fun i => (x₁ i.val, (v i).coins)) (fun i => (v i).received) =
    expandSimSteps
      (fun _ J => composeSim (seqBatchOT (c n).evaluatorLen (List Bool))
        (seqBatchOTSim (c n).evaluatorLen (List Bool) J)
        (fun _ J => composeSim
          (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
          (Sm n d J) (fun _ => S₂ n d)))
      {1} (protocol Gs n (c n)).steps
      (fun i => (x₂ i.val, (v i).coins)) (fun i => (v i).received) := by
    congr 2
    funext ⟨u, hu⟩
    obtain rfl : u = 1 := Finset.mem_singleton.mp hu
    simp [hx]
  rw [hsub]
  refine congrArg (expandSimSteps _ _ _ _ _ >>= ·) (funext fun sub => ?_)
  refine Eq.trans (congrArg (fun r' => D₁ (r', y)) ?_) (hD _)
  funext ⟨u, hu⟩
  obtain rfl : u = 1 := Finset.mem_singleton.mp hu
  simp [hx]

/-- For every `n` and `b`, the `prv.sim` experiment of `kdfDDHProbEnvToPrvSimWord` agrees in `PMF`
law with that of `kdfDDHProbEnvToPrvSim`. -/
theorem eval_prvSimExperiment_kdfDDHProbEnvToPrvSimWord {Fn Λ : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1})
    (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ) (n : ℕ) (b : Bool) :
    ProbComp.eval (prvSimExperiment Gs Φ n (S n)
        (kdfDDHProbEnvToPrvSimWord F setup H c Sm S₂ Z n) b) =
      ProbComp.eval (prvSimExperiment Gs Φ n (S n)
        (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z n) b) := by
  simp only [prvSimExperiment, kdfDDHProbEnvToPrvSimWord, kdfDDHProbEnvToPrvSim,
    evaluatorEnvToPrvSim, evaluatorDistinguisherToPrvSim, pmf_norm]
  peel_binds d ch
  have hbit : BitString.ofList (c n).evaluatorLen (List.ofFn (ch.inputs 1)) = ch.inputs 1 :=
    BitString.ofList_ofFn (ch.inputs 1)
  rw [hbit]
  by_cases hlen : (circuitInput ch.inputs).length = Gs.inLen (c n).fn
  · simp only [hlen, ↓reduceIte]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm]
      peel_binds view
      exact congrArg ProbComp.eval (composeDistinguisher_evalCoal_congr_input F H c Sm S₂ n d
        (Fin.cases (motive := Input (c n)) (fun _ => false) (fun _ => ch.inputs 1)) ch.inputs
        rfl _ _ (fun _ => rfl))
    · simp only [↓reduceIte, pmf_norm]
      peel_binds view
      exact congrArg ProbComp.eval (composeDistinguisher_evalCoal_congr_input F H c Sm S₂ n d
        (Fin.cases (motive := Input (c n)) (fun _ => false) (fun _ => ch.inputs 1)) ch.inputs
        rfl _ _ (fun _ => rfl))
  · simp only [hlen, ↓reduceIte]
    exact congrArg ProbComp.eval (composeDistinguisher_evalCoal_congr_input F H c Sm S₂ n d
      (Fin.cases (motive := Input (c n)) (fun _ => false) (fun _ => ch.inputs 1)) ch.inputs
      rfl _ _ (fun _ => rfl))

/-- `prvSimAdvantage` of `kdfDDHProbEnvToPrvSimWord` equals that of `kdfDDHProbEnvToPrvSim`. -/
theorem prvSimAdvantage_kdfDDHProbEnvToPrvSimWord_eq {Fn Λ : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1})
    (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ) (n : ℕ) :
    prvSimAdvantage Gs Φ n (S n) (kdfDDHProbEnvToPrvSimWord F setup H c Sm S₂ Z n) =
      prvSimAdvantage Gs Φ n (S n) (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z n) := by
  simp only [prvSimAdvantage, Experiment.advantage, eval_prvSimExperiment_kdfDDHProbEnvToPrvSimWord]

private theorem eval_composeDistinguisher_kdfDDH_guess {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1})
    {W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool}
    (hWeq : ∀ g : GuessInput (kdfDDHProbFamily Gs F H c) {1},
      Z.guess g.secParam g.desc g.state (g.views, g.outputs) =
        W (g.secParam, g.desc, g.state,
          (kdfDDHProbEncoding Gs F H c).view.encCoalition g.secParam g.desc {1} g.views,
          (kdfDDHProbEncoding Gs F H c).output.encAll g.secParam g.desc g.outputs))
    (n : ℕ) (d : F.Desc)
    (hSm : Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (envState evalInput output : List Bool) (v : PrvView) :
    ProbComp.eval (composeDistinguisher (protocol Gs n (c n))
      (fun _ J => composeSim (seqBatchOT (c n).evaluatorLen (List Bool))
        (seqBatchOTSim (c n).evaluatorLen (List Bool) J)
        (fun _ J => composeSim
          (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
          (Sm n d J) (fun _ => S₂ n d)))
      {1} (Fin.cases (motive := Input (c n)) (fun _ => false)
        (fun _ => BitString.ofList (c n).evaluatorLen evalInput))
      (fun r => Z.guess n d envState (r.fst, fun _ => output))
      (singletonView (viewOfPrvView (c n) (BitString.ofList (c n).evaluatorLen evalInput) v),
        fun _ => output)) =
    ProbComp.eval (do
      let x₁Words := (evalInput ++ List.replicate (c n).evaluatorLen false).take
        (c n).evaluatorLen
      let ts ← simSeqTransfersWord F H n (msgLen n) (c n).evaluatorLen d x₁Words
        (evalSimTokens (Gs.inLen (c n).fn) (c n).garblerLen v)
      W (n, d, envState,
        encPi encBits fun (_ : evalCoal) => encPlainViewWords
          (evalViewWordsFromTransfers x₁Words
            (evalSimGMsg (Gs.inLen (c n).fn) (c n).garblerLen v) ts),
        (kdfDDHProbEncoding Gs F H c).output.encAll n d fun _ => output)) := by
  let x₁ := BitString.ofList (c n).evaluatorLen evalInput
  let E := kdfDDHProbEncoding Gs F H c
  have hsub := eval_expandSimSteps_kdfDDHProb_enc F H msgLen c Sm S₂ n d hSm hS₂ x₁ v
  simp only [composeDistinguisher, singletonView, pmf_norm]
  have hcomp : ∀ r : (i : evalCoal) →
      PartyView (Input (c n)) _ _ i.val,
      ProbComp.eval (Z.guess n d envState (r, fun _ => output)) =
        ProbComp.eval (W (n, d, envState,
          E.view.encCoalition n d {1} r, E.output.encAll n d fun _ => output)) := fun r =>
    congrArg ProbComp.eval (hWeq ⟨n, d, envState, r, fun _ => output⟩)
  simp_rw [hcomp]
  have hmap : ∀ {α β γ : Type} (P : PMF α) (f : α → β) (g : β → PMF γ),
      P.bind (fun a => g (f a)) = (P.map f).bind g := fun P f g => by simp [pmf_norm]
  refine (hmap _ _ (fun vw => ProbComp.eval (W (n, d, envState, vw,
    E.output.encAll n d fun _ => output)))).trans ?_
  have hx₁ : List.ofFn x₁ = (evalInput ++ List.replicate (c n).evaluatorLen false).take
      (c n).evaluatorLen :=
    BitString.ofFn_ofList_eq_take (c n).evaluatorLen evalInput
  trans ((PMF.map
      (fun ts => encPi encBits fun (_ : evalCoal) => encPlainViewWords
        (evalViewWordsFromTransfers
          ((evalInput ++ List.replicate (c n).evaluatorLen false).take (c n).evaluatorLen)
          (evalSimGMsg (Gs.inLen (c n).fn) (c n).garblerLen v) ts))
      (simSeqTransfersWord F H n (msgLen n) (c n).evaluatorLen d
        ((evalInput ++ List.replicate (c n).evaluatorLen false).take (c n).evaluatorLen)
        (evalSimTokens (Gs.inLen (c n).fn) (c n).garblerLen v)).eval).bind
      fun vw => ProbComp.eval (W (n, d, envState, vw, E.output.encAll n d fun _ => output)))
  · refine congrArg (fun p : PMF (List Bool) => p.bind
        (fun vw => ProbComp.eval (W (n, d, envState, vw, E.output.encAll n d fun _ => output))))
        ?_
    refine Eq.trans ?_ (hx₁ ▸ hsub)
    refine congr (congrArg PMF.map (funext fun sub =>
      congrArg (E.view.encCoalition n d {1}) (funext fun ⟨u, hu⟩ => ?_))) ?_
    · obtain rfl : u = 1 := Finset.mem_singleton.mp hu
      rfl
    · congr 2 <;> funext ⟨u, hu⟩ <;> obtain rfl : u = 1 := Finset.mem_singleton.mp hu <;> rfl
  · simp only [pmf_norm]
    rfl

private theorem kdfDDHPrvSim_chooseRet_polyTime {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily)
    {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs}
    (hev : ComputableInPolyTime (fun (f, x) => Gs.ev f x) (encProd encFn encBits) encBits)
    (hc : ComputableInPolyTime c encUnary (encParams encFn)) :
    let E := kdfDDHProbEncoding Gs F H c
    ComputableInPolyTime
      (fun pair : ((ℕ × Unit) × F.Desc) × (((i : Fin 2) → List Bool) × List Bool) =>
        ((⟨(c pair.fst.fst.fst).fn, pair.snd.fst 0 ++ pair.snd.fst 1⟩,
          ⟨pair.fst.snd, pair.snd.snd, pair.snd.fst 1,
            Gs.ev (c pair.fst.fst.fst).fn (pair.snd.fst 0 ++ pair.snd.fst 1)⟩) :
          Query Fn × KdfDDHPrvSimState F))
      (encProd (encProd (encProd encUnary encUnit) F.encDesc)
        (encProd (encDPi E.input.enc) encBits))
      (encProd (encQuery Fn encFn) (encKdfDDHPrvSimState F)) := by
  intro E
  let encP₀ := encProd encUnary encUnit
  let encP₁ := encProd encP₀ F.encDesc
  let encP₂ := encProd (encDPi E.input.enc) encBits
  let encP := encProd encP₁ encP₂
  have hp1 : ComputableInPolyTime (fun p : ((ℕ × Unit) × F.Desc) ×
      (((i : Fin 2) → List Bool) × List Bool) => p.fst) encP encP₁ :=
    ComputableInPolyTime.fst encP₁ encP₂
  have hp2 : ComputableInPolyTime (fun p : ((ℕ × Unit) × F.Desc) ×
      (((i : Fin 2) → List Bool) × List Bool) => p.snd) encP encP₂ :=
    ComputableInPolyTime.snd encP₁ encP₂
  have hn : ComputableInPolyTime (fun p : ((ℕ × Unit) × F.Desc) ×
      (((i : Fin 2) → List Bool) × List Bool) => p.fst.fst.fst) encP encUnary :=
    (ComputableInPolyTime.fst encUnary encUnit).comp
      ((ComputableInPolyTime.fst encP₀ F.encDesc).comp hp1)
  have hcw0 : ComputableInPolyTime (fun p : ((ℕ × Unit) × F.Desc) ×
      (((i : Fin 2) → List Bool) × List Bool) => p.snd.fst 0) encP encBits :=
    (ComputableInPolyTime.dpi_apply E.input.enc 0).comp
      ((ComputableInPolyTime.fst (encDPi E.input.enc) encBits).comp hp2)
  have hcw1 : ComputableInPolyTime (fun p : ((ℕ × Unit) × F.Desc) ×
      (((i : Fin 2) → List Bool) × List Bool) => p.snd.fst 1) encP encBits :=
    (ComputableInPolyTime.dpi_apply E.input.enc 1).comp
      ((ComputableInPolyTime.fst (encDPi E.input.enc) encBits).comp hp2)
  have hfn := encParams_fn_polyTime (hc.comp hn)
  have hinp := ComputableInPolyTime.bitsAppend hcw0 hcw1
  have hq : ComputableInPolyTime (fun p : ((ℕ × Unit) × F.Desc) ×
      (((i : Fin 2) → List Bool) × List Bool) =>
      (⟨(c p.fst.fst.fst).fn, p.snd.fst 0 ++ p.snd.fst 1⟩ : Query Fn))
      encP (encQuery Fn encFn) :=
    encQuery_mk_polyTime Fn encFn hfn hinp
  have hd : ComputableInPolyTime (fun p : ((ℕ × Unit) × F.Desc) ×
      (((i : Fin 2) → List Bool) × List Bool) => p.fst.snd) encP F.encDesc :=
    (ComputableInPolyTime.snd encP₀ F.encDesc).comp hp1
  have hst : ComputableInPolyTime (fun p : ((ℕ × Unit) × F.Desc) ×
      (((i : Fin 2) → List Bool) × List Bool) => p.snd.snd) encP encBits :=
    (ComputableInPolyTime.snd (encDPi E.input.enc) encBits).comp hp2
  have hevOut := hev.comp (hfn.prod hinp)
  have hs' : ComputableInPolyTime (fun p : ((ℕ × Unit) × F.Desc) ×
      (((i : Fin 2) → List Bool) × List Bool) =>
      (⟨p.fst.snd, p.snd.snd, p.snd.fst 1,
        Gs.ev (c p.fst.fst.fst).fn (p.snd.fst 0 ++ p.snd.fst 1)⟩ : KdfDDHPrvSimState F))
      encP (encKdfDDHPrvSimState F) :=
    kdfDDHPrvSimState_mk_polyTime hd hst hcw1 hevOut
  exact hq.prod hs'

private theorem isPPT_kdfDDHProbEnvToPrvSimWord_choose {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily) {setup : ℕ → ProbComp F.Desc}
    {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs}
    {Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J}
    {S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J}
    {Z : Environment (kdfDDHProbFamily Gs F H c) {1}}
    (hev : ComputableInPolyTime (fun (f, x) => Gs.ev f x) (encProd encFn encBits) encBits)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hsamp : IsPPTOn encUnary F.encDesc setup)
    (hZ : Z.IsPPT (kdfDDHProbEncoding Gs F H c)) :
    IsPPTOn (encProd encUnary encUnit) (encProd (encQuery Fn encFn) (encKdfDDHPrvSimState F))
      (fun p => (kdfDDHProbEnvToPrvSimWord F setup H c Sm S₂ Z p.fst).choose p.snd) := by
  let E := kdfDDHProbEncoding Gs F H c
  have hs : IsPPTOn (encProd encUnary encUnit) F.encDesc (fun x : ℕ × Unit => setup x.fst) :=
    hsamp.preprocess (.fst encUnary encUnit)
  have hch : IsPPTOn (encProd (encProd encUnary encUnit) F.encDesc)
      (encProd (encDPi E.input.enc) encBits) (fun p : (ℕ × Unit) × F.Desc =>
        (fun ch => ((fun i => E.input.rep p.fst.fst p.snd i (ch.inputs i)), ch.state)) <$>
          Z.choose p.fst.fst p.snd) :=
    hZ.choose.preprocess
      (((ComputableInPolyTime.fst encUnary encUnit).comp (.fst _ _)).prod (.snd _ _))
  let ret : ((ℕ × Unit) × F.Desc) → (((i : Fin 2) → List Bool) × List Bool) →
      Query Fn × KdfDDHPrvSimState F := fun p cw =>
    (⟨(c p.fst.fst).fn, cw.fst 0 ++ cw.fst 1⟩,
      ⟨p.snd, cw.snd, cw.fst 1, Gs.ev (c p.fst.fst).fn (cw.fst 0 ++ cw.fst 1)⟩)
  let g : (ℕ × Unit) → F.Desc → ProbComp (Query Fn × KdfDDHPrvSimState F) := fun p d => do
    let cw ← (fun ch => ((fun i => E.input.rep p.fst d i (ch.inputs i)), ch.state)) <$>
      Z.choose p.fst d
    pure (ret (p, d) cw)
  have hg : IsPPTOn (encProd (encProd encUnary encUnit) F.encDesc)
      (encProd (encQuery Fn encFn) (encKdfDDHPrvSimState F)) (fun pair => g pair.fst pair.snd) :=
    hch.bind_with (second := fun p cw => pure (ret p cw))
      (ComputableInPolyTime.isPPTOn (kdfDDHPrvSim_chooseRet_polyTime F hev hc))
  refine (hs.bind_with hg).congr fun ⟨n, ()⟩ => ?_
  simp only [g, ret, kdfDDHProbEnvToPrvSimWord, circuitInput, pmf_norm]
  rfl

private theorem kdfDDHPrvSim_guessPrep_polyTime {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) {c : ℕ → Params Gs}
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hc : ComputableInPolyTime c encUnary (encParams encFn)) :
    let E := kdfDDHProbEncoding Gs F H c
    let encS := encProd (encKdfDDHPrvSimState F) (encSilentOption encPrvView)
    let encIn := encProd encUnary encS
    let encOut := encProd encIn (encList encPlainTransferWords)
    ComputableInPolyTime
      (fun q : (ℕ × KdfDDHPrvSimState F × Option PrvView) × List PlainTransferWords =>
        (q.fst.fst, q.fst.snd.fst.desc, q.fst.snd.fst.envState,
          encPi encBits fun (_ : evalCoal) => encPlainViewWords (evalViewWordsFromTransfers
            ((q.fst.snd.fst.evalInput ++ List.replicate (c q.fst.fst).evaluatorLen false).take
              (c q.fst.fst).evaluatorLen)
            (evalSimGMsg (Gs.inLen (c q.fst.fst).fn) (c q.fst.fst).garblerLen
              (q.fst.snd.snd.getD ⟨[], [], []⟩)) q.snd),
          E.output.encAll q.fst.fst q.fst.snd.fst.desc fun _ => q.fst.snd.fst.output))
      encOut (encGuessInputFields E) := by
  intro E encS encIn encOut
  have hn0 : ComputableInPolyTime (fun p : ℕ × KdfDDHPrvSimState F × Option PrvView =>
      p.fst) encIn encUnary :=
    ComputableInPolyTime.fst encUnary encS
  have hst0 : ComputableInPolyTime (fun p : ℕ × KdfDDHPrvSimState F × Option PrvView =>
      p.snd.fst) encIn (encKdfDDHPrvSimState F) :=
    (ComputableInPolyTime.fst (encKdfDDHPrvSimState F) (encSilentOption encPrvView)).comp
      (ComputableInPolyTime.snd encUnary encS)
  have hV0 : ComputableInPolyTime (fun p : ℕ × KdfDDHPrvSimState F × Option PrvView =>
      (p.snd.snd).getD ⟨[], [], []⟩) encIn encPrvView :=
    optionPrvView_getD_polyTime
      ((ComputableInPolyTime.snd (encKdfDDHPrvSimState F) (encSilentOption encPrvView)).comp
        (ComputableInPolyTime.snd encUnary encS))
  have ha : ComputableInPolyTime
      (fun q : (ℕ × KdfDDHPrvSimState F × Option PrvView) × List PlainTransferWords => q.fst)
      encOut encIn :=
    ComputableInPolyTime.fst encIn (encList encPlainTransferWords)
  have hx₁ : ComputableInPolyTime
      (fun p : ℕ × KdfDDHPrvSimState F × Option PrvView =>
        (p.snd.fst.evalInput ++ List.replicate (c p.fst).evaluatorLen false).take
          (c p.fst).evaluatorLen) encIn encBits :=
    bits_pad_take_polyTime.comp
      ((kdfDDHPrvSimState_evalInput_polyTime hst0).prod
        (encParams_evaluatorLen_polyTime (hc.comp hn0) hinLen))
  have hmsg' := evalSimGMsg_polyTime
    (hinLen.comp (encParams_fn_polyTime (hc.comp (hn0.comp ha))))
    (encParams_garblerLen_polyTime (hc.comp (hn0.comp ha))) (hV0.comp ha)
  have hviews : ComputableInPolyTime
      (fun q : (ℕ × KdfDDHPrvSimState F × Option PrvView) × List PlainTransferWords =>
        encPi encBits fun (_ : evalCoal) => encPlainViewWords (evalViewWordsFromTransfers
          ((q.fst.snd.fst.evalInput ++ List.replicate (c q.fst.fst).evaluatorLen false).take
            (c q.fst.fst).evaluatorLen)
          (evalSimGMsg (Gs.inLen (c q.fst.fst).fn) (c q.fst.fst).garblerLen
            (q.fst.snd.snd.getD ⟨[], [], []⟩)) q.snd))
      encOut encBits :=
    ComputableInPolyTime.encoding_comp (ComputableInPolyTime.pi fun (_ : evalCoal) =>
      ComputableInPolyTime.encoding_comp
        (evalViewWordsFromTransfers_polyTime (hx₁.comp ha) hmsg'
          (ComputableInPolyTime.snd encIn (encList encPlainTransferWords))))
  have houts : ComputableInPolyTime
      (fun q : (ℕ × KdfDDHPrvSimState F × Option PrvView) × List PlainTransferWords =>
        E.output.encAll q.fst.fst q.fst.snd.fst.desc fun _ => q.fst.snd.fst.output)
      encOut encBits :=
    (ComputableInPolyTime.pi fun _ =>
      kdfDDHPrvSimState_output_polyTime (hst0.comp ha)).encoding_comp
  exact (hn0.comp ha).prod ((kdfDDHPrvSimState_desc_polyTime (hst0.comp ha)).prod
    ((kdfDDHPrvSimState_envState_polyTime (hst0.comp ha)).prod (hviews.prod houts)))

private theorem isPPT_kdfDDHProbEnvToPrvSimWord_guess {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily) {setup : ℕ → ProbComp F.Desc}
    {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ} {c : ℕ → Params Gs}
    {Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J}
    {S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J}
    {Z : Environment (kdfDDHProbFamily Gs F H c) {1}}
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsg : ComputableInPolyTime msgLen encUnary encUnary)
    (hZ : Z.IsPPT (kdfDDHProbEncoding Gs F H c))
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d) :
    IsPPTOn (encProd encUnary (encProd (encKdfDDHPrvSimState F) (encSilentOption encPrvView)))
      encBool (fun p =>
        (kdfDDHProbEnvToPrvSimWord F setup H c Sm S₂ Z p.fst).guess p.snd.fst p.snd.snd) := by
  let E := kdfDDHProbEncoding Gs F H c
  let encS := encProd (encKdfDDHPrvSimState F) (encSilentOption encPrvView)
  let encIn := encProd encUnary encS
  have hn0 : ComputableInPolyTime (fun p : ℕ × KdfDDHPrvSimState F × Option PrvView =>
      p.fst) encIn encUnary :=
    ComputableInPolyTime.fst encUnary encS
  have hst0 : ComputableInPolyTime (fun p : ℕ × KdfDDHPrvSimState F × Option PrvView =>
      p.snd.fst) encIn (encKdfDDHPrvSimState F) :=
    (ComputableInPolyTime.fst (encKdfDDHPrvSimState F) (encSilentOption encPrvView)).comp
      (ComputableInPolyTime.snd encUnary encS)
  have hV0 : ComputableInPolyTime (fun p : ℕ × KdfDDHPrvSimState F × Option PrvView =>
      (p.snd.snd).getD ⟨[], [], []⟩) encIn encPrvView :=
    optionPrvView_getD_polyTime
      ((ComputableInPolyTime.snd (encKdfDDHPrvSimState F) (encSilentOption encPrvView)).comp
        (ComputableInPolyTime.snd encUnary encS))
  obtain ⟨W, hW, hWeq⟩ := hZ.guess.exists_bool_factor (encGuessInput_apply (I := {1}) E)
  have hx₁ : ComputableInPolyTime
      (fun p : ℕ × KdfDDHPrvSimState F × Option PrvView =>
        (p.snd.fst.evalInput ++ List.replicate (c p.fst).evaluatorLen false).take
          (c p.fst).evaluatorLen) encIn encBits :=
    bits_pad_take_polyTime.comp
      ((kdfDDHPrvSimState_evalInput_polyTime hst0).prod
        (encParams_evaluatorLen_polyTime (hc.comp hn0) hinLen))
  have hts := isPPTOn_simSeqTransfersWord F hH
    (hn := hn0) (hmsg := hmsg.comp hn0)
    (hlen := encParams_evaluatorLen_polyTime (hc.comp hn0) hinLen)
    (hd := kdfDDHPrvSimState_desc_polyTime hst0) (hx := hx₁)
    (htok := evalSimTokens_polyTime
      (hinLen.comp (encParams_fn_polyTime (hc.comp hn0)))
      (encParams_garblerLen_polyTime (hc.comp hn0)) hV0)
  have hprep := kdfDDHPrvSim_guessPrep_polyTime F H hinLen hc
  refine (hts.bind_with
    (second := fun p ts => W (p.fst, p.snd.fst.desc, p.snd.fst.envState,
      encPi encBits fun (_ : evalCoal) => encPlainViewWords (evalViewWordsFromTransfers
        ((p.snd.fst.evalInput ++ List.replicate (c p.fst).evaluatorLen false).take
          (c p.fst).evaluatorLen)
        (evalSimGMsg (Gs.inLen (c p.fst).fn) (c p.fst).garblerLen
          (p.snd.snd.getD ⟨[], [], []⟩)) ts),
      E.output.encAll p.fst p.snd.fst.desc fun _ => p.snd.fst.output))
    (hW.preprocess hprep)).congr fun ⟨n, st, V?⟩ => ?_
  exact (eval_composeDistinguisher_kdfDDH_guess F H msgLen c Sm S₂ Z hWeq n st.desc
    (hSm n st.desc) (hS₂ n st.desc) st.envState st.evalInput st.output
    (V?.getD ⟨[], [], []⟩)).symm

/-- **The `prv.sim` adversary reduction `kdfDDHProbEnvToPrvSimWord` is uniform strict PPT** when
the garbling scheme reads input lengths and evaluates `ev` in polynomial time, `c`, `H`, and
`msgLen` are computable in polynomial time, `setup` and `Z` are PPT, and `Sm`/`S₂` are the
corrupted-receiver simulators. -/
theorem isPPT_kdfDDHProbEnvToPrvSimWord {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily) {setup : ℕ → ProbComp F.Desc}
    {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ} {c : ℕ → Params Gs}
    {Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J}
    {S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J}
    {Z : Environment (kdfDDHProbFamily Gs F H c) {1}}
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hev : ComputableInPolyTime (fun (f, x) => Gs.ev f x) (encProd encFn encBits) encBits)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsg : ComputableInPolyTime msgLen encUnary encUnary)
    (hsamp : IsPPTOn encUnary F.encDesc setup)
    (hZ : Z.IsPPT (kdfDDHProbEncoding Gs F H c))
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d) :
    TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encPrvView) encBool
      (encKdfDDHPrvSimState F) (kdfDDHProbEnvToPrvSimWord F setup H c Sm S₂ Z) where
  choose := isPPT_kdfDDHProbEnvToPrvSimWord_choose F hev hc hsamp hZ
  guess := isPPT_kdfDDHProbEnvToPrvSimWord_guess F hinLen hc hH hmsg hZ hSm hS₂

/-! ### Certified drawn-transfer environment reduction for `kdfDDHDrawnTransferEnv` -/

/-- State produced by `kdfDDHDrawnTransferWord` after garbling and executing the prefix of honest
masked-DDH transfers `0 .. j - 1`: either all transfers completed (`done = true`) or transfer `j` is
ready for the KDF or DDH challenge (`done = false`) with its choice bit, offered labels, prefix
transfer words/answers, and remaining transfer queries `j + 1 .. evaluatorLen - 1`. -/
structure DrawnTransferData where
  /-- Whether `j ≥ evaluatorLen` (no challenged transfer remains). -/
  done : Bool
  /-- The environment's state from `Z.choose`. -/
  envState : List Bool
  /-- The evaluator's input word of length `(c n).evaluatorLen`. -/
  evalInput : List Bool
  /-- The garbler's message `(F, X₀, d)`. -/
  gMsg : Message
  /-- Challenged transfer choice bit `σ = x₁[j]`. -/
  choiceBit : Bool
  /-- Challenged transfer `0`-label offer. -/
  offer0 : List Bool
  /-- Challenged transfer `1`-label offer. -/
  offer1 : List Bool
  /-- Prefix transfer view words `0 .. min j evaluatorLen - 1`. -/
  prefixTransfers : List PlainTransferWords
  /-- Prefix receiver OT output strings `0 .. min j evaluatorLen - 1`. -/
  prefixAnswers : List (List Bool)
  /-- Suffix transfer queries `(σ, offer₀, offer₁)` for `j + 1 .. evaluatorLen - 1`. -/
  suffixQueries : List (Bool × List Bool × List Bool)

/-- Encoding of `DrawnTransferData`. -/
enc_structure encDrawnTransferData : DrawnTransferData where
  done : encBool, envState : encBits, evalInput : encBits, gMsg : encMessage,
  choiceBit : encBool, offer0 : encBits, offer1 : encBits,
  prefixTransfers : (encList encPlainTransferWords), prefixAnswers : (encList encBits),
  suffixQueries : (encList (encProd encBool (encProd encBits encBits)))

@[local fun_prop]
private theorem drawnTransferData_mk_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {done cbit : γ → Bool} {st x₁ o₀ o₁ : γ → List Bool} {gMsg : γ → Message}
    {preT : γ → List PlainTransferWords} {preA : γ → List (List Bool)}
    {suf : γ → List (Bool × List Bool × List Bool)}
    (hd : ComputableInPolyTime done enc encBool)
    (hst : ComputableInPolyTime st enc encBits) (hx₁ : ComputableInPolyTime x₁ enc encBits)
    (hg : ComputableInPolyTime gMsg enc encMessage)
    (hc : ComputableInPolyTime cbit enc encBool)
    (ho₀ : ComputableInPolyTime o₀ enc encBits) (ho₁ : ComputableInPolyTime o₁ enc encBits)
    (hpT : ComputableInPolyTime preT enc (encList encPlainTransferWords))
    (hpA : ComputableInPolyTime preA enc (encList encBits))
    (hsuf : ComputableInPolyTime suf enc (encList (encProd encBool (encProd encBits encBits)))) :
    ComputableInPolyTime (fun a => (⟨done a, st a, x₁ a, gMsg a, cbit a, o₀ a, o₁ a,
        preT a, preA a, suf a⟩ : DrawnTransferData)) enc encDrawnTransferData := by
  polytime

@[local fun_prop]
private theorem garbled_encInfo_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {gb : γ → Scheme.Garbled} (hgb : ComputableInPolyTime gb enc Scheme.encGarbled) :
    ComputableInPolyTime (fun a => (gb a).encInfo) enc encBits := by
  polytime

@[local fun_prop]
private theorem garbled_fn_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {gb : γ → Scheme.Garbled} (hgb : ComputableInPolyTime gb enc Scheme.encGarbled) :
    ComputableInPolyTime (fun a => (gb a).fn) enc encBits := by
  polytime

@[local fun_prop]
private theorem garbled_decInfo_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {gb : γ → Scheme.Garbled} (hgb : ComputableInPolyTime gb enc Scheme.encGarbled) :
    ComputableInPolyTime (fun a => (gb a).decInfo) enc encBits := by
  polytime

private noncomputable def realMaskedDDHTransferWordsWith (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (d : F.Desc) (σ : Bool) (m₀ m₁ : List Bool)
    (r₀Bits r₁Bits aBits r₀'Bits s₀'Bits r₁'Bits s₁'Bits bBits : List Bool) :
    PlainTransferWords × List Bool :=
  let q := F.order d
  let g := F.generator d
  let r₀ := (BitString.binaryValue r₀Bits : ZMod q) • g
  let r₁ := (BitString.binaryValue r₁Bits : ZMod q) • g
  let a := (BitString.binaryValue aBits : ZMod q)
  let b := (BitString.binaryValue bBits : ZMod q)
  let u := a • g
  let w := ddhOTReceiverMsg g σ b u
  let sc : DDHOTSenderCoins q := ⟨a, BitString.binaryValue r₀'Bits, BitString.binaryValue s₀'Bits,
    BitString.binaryValue r₁'Bits, BitString.binaryValue s₁'Bits⟩
  let reply := ddhOTSenderReply g (r₀, r₁) sc w
  let pad := ddhOTReceiverOutput σ b reply
  let masked := (F.kdfMask H d r₀ m₀, F.kdfMask H d r₁ m₁)
  let ans := F.kdfMask H d pad (if σ then masked.snd else masked.fst)
  (⟨bBits, F.encode d u, ddhOTPairWords F d reply.fst reply.snd, encProd encBits encBits masked⟩,
    ans)

private theorem realMaskedDDHTransferWordsWith_eq_unchecked (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (d : F.Desc) (σ : Bool) (m₀ m₁ : List Bool)
    (r₀Bits r₁Bits aBits r₀'Bits s₀'Bits r₁'Bits s₁'Bits bBits : List Bool) :
    realMaskedDDHTransferWordsWith F H d σ m₀ m₁ r₀Bits r₁Bits aBits r₀'Bits s₀'Bits r₁'Bits s₁'Bits
      bBits =
    let q := F.order d
    let g := F.generator d
    let r₀ := (BitString.binaryValue r₀Bits : ZMod q) • g
    let r₁ := (BitString.binaryValue r₁Bits : ZMod q) • g
    let a := (BitString.binaryValue aBits : ZMod q)
    let b := (BitString.binaryValue bBits : ZMod q)
    let u := a • g
    let w := ddhOTReceiverMsg g σ b u
    let c₀ := ddhOTEncryptBranch g u w.fst r₀ (BitString.binaryValue r₀'Bits)
      (BitString.binaryValue s₀'Bits) a
    let c₁ := ddhOTEncryptBranch g u w.snd r₁ (BitString.binaryValue r₁'Bits)
      (BitString.binaryValue s₁'Bits) a
    let pad := if σ then r₁ else r₀
    let masked := (F.kdfMask H d r₀ m₀, F.kdfMask H d r₁ m₁)
    (⟨bBits, F.encode d u, ddhOTPairWordsRaw (F.encode d c₀.fst) (F.encode d c₀.snd)
        (F.encode d c₁.fst) (F.encode d c₁.snd), encProd encBits encBits masked⟩,
      F.kdfMask H d pad (if σ then masked.snd else masked.fst)) := by
  dsimp only [realMaskedDDHTransferWordsWith]
  have hadd : (ddhOTReceiverMsg (F.generator d) σ
      (BitString.binaryValue bBits : ZMod (F.order d))
      ((BitString.binaryValue aBits : ZMod (F.order d)) • F.generator d)).fst +
      (ddhOTReceiverMsg (F.generator d) σ
        (BitString.binaryValue bBits : ZMod (F.order d))
        ((BitString.binaryValue aBits : ZMod (F.order d)) • F.generator d)).snd =
      (BitString.binaryValue aBits : ZMod (F.order d)) • F.generator d :=
    ddhOTReceiverMsg_add _ _ _ _
  have hrep : ddhOTSenderReply (F.generator d)
      ((BitString.binaryValue r₀Bits : ZMod (F.order d)) • F.generator d,
        (BitString.binaryValue r₁Bits : ZMod (F.order d)) • F.generator d)
      ⟨(BitString.binaryValue aBits : ZMod (F.order d)),
        (BitString.binaryValue r₀'Bits : ZMod (F.order d)),
        (BitString.binaryValue s₀'Bits : ZMod (F.order d)),
        (BitString.binaryValue r₁'Bits : ZMod (F.order d)),
        (BitString.binaryValue s₁'Bits : ZMod (F.order d))⟩
      (ddhOTReceiverMsg (F.generator d) σ
        (BitString.binaryValue bBits : ZMod (F.order d))
        ((BitString.binaryValue aBits : ZMod (F.order d)) • F.generator d)) =
      (ddhOTEncryptBranch (q := F.order d) (F.generator d)
        ((BitString.binaryValue aBits : ZMod (F.order d)) • F.generator d)
        (ddhOTReceiverMsg (F.generator d) σ
          (BitString.binaryValue bBits : ZMod (F.order d))
          ((BitString.binaryValue aBits : ZMod (F.order d)) • F.generator d)).fst
        ((BitString.binaryValue r₀Bits : ZMod (F.order d)) • F.generator d)
        (BitString.binaryValue r₀'Bits) (BitString.binaryValue s₀'Bits)
        ((BitString.binaryValue aBits : ZMod (F.order d))),
      ddhOTEncryptBranch (q := F.order d) (F.generator d)
        ((BitString.binaryValue aBits : ZMod (F.order d)) • F.generator d)
        (ddhOTReceiverMsg (F.generator d) σ
          (BitString.binaryValue bBits : ZMod (F.order d))
          ((BitString.binaryValue aBits : ZMod (F.order d)) • F.generator d)).snd
        ((BitString.binaryValue r₁Bits : ZMod (F.order d)) • F.generator d)
        (BitString.binaryValue r₁'Bits) (BitString.binaryValue s₁'Bits)
        ((BitString.binaryValue aBits : ZMod (F.order d)))) := by
    simp only [ddhOTSenderReply, hadd, ↓reduceIte]
  have hpad : ddhOTReceiverOutput σ (BitString.binaryValue bBits : ZMod (F.order d))
      (ddhOTSenderReply (F.generator d)
        ((BitString.binaryValue r₀Bits : ZMod (F.order d)) • F.generator d,
          (BitString.binaryValue r₁Bits : ZMod (F.order d)) • F.generator d)
        ⟨(BitString.binaryValue aBits : ZMod (F.order d)),
          (BitString.binaryValue r₀'Bits : ZMod (F.order d)),
          (BitString.binaryValue s₀'Bits : ZMod (F.order d)),
          (BitString.binaryValue r₁'Bits : ZMod (F.order d)),
          (BitString.binaryValue s₁'Bits : ZMod (F.order d))⟩
        (ddhOTReceiverMsg (F.generator d) σ
          (BitString.binaryValue bBits : ZMod (F.order d))
          ((BitString.binaryValue aBits : ZMod (F.order d)) • F.generator d))) =
      if σ then (BitString.binaryValue r₁Bits : ZMod (F.order d)) • F.generator d
      else (BitString.binaryValue r₀Bits : ZMod (F.order d)) • F.generator d := by
    rw [hrep]
    cases σ <;>
      simp only [ddhOTReceiverOutput, ddhOTReceiverMsg, Bool.false_eq_true, ↓reduceIte] <;>
      dsimp only [ddhOTEncryptBranch] <;> module
  rw [hpad, hrep, ddhOTPairWords_eq_raw]

private theorem realMaskedDDH_receiverMsg_polyTime {α : Type} {enc : α ↪ List Bool}
    (F : PrimeOrderGroupFamily) {d : α → F.Desc} {σ : α → Bool} {a b : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hσ : ComputableInPolyTime σ enc encBool)
    (huE : ComputableInPolyTime
      (fun x => F.encode (d x) ((BitString.binaryValue (a x) : ZMod (F.order (d x))) •
        F.generator (d x))) enc encBits)
    (hbgE : ComputableInPolyTime
      (fun x => F.encode (d x) ((BitString.binaryValue (b x) : ZMod (F.order (d x))) •
        F.generator (d x))) enc encBits) :
    ComputableInPolyTime (fun x => F.encode (d x) (ddhOTReceiverMsg (F.generator (d x)) (σ x)
        (BitString.binaryValue (b x) : ZMod (F.order (d x)))
        ((BitString.binaryValue (a x) : ZMod (F.order (d x))) • F.generator (d x))).fst)
        enc encBits ∧
    ComputableInPolyTime (fun x => F.encode (d x) (ddhOTReceiverMsg (F.generator (d x)) (σ x)
        (BitString.binaryValue (b x) : ZMod (F.order (d x)))
        ((BitString.binaryValue (a x) : ZMod (F.order (d x))) • F.generator (d x))).snd)
        enc encBits := by
  have heq₁ : (fun x => F.encode (d x) (ddhOTReceiverMsg (F.generator (d x)) (σ x)
        (BitString.binaryValue (b x) : ZMod (F.order (d x)))
        ((BitString.binaryValue (a x) : ZMod (F.order (d x))) • F.generator (d x))).fst) =
      fun x => if σ x = true then F.encode (d x)
        (((BitString.binaryValue (a x) : ZMod (F.order (d x))) • F.generator (d x)) -
          ((BitString.binaryValue (b x) : ZMod (F.order (d x))) • F.generator (d x)))
      else F.encode (d x) ((BitString.binaryValue (b x) : ZMod (F.order (d x))) •
        F.generator (d x)) :=
    funext fun x => by cases σ x <;> simp [ddhOTReceiverMsg]
  have heq₂ : (fun x => F.encode (d x) (ddhOTReceiverMsg (F.generator (d x)) (σ x)
        (BitString.binaryValue (b x) : ZMod (F.order (d x)))
        ((BitString.binaryValue (a x) : ZMod (F.order (d x))) • F.generator (d x))).snd) =
      fun x => if σ x = true then
        F.encode (d x) ((BitString.binaryValue (b x) : ZMod (F.order (d x))) • F.generator (d x))
      else F.encode (d x) (((BitString.binaryValue (a x) : ZMod (F.order (d x))) •
        F.generator (d x)) - ((BitString.binaryValue (b x) : ZMod (F.order (d x))) •
        F.generator (d x))) :=
    funext fun x => by cases σ x <;> simp [ddhOTReceiverMsg]
  rw [heq₁, heq₂]
  have hsub := PrimeOrderGroupFamily.computableInPolyTime_encode_sub hd huE hbgE
  exact ⟨ComputableInPolyTime.ite' hσ hsub hbgE, ComputableInPolyTime.ite' hσ hbgE hsub⟩

private theorem realMaskedDDH_encryptBranch_polyTime {α : Type} {enc : α ↪ List Bool}
    (F : PrimeOrderGroupFamily) {d : α → F.Desc} {a rB sB : α → List Bool}
    {wE mE : (x : α) → F.Carrier (d x)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (ha : ComputableInPolyTime a enc encBits)
    (hrB : ComputableInPolyTime rB enc encBits) (hsB : ComputableInPolyTime sB enc encBits)
    (hwE : ComputableInPolyTime (fun x => F.encode (d x) (wE x)) enc encBits)
    (hmE : ComputableInPolyTime (fun x => F.encode (d x) (mE x)) enc encBits) :
    ComputableInPolyTime (fun x =>
        (F.encode (d x) (ddhOTEncryptBranch (F.generator (d x))
          ((BitString.binaryValue (a x) : ZMod (F.order (d x))) • F.generator (d x))
          (wE x) (mE x) (BitString.binaryValue (rB x) : ZMod (F.order (d x)))
          (BitString.binaryValue (sB x) : ZMod (F.order (d x)))
          (BitString.binaryValue (a x) : ZMod (F.order (d x)))).fst,
        F.encode (d x) (ddhOTEncryptBranch (F.generator (d x))
          ((BitString.binaryValue (a x) : ZMod (F.order (d x))) • F.generator (d x))
          (wE x) (mE x) (BitString.binaryValue (rB x) : ZMod (F.order (d x)))
          (BitString.binaryValue (sB x) : ZMod (F.order (d x)))
          (BitString.binaryValue (a x) : ZMod (F.order (d x)))).snd))
      enc (encProd encBits encBits) := by
  have hc₁ := encode_smul_add_polyTime F hd hsB (encode_smul_gen_polyTime F hd ha)
    (encode_smul_gen_polyTime F hd hrB)
  have hsw := PrimeOrderGroupFamily.computableInPolyTime_encode_natCast_smul hd
    (ComputableInPolyTime.bitsBinaryValue.comp ha) hwE
  have hrw := PrimeOrderGroupFamily.computableInPolyTime_encode_add hd
    (PrimeOrderGroupFamily.computableInPolyTime_encode_natCast_smul hd
      (ComputableInPolyTime.bitsBinaryValue.comp hrB) hwE)
    (PrimeOrderGroupFamily.computableInPolyTime_encode_natCast_smul hd
      (ComputableInPolyTime.bitsBinaryValue.comp hsB) hsw)
  have heq : (fun x =>
        (F.encode (d x) (ddhOTEncryptBranch (F.generator (d x))
          ((BitString.binaryValue (a x) : ZMod (F.order (d x))) • F.generator (d x))
          (wE x) (mE x) (BitString.binaryValue (rB x) : ZMod (F.order (d x)))
          (BitString.binaryValue (sB x) : ZMod (F.order (d x)))
          (BitString.binaryValue (a x) : ZMod (F.order (d x)))).fst,
        F.encode (d x) (ddhOTEncryptBranch (F.generator (d x))
          ((BitString.binaryValue (a x) : ZMod (F.order (d x))) • F.generator (d x))
          (wE x) (mE x) (BitString.binaryValue (rB x) : ZMod (F.order (d x)))
          (BitString.binaryValue (sB x) : ZMod (F.order (d x)))
          (BitString.binaryValue (a x) : ZMod (F.order (d x)))).snd)) =
      fun x =>
        (F.encode (d x) ((BitString.binaryValue (sB x) : ZMod (F.order (d x))) •
            ((BitString.binaryValue (a x) : ZMod (F.order (d x))) • F.generator (d x)) +
            (BitString.binaryValue (rB x) : ZMod (F.order (d x))) • F.generator (d x)),
          F.encode (d x) ((((BitString.binaryValue ∘ rB) x : ZMod (F.order (d x))) • wE x +
            ((BitString.binaryValue ∘ sB) x : ZMod (F.order (d x))) •
              (((BitString.binaryValue ∘ a) x : ZMod (F.order (d x))) • wE x)) + mE x)) := by
    funext x
    dsimp only [ddhOTEncryptBranch, Function.comp_def]
    exact Prod.mk.injEq _ _ _ _ |>.mpr
      ⟨congrArg (F.encode (d x)) (by module), congrArg (F.encode (d x)) (by module)⟩
  rw [heq]
  exact hc₁.prod (PrimeOrderGroupFamily.computableInPolyTime_encode_add hd hrw hmE)

private theorem realMaskedDDHTransferWordsWith_polyTime {α : Type} {enc : α ↪ List Bool}
    (F : PrimeOrderGroupFamily) {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    {d : α → F.Desc} {σ : α → Bool} {m₀ m₁ r₀ r₁ a r₀' s₀' r₁' s₁' b : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hσ : ComputableInPolyTime σ enc encBool)
    (hm₀ : ComputableInPolyTime m₀ enc encBits) (hm₁ : ComputableInPolyTime m₁ enc encBits)
    (hr₀ : ComputableInPolyTime r₀ enc encBits) (hr₁ : ComputableInPolyTime r₁ enc encBits)
    (ha : ComputableInPolyTime a enc encBits) (hr₀' : ComputableInPolyTime r₀' enc encBits)
    (hs₀' : ComputableInPolyTime s₀' enc encBits) (hr₁' : ComputableInPolyTime r₁' enc encBits)
    (hs₁' : ComputableInPolyTime s₁' enc encBits) (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => realMaskedDDHTransferWordsWith F H (d x) (σ x) (m₀ x) (m₁ x)
      (r₀ x) (r₁ x) (a x) (r₀' x) (s₀' x) (r₁' x) (s₁' x) (b x))
      enc (encProd encPlainTransferWords encBits) := by
  have heq : (fun x => realMaskedDDHTransferWordsWith F H (d x) (σ x) (m₀ x) (m₁ x)
      (r₀ x) (r₁ x) (a x) (r₀' x) (s₀' x) (r₁' x) (s₁' x) (b x)) = _ :=
    funext fun x => realMaskedDDHTransferWordsWith_eq_unchecked F H (d x) (σ x) (m₀ x) (m₁ x)
      (r₀ x) (r₁ x) (a x) (r₀' x) (s₀' x) (r₁' x) (s₁' x) (b x)
  rw [heq]
  have hr₀E := encode_smul_gen_polyTime F hd hr₀
  have hr₁E := encode_smul_gen_polyTime F hd hr₁
  have huE := encode_smul_gen_polyTime F hd ha
  have hwE := realMaskedDDH_receiverMsg_polyTime F hd hσ huE (encode_smul_gen_polyTime F hd hb)
  have hb₀ := realMaskedDDH_encryptBranch_polyTime F hd ha hr₀' hs₀' hwE.1 hr₀E
  have hb₁ := realMaskedDDH_encryptBranch_polyTime F hd ha hr₁' hs₁' hwE.2 hr₁E
  have hmsg3 := ddhOTPairWordsRaw_polyTime (ComputableInPolyTime.fst _ _ |>.comp hb₀)
    (ComputableInPolyTime.snd _ _ |>.comp hb₀) (ComputableInPolyTime.fst _ _ |>.comp hb₁)
    (ComputableInPolyTime.snd _ _ |>.comp hb₁)
  have hmask {rE : (x : α) → F.Carrier (d x)} {mB : α → List Bool}
      (hrE : ComputableInPolyTime (fun x => F.encode (d x) (rE x)) enc encBits)
      (hmB : ComputableInPolyTime mB enc encBits) :
      ComputableInPolyTime (fun x => F.kdfMask H (d x) (rE x) (mB x)) enc encBits := by
    have hk := hH.comp (hd.prod hrE)
    exact ComputableInPolyTime.bitsXorWithInput (ComputableInPolyTime.length_bits.comp hk)
      ((ComputableInPolyTime.cons encBits).comp
        (hk.prod ((ComputableInPolyTime.cons encBits).comp (hmB.prod (.const [])))))
  have hm₀' := hmask hr₀E hm₀
  have hm₁' := hmask hr₁E hm₁
  have hre_sel : ComputableInPolyTime (fun x => F.encode (d x) (if σ x = true then
      (BitString.binaryValue (r₁ x) : ZMod (F.order (d x))) • F.generator (d x)
    else (BitString.binaryValue (r₀ x) : ZMod (F.order (d x))) • F.generator (d x)))
      enc encBits := by
    rw [show (fun x => F.encode (d x) (if σ x = true then
          (BitString.binaryValue (r₁ x) : ZMod (F.order (d x))) • F.generator (d x)
        else (BitString.binaryValue (r₀ x) : ZMod (F.order (d x))) • F.generator (d x))) =
        (fun x => if σ x = true then F.encode (d x)
            ((BitString.binaryValue (r₁ x) : ZMod (F.order (d x))) • F.generator (d x))
          else F.encode (d x) ((BitString.binaryValue (r₀ x) : ZMod (F.order (d x))) •
            F.generator (d x))) from funext fun x => by cases σ x <;> rfl]
    exact ComputableInPolyTime.ite' hσ hr₁E hr₀E
  have hans := hmask hre_sel (ComputableInPolyTime.ite' hσ hm₁' hm₀')
  exact (encPlainTransferWords_mk_polyTime hb huE hmsg3
    (ComputableInPolyTime.encoding_comp (hm₀'.prod hm₁'))).prod hans

private noncomputable def realMaskedDDHTransferWords (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc) (σ : Bool) (m₀ m₁ : List Bool) :
    ProbComp (PlainTransferWords × List Bool) := do
  let r₀Bits ← F.sampleExpBits n d
  let r₁Bits ← F.sampleExpBits n d
  let aBits ← F.sampleExpBits n d
  let r₀'Bits ← F.sampleExpBits n d
  let s₀'Bits ← F.sampleExpBits n d
  let r₁'Bits ← F.sampleExpBits n d
  let s₁'Bits ← F.sampleExpBits n d
  let bBits ← F.sampleExpBits n d
  return realMaskedDDHTransferWordsWith F H d σ m₀ m₁
    r₀Bits r₁Bits aBits r₀'Bits s₀'Bits r₁'Bits s₁'Bits bBits

private theorem isPPTOn_realMaskedDDHTransferWords {α : Type} {enc : α ↪ List Bool}
    (F : PrimeOrderGroupFamily) {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    {n : α → ℕ} {d : α → F.Desc} {σ : α → Bool} {m₀ m₁ : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc) (hσ : ComputableInPolyTime σ enc encBool)
    (hm₀ : ComputableInPolyTime m₀ enc encBits) (hm₁ : ComputableInPolyTime m₁ enc encBits) :
    IsPPTOn enc (encProd encPlainTransferWords encBits) fun a =>
      realMaskedDDHTransferWords F H (n a) (d a) (σ a) (m₀ a) (m₁ a) := by
  unfold realMaskedDDHTransferWords
  have hs {β : Type} {encB : β ↪ List Bool} {nB : β → ℕ} {dB : β → F.Desc}
      (hnB : ComputableInPolyTime nB encB encUnary) (hdB : ComputableInPolyTime dB encB F.encDesc) :
      IsPPTOn encB encBits fun b => F.sampleExpBits (nB b) (dB b) :=
    F.isPPTOn_sampleExpBits hnB hdB
  refine (hs hn hd).bind_with <| (hs (by fun_prop) (by fun_prop)).bind_with <|
    (hs (by fun_prop) (by fun_prop)).bind_with <| (hs (by fun_prop) (by fun_prop)).bind_with <|
    (hs (by fun_prop) (by fun_prop)).bind_with <| (hs (by fun_prop) (by fun_prop)).bind_with <|
    (hs (by fun_prop) (by fun_prop)).bind_with <| (hs (by fun_prop) (by fun_prop)).bind_with <|
      ComputableInPolyTime.isPPTOn ?_
  exact realMaskedDDHTransferWordsWith_polyTime F hH (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop)

private noncomputable def realSeqTransfersWord (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc)
    (queries : List (Bool × List Bool × List Bool)) :
    ProbComp (List (PlainTransferWords × List Bool)) :=
  queries.mapM fun q => realMaskedDDHTransferWords F H n d q.fst q.snd.fst q.snd.snd

private theorem isPPTOn_realSeqTransfersWord {α : Type} {enc : α ↪ List Bool}
    (F : PrimeOrderGroupFamily) {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    {n : α → ℕ} {d : α → F.Desc} {queries : α → List (Bool × List Bool × List Bool)}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hq : ComputableInPolyTime queries enc (encList (encProd encBool (encProd encBits encBits)))) :
    IsPPTOn enc (encList (encProd encPlainTransferWords encBits)) fun a =>
      realSeqTransfersWord F H (n a) (d a) (queries a) := by
  unfold realSeqTransfersWord
  exact IsPPTOn.mapMWith (isPPTOn_realMaskedDDHTransferWords F hH (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop)) hq

private def realGarblerMsgWords (gb : Scheme.Garbled) (inLen gLen : ℕ)
    (x₀ : List Bool) : Message :=
  ⟨gb.fn, (List.range gLen).map fun i => projectiveToken gb.encInfo inLen i (x₀.getD i false),
    gb.decInfo⟩

@[local fun_prop]
private theorem realGarblerMsgWords_polyTime
    {γ : Type} {enc : γ ↪ List Bool} {gb : γ → Scheme.Garbled} {inLen gLen : γ → ℕ}
    {x₀ : γ → List Bool}
    (hgb : ComputableInPolyTime gb enc Scheme.encGarbled)
    (hin : ComputableInPolyTime inLen enc encUnary)
    (hg : ComputableInPolyTime gLen enc encUnary)
    (hx₀ : ComputableInPolyTime x₀ enc encBits) :
    ComputableInPolyTime (fun a => realGarblerMsgWords (gb a) (inLen a) (gLen a) (x₀ a))
      enc encMessage := by
  polytime [realGarblerMsgWords, projectiveToken]

private def realEvaluatorQueries (encInfo : List Bool) (inLen gLen eLen : ℕ) (x₁ : List Bool) :
    List (Bool × List Bool × List Bool) :=
  (List.range eLen).map fun t =>
    (x₁.getD t false, projectiveToken encInfo inLen (gLen + t) false,
      projectiveToken encInfo inLen (gLen + t) true)

@[local fun_prop]
private theorem realEvaluatorQueries_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {encInfo x₁ : γ → List Bool} {inLen gLen eLen : γ → ℕ}
    (he : ComputableInPolyTime encInfo enc encBits)
    (hin : ComputableInPolyTime inLen enc encUnary)
    (hg : ComputableInPolyTime gLen enc encUnary)
    (hel : ComputableInPolyTime eLen enc encUnary)
    (hx₁ : ComputableInPolyTime x₁ enc encBits) :
    ComputableInPolyTime
      (fun a => realEvaluatorQueries (encInfo a) (inLen a) (gLen a) (eLen a) (x₁ a))
      enc (encList (encProd encBool (encProd encBits encBits))) := by
  polytime [realEvaluatorQueries, projectiveToken]

private def buildDrawnTransferData (jCap : ℕ) (st x₁ : List Bool) (gMsg : Message)
    (queries : List (Bool × List Bool × List Bool))
    (pre : List (PlainTransferWords × List Bool)) : DrawnTransferData :=
  let preT := pre.map Prod.fst
  let preA := pre.map Prod.snd
  if jCap < queries.length then
    let qj := queries.getD jCap (false, [], [])
    ⟨false, st, x₁, gMsg, qj.fst, qj.snd.fst, qj.snd.snd, preT, preA, queries.drop (jCap + 1)⟩
  else
    ⟨true, st, x₁, gMsg, false, [], [], preT, preA, []⟩

@[local fun_prop]
private theorem buildDrawnTransferData_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {jCap : γ → ℕ} {st x₁ : γ → List Bool} {gMsg : γ → Message}
    {queries : γ → List (Bool × List Bool × List Bool)}
    {pre : γ → List (PlainTransferWords × List Bool)}
    (hj : ComputableInPolyTime jCap enc encUnary)
    (hst : ComputableInPolyTime st enc encBits) (hx₁ : ComputableInPolyTime x₁ enc encBits)
    (hg : ComputableInPolyTime gMsg enc encMessage)
    (hq : ComputableInPolyTime queries enc (encList (encProd encBool (encProd encBits encBits))))
    (hpre : ComputableInPolyTime pre enc (encList (encProd encPlainTransferWords encBits))) :
    ComputableInPolyTime (fun a => buildDrawnTransferData (jCap a) (st a) (x₁ a) (gMsg a)
        (queries a) (pre a)) enc encDrawnTransferData := by
  have hpreT : ComputableInPolyTime (fun a => (pre a).map Prod.fst)
      enc (encList encPlainTransferWords) := by
    refine ComputableInPolyTime.mapWithInput hpre ?_
    fun_prop
  have hpreA : ComputableInPolyTime (fun a => (pre a).map Prod.snd) enc (encList encBits) := by
    refine ComputableInPolyTime.mapWithInput hpre ?_
    fun_prop
  have hcond : ComputableInPolyTime (fun a => decide (jCap a < (queries a).length)) enc encBool :=
    ComputableInPolyTime.unary_lt.comp (hj.prod
      ((ComputableInPolyTime.length_list (encProd encBool (encProd encBits encBits))).comp hq))
  have hqj := ComputableInPolyTime.listGetDWithInput hq hj (false, [], [])
  have hsuf := ComputableInPolyTime.listDropWithInput hq (ComputableInPolyTime.unary_succ.comp hj)
  have hthen := encDrawnTransferData_mk_polyTime (.const false) hst hx₁ hg
    ((ComputableInPolyTime.fst encBool (encProd encBits encBits)).comp hqj)
    ((ComputableInPolyTime.fst encBits encBits).comp
      ((ComputableInPolyTime.snd encBool (encProd encBits encBits)).comp hqj))
    ((ComputableInPolyTime.snd encBits encBits).comp
      ((ComputableInPolyTime.snd encBool (encProd encBits encBits)).comp hqj))
    hpreT hpreA hsuf
  have helse := encDrawnTransferData_mk_polyTime (.const true) hst hx₁ hg
    (.const false) (.const []) (.const []) hpreT hpreA (.const [])
  simpa only [buildDrawnTransferData, decide_eq_true_eq, Function.comp_def] using
    ComputableInPolyTime.ite' hcond hthen helse

/-- **Certified drawn-transfer environment sampler** equivalent to `kdfDDHDrawnTransferEnv` for
KDF and DDH distinguishers (Stage B2 of #5293 / #6045): draws `j`, runs `Z.choose`, garbles
`(c n).fn`, executes transfers `0 .. min j evaluatorLen - 1` via real masked-DDH transfers, and
returns the `DrawnTransferData` record. -/
noncomputable def kdfDDHDrawnTransferWord {Fn : Type} (Gs : Scheme Fn)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
    (c : ℕ → Params Gs) (Z : Environment (kdfDDHProbFamily Gs F H c) {1})
    (L : ℕ → ℕ) (p : ℕ × F.Desc) : ProbComp DrawnTransferData := do
  let n := p.fst
  let d := p.snd
  let j ← ProbComp.sampleBinaryNat (L n)
  let ch ← Z.choose n d
  let c₀ ← BitString.sampleList (Gs.coins n (c n).fn)
  let gb := Gs.gb n (c n).fn c₀
  let x₀ := List.ofFn (ch.inputs 0)
  let x₁ := List.ofFn (ch.inputs 1)
  let gMsg := realGarblerMsgWords gb (Gs.inLen (c n).fn) (c n).garblerLen x₀
  let queries := realEvaluatorQueries gb.encInfo (Gs.inLen (c n).fn) (c n).garblerLen
    (c n).evaluatorLen x₁
  let jCap := min (c n).evaluatorLen j
  let pre ← realSeqTransfersWord F H n d (queries.take jCap)
  return buildDrawnTransferData jCap ch.state x₁ gMsg queries pre

private theorem drawnTransferQueries_polyTime {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) {c : ℕ → Params Gs}
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hgb : ComputableInPolyTime (fun p : ℕ × Fn × List Bool => Gs.gb p.fst p.snd.fst p.snd.snd)
      (encProd encUnary (encProd encFn encBits)) Scheme.encGarbled)
    (hc : ComputableInPolyTime c encUnary (encParams encFn)) :
    let E := kdfDDHProbEncoding Gs F H c
    let encS := encProd (encProd (encProd (encProd encUnary F.encDesc) encNat)
      (encProd (encDPi E.input.enc) encBits)) encBits
    ComputableInPolyTime (fun s : (((ℕ × F.Desc) × ℕ) ×
        (((i : Fin 2) → List Bool) × List Bool)) × List Bool =>
        (realEvaluatorQueries (Gs.gb s.fst.fst.fst.fst (c s.fst.fst.fst.fst).fn s.snd).encInfo
          (Gs.inLen (c s.fst.fst.fst.fst).fn) (c s.fst.fst.fst.fst).garblerLen
          (c s.fst.fst.fst.fst).evaluatorLen (s.fst.snd.fst 1)).take
          (min (c s.fst.fst.fst.fst).evaluatorLen s.fst.fst.snd))
      encS (encList (encProd encBool (encProd encBits encBits))) := by
  intro E encS
  have hn : ComputableInPolyTime (fun s : (((ℕ × F.Desc) × ℕ) ×
      (((i : Fin 2) → List Bool) × List Bool)) × List Bool => s.fst.fst.fst.fst) encS encUnary :=
    by dsimp only [encS]; fun_prop
  have hjCapS : ComputableInPolyTime (fun s : (((ℕ × F.Desc) × ℕ) ×
      (((i : Fin 2) → List Bool) × List Bool)) × List Bool =>
      min (c s.fst.fst.fst.fst).evaluatorLen s.fst.fst.snd) encS encUnary :=
    ComputableInPolyTime.binary_min_unary' (encParams_evaluatorLen_polyTime (hc.comp hn) hinLen)
      (by dsimp only [encS]; fun_prop)
  have hx₁ : ComputableInPolyTime (fun s : (((ℕ × F.Desc) × ℕ) ×
      (((i : Fin 2) → List Bool) × List Bool)) × List Bool => s.fst.snd.fst 1)
      encS encBits :=
    (ComputableInPolyTime.dpi_apply E.input.enc 1).comp
      ((ComputableInPolyTime.fst (encDPi E.input.enc) encBits).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
  have hgbS : ComputableInPolyTime (fun s : (((ℕ × F.Desc) × ℕ) ×
      (((i : Fin 2) → List Bool) × List Bool)) × List Bool =>
      Gs.gb s.fst.fst.fst.fst (c s.fst.fst.fst.fst).fn s.snd) encS Scheme.encGarbled :=
    hgb.comp (hn.prod ((encParams_fn_polyTime (hc.comp hn)).prod
      (by dsimp only [encS]; fun_prop)))
  have hin := hinLen.comp (encParams_fn_polyTime (hc.comp hn))
  have hgl := encParams_garblerLen_polyTime (hc.comp hn)
  have hel := encParams_evaluatorLen_polyTime (hc.comp hn) hinLen
  have hqs := realEvaluatorQueries_polyTime (garbled_encInfo_polyTime hgbS) hin hgl hel hx₁
  exact ComputableInPolyTime.listTakeWithInput hqs hjCapS

private theorem drawnTransferRet_polyTime {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) {c : ℕ → Params Gs}
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hgb : ComputableInPolyTime (fun p : ℕ × Fn × List Bool => Gs.gb p.fst p.snd.fst p.snd.snd)
      (encProd encUnary (encProd encFn encBits)) Scheme.encGarbled)
    (hc : ComputableInPolyTime c encUnary (encParams encFn)) :
    let E := kdfDDHProbEncoding Gs F H c
    let encS := encProd (encProd (encProd (encProd encUnary F.encDesc) encNat)
      (encProd (encDPi E.input.enc) encBits)) encBits
    let encF := encProd encS (encList (encProd encPlainTransferWords encBits))
    ComputableInPolyTime (fun f : ((((ℕ × F.Desc) × ℕ) ×
        (((i : Fin 2) → List Bool) × List Bool)) × List Bool) ×
        List (PlainTransferWords × List Bool) =>
        let n := f.fst.fst.fst.fst.fst
        let gb := Gs.gb n (c n).fn f.fst.snd
        buildDrawnTransferData (min (c n).evaluatorLen f.fst.fst.fst.snd) f.fst.fst.snd.snd
          (f.fst.fst.snd.fst 1)
          (realGarblerMsgWords gb (Gs.inLen (c n).fn) (c n).garblerLen (f.fst.fst.snd.fst 0))
          (realEvaluatorQueries gb.encInfo (Gs.inLen (c n).fn) (c n).garblerLen
            (c n).evaluatorLen (f.fst.fst.snd.fst 1)) f.snd)
      encF encDrawnTransferData := by
  intro E encS encF
  have hnf : ComputableInPolyTime (fun f : ((((ℕ × F.Desc) × ℕ) ×
      (((i : Fin 2) → List Bool) × List Bool)) × List Bool) ×
      List (PlainTransferWords × List Bool) => f.fst.fst.fst.fst.fst) encF encUnary :=
    by dsimp only [encF, encS]; fun_prop
  have hcwF : ComputableInPolyTime (fun f : ((((ℕ × F.Desc) × ℕ) ×
      (((i : Fin 2) → List Bool) × List Bool)) × List Bool) ×
      List (PlainTransferWords × List Bool) => f.fst.fst.snd.fst)
      encF (encDPi E.input.enc) :=
    (ComputableInPolyTime.fst (encDPi E.input.enc) encBits).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst encS _)))
  have hx₀ : ComputableInPolyTime (fun f : ((((ℕ × F.Desc) × ℕ) ×
      (((i : Fin 2) → List Bool) × List Bool)) × List Bool) ×
      List (PlainTransferWords × List Bool) => f.fst.fst.snd.fst 0) encF encBits :=
    (ComputableInPolyTime.dpi_apply E.input.enc 0).comp hcwF
  have hx₁' : ComputableInPolyTime (fun f : ((((ℕ × F.Desc) × ℕ) ×
      (((i : Fin 2) → List Bool) × List Bool)) × List Bool) ×
      List (PlainTransferWords × List Bool) => f.fst.fst.snd.fst 1) encF encBits :=
    (ComputableInPolyTime.dpi_apply E.input.enc 1).comp hcwF
  have hgbf : ComputableInPolyTime (fun f : ((((ℕ × F.Desc) × ℕ) ×
      (((i : Fin 2) → List Bool) × List Bool)) × List Bool) ×
      List (PlainTransferWords × List Bool) =>
      Gs.gb f.fst.fst.fst.fst.fst (c f.fst.fst.fst.fst.fst).fn f.fst.snd)
      encF Scheme.encGarbled :=
    hgb.comp (hnf.prod ((encParams_fn_polyTime (hc.comp hnf)).prod
      (by dsimp only [encF, encS]; fun_prop)))
  have hinf := hinLen.comp (encParams_fn_polyTime (hc.comp hnf))
  have hglf := encParams_garblerLen_polyTime (hc.comp hnf)
  have helf := encParams_evaluatorLen_polyTime (hc.comp hnf) hinLen
  have hjCapF := ComputableInPolyTime.binary_min_unary' helf
    ((ComputableInPolyTime.snd _ encNat).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst encS _))))
  have hgMsg := realGarblerMsgWords_polyTime hgbf hinf hglf hx₀
  have hqs := realEvaluatorQueries_polyTime (garbled_encInfo_polyTime hgbf) hinf hglf helf hx₁'
  exact buildDrawnTransferData_polyTime hjCapF (by dsimp only [encF, encS]; fun_prop) hx₁'
    hgMsg hqs (by dsimp only [encF, encS]; fun_prop)

private theorem drawnTransferPrefix_isPPT {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily)
    {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs}
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hgb : ComputableInPolyTime (fun p : ℕ × Fn × List Bool => Gs.gb p.fst p.snd.fst p.snd.snd)
      (encProd encUnary (encProd encFn encBits)) Scheme.encGarbled)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits) :
    let E := kdfDDHProbEncoding Gs F H c
    let encS := encProd (encProd (encProd (encProd encUnary F.encDesc) encNat)
      (encProd (encDPi E.input.enc) encBits)) encBits
    IsPPTOn encS (encList (encProd encPlainTransferWords encBits)) fun s =>
      realSeqTransfersWord F H s.fst.fst.fst.fst s.fst.fst.fst.snd
        ((realEvaluatorQueries (Gs.gb s.fst.fst.fst.fst (c s.fst.fst.fst.fst).fn s.snd).encInfo
          (Gs.inLen (c s.fst.fst.fst.fst).fn) (c s.fst.fst.fst.fst).garblerLen
          (c s.fst.fst.fst.fst).evaluatorLen (s.fst.snd.fst 1)).take
          (min (c s.fst.fst.fst.fst).evaluatorLen s.fst.fst.snd)) := by
  intro E encS
  have hn : ComputableInPolyTime (fun s : (((ℕ × F.Desc) × ℕ) ×
      (((i : Fin 2) → List Bool) × List Bool)) × List Bool => s.fst.fst.fst.fst) encS encUnary :=
    by dsimp only [encS]; fun_prop
  have hd : ComputableInPolyTime (fun s : (((ℕ × F.Desc) × ℕ) ×
      (((i : Fin 2) → List Bool) × List Bool)) × List Bool => s.fst.fst.fst.snd) encS F.encDesc :=
    by dsimp only [encS]; fun_prop
  exact isPPTOn_realSeqTransfersWord F hH hn hd (drawnTransferQueries_polyTime F H hinLen hgb hc)

/-- **`kdfDDHDrawnTransferWord` is uniform strict PPT** whenever `Gs` has polynomial-time input
lengths, coin counts, and garbling, `c`, `H`, and `L` are computable in polynomial time, and `Z`
has a PPT choosing stage. -/
theorem isPPTOn_kdfDDHDrawnTransferWord {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily)
    {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs}
    {Z : Environment (kdfDDHProbFamily Gs F H c) {1}} {L : ℕ → ℕ}
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun p : ℕ × Fn => Gs.coins p.fst p.snd)
      (encProd encUnary encFn) encUnary)
    (hgb : ComputableInPolyTime (fun p : ℕ × Fn × List Bool => Gs.gb p.fst p.snd.fst p.snd.snd)
      (encProd encUnary (encProd encFn encBits)) Scheme.encGarbled)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hZ : Z.IsPPT (kdfDDHProbEncoding Gs F H c)) :
    IsPPTOn (encProd encUnary F.encDesc) encDrawnTransferData
      (kdfDDHDrawnTransferWord Gs F H c Z L) := by
  let E := kdfDDHProbEncoding Gs F H c
  let encP₀ := encProd encUnary F.encDesc
  let encP₁ := encProd encP₀ encNat
  let encP₂ := encProd (encDPi E.input.enc) encBits
  let encP₃ := encProd encP₁ encP₂
  have hj : IsPPTOn encP₀ encNat fun p => ProbComp.sampleBinaryNat (L p.fst) :=
    ComputableInPolyTime.sampleBinaryNat (hL.comp (ComputableInPolyTime.fst encUnary F.encDesc))
  have hch : IsPPTOn encP₁ encP₂ fun q =>
      (fun ch => ((fun i => E.input.rep q.fst.fst q.fst.snd i (ch.inputs i)), ch.state)) <$>
        Z.choose q.fst.fst q.fst.snd :=
    hZ.choose.preprocess (ComputableInPolyTime.fst encP₀ encNat)
  have hc₀ : IsPPTOn encP₃ encBits fun r =>
      BitString.sampleList (Gs.coins r.fst.fst.fst (c r.fst.fst.fst).fn) := by
    refine ComputableInPolyTime.sampleList ?_
    have hn : ComputableInPolyTime (fun r : ((ℕ × F.Desc) × ℕ) ×
        (((i : Fin 2) → List Bool) × List Bool) => r.fst.fst.fst) encP₃ encUnary :=
      by dsimp only [encP₃, encP₁, encP₀]; fun_prop
    exact hcoins.comp (hn.prod (encParams_fn_polyTime (hc.comp hn)))
  have hret := drawnTransferRet_polyTime F H hinLen hgb hc
  let fpre : (((ℕ × F.Desc) × ℕ) × (((i : Fin 2) → List Bool) × List Bool)) × List Bool →
      ProbComp (List (PlainTransferWords × List Bool)) := fun s =>
    realSeqTransfersWord F H s.fst.fst.fst.fst s.fst.fst.fst.snd
      ((realEvaluatorQueries (Gs.gb s.fst.fst.fst.fst (c s.fst.fst.fst.fst).fn s.snd).encInfo
        (Gs.inLen (c s.fst.fst.fst.fst).fn) (c s.fst.fst.fst.fst).garblerLen
        (c s.fst.fst.fst.fst).evaluatorLen (s.fst.snd.fst 1)).take
        (min (c s.fst.fst.fst.fst).evaluatorLen s.fst.fst.snd))
  have hpre := drawnTransferPrefix_isPPT F hinLen hgb hc hH
  let fc₀ : (((ℕ × F.Desc) × ℕ) × (((i : Fin 2) → List Bool) × List Bool)) → List Bool →
      ProbComp DrawnTransferData := fun r c₀ => do
    let pre ← fpre (r, c₀)
    let j := r.fst.snd
    let x₀ := r.snd.fst 0
    let x₁ := r.snd.fst 1
    let st := r.snd.snd
    let n := r.fst.fst.fst
    let gb := Gs.gb n (c n).fn c₀
    let gMsg := realGarblerMsgWords gb (Gs.inLen (c n).fn) (c n).garblerLen x₀
    let queries := realEvaluatorQueries gb.encInfo (Gs.inLen (c n).fn)
      (c n).garblerLen (c n).evaluatorLen x₁
    return buildDrawnTransferData (min (c n).evaluatorLen j) st x₁ gMsg queries pre
  have hfc₀ : IsPPTOn encP₃ encDrawnTransferData (fun r => do
      let c₀ ← BitString.sampleList (Gs.coins r.fst.fst.fst (c r.fst.fst.fst).fn)
      fc₀ r c₀) :=
    hc₀.bind_with (second := fc₀) (hpre.bind_with (ComputableInPolyTime.isPPTOn hret))
  let fch : ((ℕ × F.Desc) × ℕ) → (((i : Fin 2) → List Bool) × List Bool) →
      ProbComp DrawnTransferData := fun q cw => do
    let c₀ ← BitString.sampleList (Gs.coins q.fst.fst (c q.fst.fst).fn)
    fc₀ (q, cw) c₀
  let fj : ℕ × F.Desc → ℕ → ProbComp DrawnTransferData := fun p j => do
    let cw ← (fun ch => ((fun i => E.input.rep p.fst p.snd i (ch.inputs i)),
      ch.state)) <$> Z.choose p.fst p.snd
    fch (p, j) cw
  have hfj : IsPPTOn encP₁ encDrawnTransferData (fun pair => fj pair.fst pair.snd) :=
    hch.bind_with (second := fch) hfc₀
  refine (hj.bind_with (second := fj) hfj).congr fun p => ?_
  simp only [fj, fch, fc₀, fpre, kdfDDHDrawnTransferWord, pmf_norm]
  rfl

private theorem kdfMask_polyTime {α : Type} {enc : α ↪ List Bool} (F : PrimeOrderGroupFamily)
    {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    {d : α → F.Desc} {r : (a : α) → F.Carrier (d a)} {m : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hr : ComputableInPolyTime (fun a => F.encode (d a) (r a)) enc encBits)
    (hm : ComputableInPolyTime m enc encBits) :
    ComputableInPolyTime (fun a => F.kdfMask H (d a) (r a) (m a)) enc encBits := by
  dsimp only [PrimeOrderGroupFamily.kdfMask]
  have hk := hH.comp (hd.prod hr)
  exact ComputableInPolyTime.bitsXorWithInput (ComputableInPolyTime.length_bits.comp hk)
    ((ComputableInPolyTime.cons encBits).comp
      (hk.prod ((ComputableInPolyTime.cons encBits).comp (hm.prod (.const [])))))

private noncomputable def finishTransferWord {Fn : Type} (Gs : Scheme Fn)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) (td : DrawnTransferData)
    (tsPre : List PlainTransferWords) (ansPre : List (List Bool)) : ProbComp Bool := do
  let sufChoices := td.suffixQueries.map Prod.fst
  let sufTokens := td.suffixQueries.map fun q => if q.fst then q.snd.snd else q.snd.fst
  let suffix ← simSeqTransfersWord F H n (msgLen n) td.suffixQueries.length d
    sufChoices sufTokens
  let allTs := tsPre ++ suffix
  let allAns := ansPre ++ sufTokens
  let vw := evalViewWordsFromTransfers td.evalInput td.gMsg allTs
  let y₁ := (Gs.decode td.gMsg.decInfo
    (Gs.evalGarbled td.gMsg.fn (td.gMsg.labels ++ allAns).flatten)).getD []
  W (n, d, td.envState,
    encPi encBits (fun _ : evalCoal => encPlainViewWords vw),
    encPi encBits (fun _ : Fin 2 => y₁))

private theorem isPPTOn_finishTransferWord {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
    (c : ℕ → Params Gs) (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool)
    (msgLen : ℕ → ℕ) (heff : Gs.IsEfficient encFn)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsg : ComputableInPolyTime msgLen encUnary encUnary)
    (hW : IsPPTOn (encGuessInputFields (kdfDDHProbEncoding Gs F H c)) encBool W)
    {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc}
    {td : γ → DrawnTransferData} {tsPre : γ → List PlainTransferWords}
    {ansPre : γ → List (List Bool)}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (htd : ComputableInPolyTime td enc encDrawnTransferData)
    (hts : ComputableInPolyTime tsPre enc (encList encPlainTransferWords))
    (hans : ComputableInPolyTime ansPre enc (encList encBits)) :
    IsPPTOn enc encBool fun a =>
      finishTransferWord Gs F H W msgLen (n a) (d a) (td a) (tsPre a) (ansPre a) := by
  have hsuf := encDrawnTransferData_suffixQueries_polyTime htd
  have hsufChoices : ComputableInPolyTime (fun a => (td a).suffixQueries.map Prod.fst)
      enc encBits :=
    ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.mapWithInput hsuf (by fun_prop))
  have hsufTokens : ComputableInPolyTime
      (fun a => (td a).suffixQueries.map fun q => if q.fst then q.snd.snd else q.snd.fst)
      enc (encList encBits) :=
    ComputableInPolyTime.mapWithInput hsuf (by fun_prop)
  have hsufLen := (ComputableInPolyTime.length_list
    (encProd encBool (encProd encBits encBits))).comp hsuf
  have hsufSim := isPPTOn_simSeqTransfersWord F hH hn (hmsg.comp hn) hsufLen hd
    hsufChoices hsufTokens
  have ha := ComputableInPolyTime.fst enc (encList encPlainTransferWords)
  have hsufOut := ComputableInPolyTime.snd enc (encList encPlainTransferWords)
  have htdA := htd.comp ha
  have hallTs := (ComputableInPolyTime.listAppend encPlainTransferWords).comp
    ((hts.comp ha).prod hsufOut)
  have hallAns := (ComputableInPolyTime.listAppend encBits).comp
    ((hans.comp ha).prod (hsufTokens.comp ha))
  have hgMsg := encDrawnTransferData_gMsg_polyTime htdA
  have hvw := evalViewWordsFromTransfers_polyTime
    (encDrawnTransferData_evalInput_polyTime htdA) hgMsg hallTs
  have hflat : ComputableInPolyTime (fun p =>
      ((td p.fst).gMsg.labels ++ (ansPre p.fst ++ (td p.fst).suffixQueries.map
        fun q => if q.fst then q.snd.snd else q.snd.fst)).flatten)
      (encProd enc (encList encPlainTransferWords)) encBits :=
    ComputableInPolyTime.bitsFlatten
      ((ComputableInPolyTime.listAppend encBits).comp
        ((encMessage_labels_polyTime hgMsg).prod hallAns))
  have heval := heff.evalGarbled.comp ((encMessage_fn_polyTime hgMsg).prod hflat)
  have hy₁ := ComputableInPolyTime.optionGetDWithInput
    (heff.decode.comp ((encMessage_decInfo_polyTime hgMsg).prod heval)) (.const [])
  have hprep : ComputableInPolyTime (fun p =>
      (n p.fst, d p.fst, (td p.fst).envState,
        encPi encBits (fun _ : evalCoal => encPlainViewWords
          (evalViewWordsFromTransfers (td p.fst).evalInput (td p.fst).gMsg
            (tsPre p.fst ++ p.snd))),
        encPi encBits (fun _ : Fin 2 =>
          (Gs.decode (td p.fst).gMsg.decInfo (Gs.evalGarbled (td p.fst).gMsg.fn
            ((td p.fst).gMsg.labels ++ (ansPre p.fst ++ (td p.fst).suffixQueries.map
              fun q => if q.fst then q.snd.snd else q.snd.fst)).flatten)).getD [])))
      (encProd enc (encList encPlainTransferWords))
      (encGuessInputFields (kdfDDHProbEncoding Gs F H c)) :=
    (hn.comp ha).prod ((hd.comp ha).prod ((encDrawnTransferData_envState_polyTime htdA).prod
      ((ComputableInPolyTime.pi fun _ => hvw.encoding_comp).encoding_comp.prod
        (ComputableInPolyTime.pi fun _ => hy₁).encoding_comp)))
  exact hsufSim.bind_with (hW.preprocess hprep)

private def kdfSimDDHOTTransferWords (F : PrimeOrderGroupFamily) (d : F.Desc) (σ : Bool)
    (m : F.Carrier d) (masked aBits bBits r'Bits s'Bits kBits cBits : List Bool) :
    PlainTransferWords :=
  let q := F.order d
  let g := F.generator d
  let a := BitString.binaryValue aBits
  let b := BitString.binaryValue bBits
  let r' := BitString.binaryValue r'Bits
  let s' := BitString.binaryValue s'Bits
  let k := BitString.binaryValue kBits
  let c := BitString.binaryValue cBits
  let e := (r' : ZMod q) • g + (s' : ZMod q) • (a : ZMod q) • g
  let chosen₁ := F.encode d e
  let chosen₂ := F.encode d ((b : ZMod q) • e + m)
  let other₁ := F.encode d ((k : ZMod q) • g)
  let other₂ := F.encode d ((c : ZMod q) • g)
  let msg3 := if σ then ddhOTPairWordsRaw other₁ other₂ chosen₁ chosen₂
    else ddhOTPairWordsRaw chosen₁ chosen₂ other₁ other₂
  ⟨bBits, F.encode d ((a : ZMod q) • g), msg3, masked⟩

@[local fun_prop]
private theorem kdfSimDDHOTTransferWords_polyTime {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) {d : γ → F.Desc} {σ : γ → Bool}
    {m : (a : γ) → F.Carrier (d a)} {masked aBits bBits r'Bits s'Bits kBits cBits : γ → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hσ : ComputableInPolyTime σ enc encBool)
    (hm : ComputableInPolyTime (fun a => F.encode (d a) (m a)) enc encBits)
    (hmasked : ComputableInPolyTime masked enc encBits)
    (ha : ComputableInPolyTime aBits enc encBits) (hb : ComputableInPolyTime bBits enc encBits)
    (hr' : ComputableInPolyTime r'Bits enc encBits) (hs' : ComputableInPolyTime s'Bits enc encBits)
    (hk : ComputableInPolyTime kBits enc encBits) (hc : ComputableInPolyTime cBits enc encBits) :
    ComputableInPolyTime (fun a => kdfSimDDHOTTransferWords F (d a) (σ a) (m a) (masked a)
      (aBits a) (bBits a) (r'Bits a) (s'Bits a) (kBits a) (cBits a))
      enc encPlainTransferWords := by
  have he := encode_smul_add_polyTime F hd hs' (encode_smul_gen_polyTime F hd ha)
    (encode_smul_gen_polyTime F hd hr')
  have heq : (fun a => F.encode (d a)
      ((BitString.binaryValue (r'Bits a) : ZMod (F.order (d a))) • F.generator (d a) +
        (BitString.binaryValue (s'Bits a) : ZMod (F.order (d a))) •
          (BitString.binaryValue (aBits a) : ZMod (F.order (d a))) • F.generator (d a))) =
      fun a => F.encode (d a)
        ((BitString.binaryValue (s'Bits a) : ZMod (F.order (d a))) •
          ((BitString.binaryValue (aBits a) : ZMod (F.order (d a))) • F.generator (d a)) +
          (BitString.binaryValue (r'Bits a) : ZMod (F.order (d a))) • F.generator (d a)) :=
    funext fun a => congrArg (F.encode (d a)) (add_comm _ _)
  have hc₁ : ComputableInPolyTime (fun a => F.encode (d a)
      ((BitString.binaryValue (r'Bits a) : ZMod (F.order (d a))) • F.generator (d a) +
        (BitString.binaryValue (s'Bits a) : ZMod (F.order (d a))) •
          (BitString.binaryValue (aBits a) : ZMod (F.order (d a))) • F.generator (d a)))
      enc encBits := heq ▸ he
  have heE := PrimeOrderGroupFamily.computableInPolyTime_encode_add hd
    (PrimeOrderGroupFamily.computableInPolyTime_encode_natCast_smul hd
      (ComputableInPolyTime.bitsBinaryValue.comp hb) hc₁) hm
  have ho₁ := encode_smul_gen_polyTime F hd hk
  have ho₂ := encode_smul_gen_polyTime F hd hc
  have hmsg3 := ComputableInPolyTime.ite' hσ
    (ddhOTPairWordsRaw_polyTime ho₁ ho₂ hc₁ heE)
    (ddhOTPairWordsRaw_polyTime hc₁ heE ho₁ ho₂)
  exact encPlainTransferWords_mk_polyTime hb (encode_smul_gen_polyTime F hd ha) hmsg3 hmasked

private noncomputable def kdfTransferTail {Fn : Type} (Gs : Scheme Fn)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool)
    (msgLen : ℕ → ℕ) (p : F.KDFInput × DrawnTransferData)
    (aBits bBits r'Bits s'Bits kBits cBits : List Bool) : ProbComp Bool :=
  let σ := p.snd.choiceBit
  let chosenMsg := if σ then p.snd.offer1 else p.snd.offer0
  let otherMsg := if σ then p.snd.offer0 else p.snd.offer1
  let chosenMask := F.kdfMask H p.fst.groupParameters p.fst.leftPublic chosenMsg
  let otherMask := BitString.listXor p.fst.key.length [p.fst.key, otherMsg]
  let masked := encProd encBits encBits
    (if σ then (otherMask, chosenMask) else (chosenMask, otherMask))
  let tJ := kdfSimDDHOTTransferWords F p.fst.groupParameters σ p.fst.leftPublic masked
    aBits bBits r'Bits s'Bits kBits cBits
  finishTransferWord Gs F H W msgLen p.fst.secParam p.fst.groupParameters p.snd
    (p.snd.prefixTransfers ++ [tJ]) (p.snd.prefixAnswers ++ [chosenMsg])

private theorem isPPTOn_kdfTransferTail {Fn : Type} {Gs : Scheme Fn} {encFn : Fn ↪ List Bool}
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs}
    {W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool}
    {msgLen : ℕ → ℕ}
    (heff : Gs.IsEfficient encFn) (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsg : ComputableInPolyTime msgLen encUnary encUnary)
    (hW : IsPPTOn (encGuessInputFields (kdfDDHProbEncoding Gs F H c)) encBool W) :
    IsPPTOn (encProd (encProd F.encKDFInput encDrawnTransferData) (encProd encBits (encProd encBits
      (encProd encBits (encProd encBits (encProd encBits encBits)))))) encBool fun q =>
      kdfTransferTail Gs F H W msgLen q.fst q.snd.fst q.snd.snd.fst q.snd.snd.snd.fst
        q.snd.snd.snd.snd.fst q.snd.snd.snd.snd.snd.fst q.snd.snd.snd.snd.snd.snd := by
  let encKD := encProd F.encKDFInput encDrawnTransferData
  let encB6 := encProd encBits (encProd encBits (encProd encBits
    (encProd encBits (encProd encBits encBits))))
  have hqp := ComputableInPolyTime.fst encKD encB6
  have hqb := ComputableInPolyTime.snd encKD encB6
  have hb₁ := ComputableInPolyTime.fst encBits _ |>.comp hqb
  have hr₁ := ComputableInPolyTime.snd encBits _ |>.comp hqb
  have hb₂ := ComputableInPolyTime.fst encBits _ |>.comp hr₁
  have hr₂ := ComputableInPolyTime.snd encBits _ |>.comp hr₁
  have hb₃ := ComputableInPolyTime.fst encBits _ |>.comp hr₂
  have hr₃ := ComputableInPolyTime.snd encBits _ |>.comp hr₂
  have hb₄ := ComputableInPolyTime.fst encBits _ |>.comp hr₃
  have hr₄ := ComputableInPolyTime.snd encBits _ |>.comp hr₃
  have hb₅ := ComputableInPolyTime.fst encBits encBits |>.comp hr₄
  have hb₆ := ComputableInPolyTime.snd encBits encBits |>.comp hr₄
  have hfk := ComputableInPolyTime.fst F.encKDFInput encDrawnTransferData |>.comp hqp
  have htd := ComputableInPolyTime.snd F.encKDFInput encDrawnTransferData |>.comp hqp
  have hkx := F.encKDFInput_secParam_polyTime hfk
  have hkd := F.encKDFInput_groupParameters_polyTime hfk
  have hku := F.encKDFInput_leftPublic_polyTime hfk
  have hkkey := F.encKDFInput_key_polyTime hfk
  have hσ := encDrawnTransferData_choiceBit_polyTime htd
  have hm₀ := encDrawnTransferData_offer0_polyTime htd
  have hm₁ := encDrawnTransferData_offer1_polyTime htd
  have hchosen := ComputableInPolyTime.ite' hσ hm₁ hm₀
  have hother := ComputableInPolyTime.ite' hσ hm₀ hm₁
  have hcmask := kdfMask_polyTime F hH hkd hku hchosen
  have homask : ComputableInPolyTime (fun q : (F.KDFInput × DrawnTransferData) × _ =>
      BitString.listXor q.fst.fst.key.length [q.fst.fst.key,
        if q.fst.snd.choiceBit = true then q.fst.snd.offer0 else q.fst.snd.offer1])
      (encProd encKD encB6) encBits :=
    ComputableInPolyTime.bitsXorWithInput (ComputableInPolyTime.length_bits.comp hkkey)
      ((ComputableInPolyTime.cons encBits).comp
        (hkkey.prod ((ComputableInPolyTime.cons encBits).comp (hother.prod (.const [])))))
  have hmasked := ComputableInPolyTime.encoding_comp
    (ComputableInPolyTime.ite' hσ (homask.prod hcmask) (hcmask.prod homask))
  have htJ := kdfSimDDHOTTransferWords_polyTime F hkd hσ hku hmasked hb₁ hb₂ hb₃ hb₄ hb₅ hb₆
  have htsPre := (ComputableInPolyTime.listAppend encPlainTransferWords).comp
    ((encDrawnTransferData_prefixTransfers_polyTime htd).prod
      ((ComputableInPolyTime.cons encPlainTransferWords).comp (htJ.prod (.const []))))
  have hansPre := (ComputableInPolyTime.listAppend encBits).comp
    ((encDrawnTransferData_prefixAnswers_polyTime htd).prod
      ((ComputableInPolyTime.cons encBits).comp (hchosen.prod (.const []))))
  exact isPPTOn_finishTransferWord F H c W msgLen heff hH hmsg hW hkx hkd htd htsPre hansPre

/-- **Certified key-derivation distinguisher** for the drawn-transfer hybrid
(`kdfDDHDrawnTransferWord`): plays `F.kdfIdealGame` / `F.kdfRealGame` at the drawn transfer `td`. -/
noncomputable def kdfTransferOfWord {Fn : Type} (Gs : Scheme Fn)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
    (EWord : ℕ × F.Desc → ProbComp DrawnTransferData)
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool)
    (msgLen : ℕ → ℕ) : F.KDFDistinguisher :=
  fun n d u v key => do
    let td ← EWord (n, d)
    if td.done then
      finishTransferWord Gs F H W msgLen n d td td.prefixTransfers td.prefixAnswers
    else
      let aBits ← F.sampleExpBits n d
      let bBits ← F.sampleExpBits n d
      let r'Bits ← F.sampleExpBits n d
      let s'Bits ← F.sampleExpBits n d
      let kBits ← F.sampleExpBits n d
      let cBits ← F.sampleExpBits n d
      kdfTransferTail Gs F H W msgLen (⟨⟨n, d, u, v⟩, key⟩, td) aBits bBits r'Bits s'Bits
        kBits cBits

private theorem isPPTOn_sampleExpBits_six_bind {α : Type} {enc : α ↪ List Bool}
    (F : PrimeOrderGroupFamily) {n : α → ℕ} {d : α → F.Desc}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    {tail : α → List Bool → List Bool → List Bool → List Bool → List Bool → List Bool →
      ProbComp Bool}
    (htail : IsPPTOn (encProd enc (encProd encBits (encProd encBits (encProd encBits
      (encProd encBits (encProd encBits encBits)))))) encBool fun q =>
      tail q.fst q.snd.fst q.snd.snd.fst q.snd.snd.snd.fst q.snd.snd.snd.snd.fst
        q.snd.snd.snd.snd.snd.fst q.snd.snd.snd.snd.snd.snd) :
    IsPPTOn enc encBool (fun a => do
      let s₁ ← F.sampleExpBits (n a) (d a)
      let s₂ ← F.sampleExpBits (n a) (d a)
      let s₃ ← F.sampleExpBits (n a) (d a)
      let s₄ ← F.sampleExpBits (n a) (d a)
      let s₅ ← F.sampleExpBits (n a) (d a)
      let s₆ ← F.sampleExpBits (n a) (d a)
      tail a s₁ s₂ s₃ s₄ s₅ s₆) := by
  have hs {γ : Type} {encγ : γ ↪ List Bool} {f : γ → α}
      (hf : ComputableInPolyTime f encγ enc) :
      IsPPTOn encγ encBits fun g => F.sampleExpBits (n (f g)) (d (f g)) :=
    F.isPPTOn_sampleExpBits (hn.comp hf) (hd.comp hf)
  have hp1 := ComputableInPolyTime.fst enc encBits
  have hp2 := hp1.comp (ComputableInPolyTime.fst _ encBits)
  have hp3 := hp2.comp (ComputableInPolyTime.fst _ encBits)
  have hp4 := hp3.comp (ComputableInPolyTime.fst _ encBits)
  have hp5 := hp4.comp (ComputableInPolyTime.fst _ encBits)
  have hreassoc : ComputableInPolyTime (fun q : (((((α × List Bool) × List Bool) × List Bool) ×
      List Bool) × List Bool) × List Bool =>
      (q.fst.fst.fst.fst.fst.fst, q.fst.fst.fst.fst.fst.snd, q.fst.fst.fst.fst.snd,
        q.fst.fst.fst.snd, q.fst.fst.snd, q.fst.snd, q.snd))
      (encProd (encProd (encProd (encProd (encProd (encProd enc encBits) encBits) encBits)
        encBits) encBits) encBits)
      (encProd enc (encProd encBits (encProd encBits (encProd encBits
        (encProd encBits (encProd encBits encBits)))))) := by fun_prop
  exact (hs .id').bind_with <| (hs hp1).bind_with <| (hs hp2).bind_with <|
    (hs hp3).bind_with <| (hs hp4).bind_with <| (hs hp5).bind_with <| htail.preprocess hreassoc

private theorem isPPTOn_sampleExpBits_five_bind {α : Type} {enc : α ↪ List Bool}
    (F : PrimeOrderGroupFamily) {n : α → ℕ} {d : α → F.Desc}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    {tail : α → List Bool → List Bool → List Bool → List Bool → List Bool → ProbComp Bool}
    (htail : IsPPTOn (encProd enc (encProd encBits (encProd encBits (encProd encBits
      (encProd encBits encBits))))) encBool fun q =>
      tail q.fst q.snd.fst q.snd.snd.fst q.snd.snd.snd.fst q.snd.snd.snd.snd.fst
        q.snd.snd.snd.snd.snd) :
    IsPPTOn enc encBool (fun a => do
      let s₁ ← F.sampleExpBits (n a) (d a)
      let s₂ ← F.sampleExpBits (n a) (d a)
      let s₃ ← F.sampleExpBits (n a) (d a)
      let s₄ ← F.sampleExpBits (n a) (d a)
      let s₅ ← F.sampleExpBits (n a) (d a)
      tail a s₁ s₂ s₃ s₄ s₅) := by
  have hs {γ : Type} {encγ : γ ↪ List Bool} {f : γ → α}
      (hf : ComputableInPolyTime f encγ enc) :
      IsPPTOn encγ encBits fun g => F.sampleExpBits (n (f g)) (d (f g)) :=
    F.isPPTOn_sampleExpBits (hn.comp hf) (hd.comp hf)
  have hp1 := ComputableInPolyTime.fst enc encBits
  have hp2 := hp1.comp (ComputableInPolyTime.fst _ encBits)
  have hp3 := hp2.comp (ComputableInPolyTime.fst _ encBits)
  have hp4 := hp3.comp (ComputableInPolyTime.fst _ encBits)
  have hreassoc : ComputableInPolyTime (fun q : ((((α × List Bool) × List Bool) × List Bool) ×
      List Bool) × List Bool =>
      (q.fst.fst.fst.fst.fst, q.fst.fst.fst.fst.snd, q.fst.fst.fst.snd,
        q.fst.fst.snd, q.fst.snd, q.snd))
      (encProd (encProd (encProd (encProd (encProd enc encBits) encBits) encBits)
        encBits) encBits)
      (encProd enc (encProd encBits (encProd encBits (encProd encBits
        (encProd encBits encBits))))) := by fun_prop
  exact (hs .id').bind_with <| (hs hp1).bind_with <| (hs hp2).bind_with <|
    (hs hp3).bind_with <| (hs hp4).bind_with <| htail.preprocess hreassoc

/-- `kdfTransferOfWord` is uniform strict PPT whenever `EWord` and `W` are PPT. -/
theorem isPPT_kdfTransferOfWord {Fn : Type} {Gs : Scheme Fn} {encFn : Fn ↪ List Bool}
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs}
    {EWord : ℕ × F.Desc → ProbComp DrawnTransferData}
    {W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool}
    {msgLen : ℕ → ℕ}
    (hEWord : IsPPTOn (encProd encUnary F.encDesc) encDrawnTransferData EWord)
    (heff : Gs.IsEfficient encFn) (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsg : ComputableInPolyTime msgLen encUnary encUnary)
    (hW : IsPPTOn (encGuessInputFields (kdfDDHProbEncoding Gs F H c)) encBool W) :
    (kdfTransferOfWord Gs F H EWord W msgLen).IsPPT := by
  let encK := F.encKDFInput
  have hE : IsPPTOn encK encDrawnTransferData (fun x : F.KDFInput =>
      EWord (x.secParam, x.groupParameters)) :=
    hEWord.preprocess ((F.encKDFInput_secParam_polyTime .id').prod
      (F.encKDFInput_groupParameters_polyTime .id'))
  have hfk := ComputableInPolyTime.fst F.encKDFInput encDrawnTransferData
  have hkx := F.encKDFInput_secParam_polyTime hfk
  have hkd := F.encKDFInput_groupParameters_polyTime hfk
  have hktd := ComputableInPolyTime.snd F.encKDFInput encDrawnTransferData
  have hdone := isPPTOn_finishTransferWord F H c W msgLen heff hH hmsg hW hkx hkd hktd
    (encDrawnTransferData_prefixTransfers_polyTime hktd)
    (encDrawnTransferData_prefixAnswers_polyTime hktd)
  have hbranch := isPPTOn_sampleExpBits_six_bind F hkx hkd
    (isPPTOn_kdfTransferTail (F := F) heff hH hmsg hW)
  have hcond := IsPPTOn.cond (encDrawnTransferData_done_polyTime hktd) hdone hbranch
  exact (hE.bind_with hcond).congr fun x => by
    simp only [kdfTransferOfWord, pmf_norm]
    rfl

private def ddhSimDDHOTTransferWords (F : PrimeOrderGroupFamily) (d : F.Desc) (σ : Bool)
    (u v w : F.Carrier d) (m₀Word m₁Word masked bBits rBits sBits : List Bool) :
    PlainTransferWords :=
  let q := F.order d
  let b := BitString.binaryValue bBits
  let r := BitString.binaryValue rBits
  let s := BitString.binaryValue sBits
  let e := (r : ZMod q) • F.generator d + (s : ZMod q) • u
  let chosen := F.encode d ((b : ZMod q) • e)
  let other := F.encode d (w - (b : ZMod q) • v)
  let msg3 := ddhOTPairWordsRaw
    (if σ then F.encode d v else F.encode d e)
    (F.add (d, if σ then other else chosen, m₀Word))
    (if σ then F.encode d e else F.encode d v)
    (F.add (d, if σ then chosen else other, m₁Word))
  ⟨bBits, F.encode d u, msg3, masked⟩

@[local fun_prop]
private theorem ddhSimDDHOTTransferWords_polyTime {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) {d : γ → F.Desc} {σ : γ → Bool}
    {u v w : (a : γ) → F.Carrier (d a)}
    {m₀Word m₁Word masked bBits rBits sBits : γ → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hσ : ComputableInPolyTime σ enc encBool)
    (hu : ComputableInPolyTime (fun a => F.encode (d a) (u a)) enc encBits)
    (hv : ComputableInPolyTime (fun a => F.encode (d a) (v a)) enc encBits)
    (hw : ComputableInPolyTime (fun a => F.encode (d a) (w a)) enc encBits)
    (hm₀ : ComputableInPolyTime m₀Word enc encBits)
    (hm₁ : ComputableInPolyTime m₁Word enc encBits)
    (hmasked : ComputableInPolyTime masked enc encBits)
    (hb : ComputableInPolyTime bBits enc encBits) (hr : ComputableInPolyTime rBits enc encBits)
    (hs : ComputableInPolyTime sBits enc encBits) :
    ComputableInPolyTime (fun a => ddhSimDDHOTTransferWords F (d a) (σ a) (u a) (v a) (w a)
      (m₀Word a) (m₁Word a) (masked a) (bBits a) (rBits a) (sBits a))
      enc encPlainTransferWords := by
  have he := PrimeOrderGroupFamily.computableInPolyTime_encode_add hd
    (encode_smul_gen_polyTime F hd hr)
    (PrimeOrderGroupFamily.computableInPolyTime_encode_natCast_smul hd
      (ComputableInPolyTime.bitsBinaryValue.comp hs) hu)
  have hchosen := PrimeOrderGroupFamily.computableInPolyTime_encode_natCast_smul hd
    (ComputableInPolyTime.bitsBinaryValue.comp hb) he
  have hother := PrimeOrderGroupFamily.computableInPolyTime_encode_sub hd hw
    (PrimeOrderGroupFamily.computableInPolyTime_encode_natCast_smul hd
      (ComputableInPolyTime.bitsBinaryValue.comp hb) hv)
  have hmsg3 := ddhOTPairWordsRaw_polyTime
    (ComputableInPolyTime.ite' hσ hv he)
    (F.computableInPolyTime_add.comp
      (hd.prod ((ComputableInPolyTime.ite' hσ hother hchosen).prod hm₀)))
    (ComputableInPolyTime.ite' hσ he hv)
    (F.computableInPolyTime_add.comp
      (hd.prod ((ComputableInPolyTime.ite' hσ hchosen hother).prod hm₁)))
  exact encPlainTransferWords_mk_polyTime hb hu hmsg3 hmasked

private noncomputable def ddhTransferTail {Fn : Type} (Gs : Scheme Fn)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool)
    (msgLen : ℕ → ℕ) (p : F.DDHInput × DrawnTransferData)
    (r₀Bits r₁Bits bBits rBits sBits : List Bool) : ProbComp Bool :=
  let d := p.fst.groupParameters
  let r₀ := (BitString.binaryValue r₀Bits : ZMod (F.order d)) • F.generator d
  let r₁ := (BitString.binaryValue r₁Bits : ZMod (F.order d)) • F.generator d
  let σ := p.snd.choiceBit
  let chosenMsg := if σ then p.snd.offer1 else p.snd.offer0
  let masked := encProd encBits encBits
    (F.kdfMask H d r₀ p.snd.offer0, F.kdfMask H d r₁ p.snd.offer1)
  let tJ := ddhSimDDHOTTransferWords F d σ p.fst.leftPublic p.fst.rightPublic
    p.fst.candidateShared (F.encode d r₀) (F.encode d r₁) masked bBits rBits sBits
  finishTransferWord Gs F H W msgLen p.fst.secParam d p.snd
    (p.snd.prefixTransfers ++ [tJ]) (p.snd.prefixAnswers ++ [chosenMsg])

private theorem isPPTOn_ddhTransferTail {Fn : Type} {Gs : Scheme Fn} {encFn : Fn ↪ List Bool}
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs}
    {W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool}
    {msgLen : ℕ → ℕ}
    (heff : Gs.IsEfficient encFn) (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsg : ComputableInPolyTime msgLen encUnary encUnary)
    (hW : IsPPTOn (encGuessInputFields (kdfDDHProbEncoding Gs F H c)) encBool W) :
    IsPPTOn (encProd (encProd F.encDDHInput encDrawnTransferData) (encProd encBits (encProd encBits
      (encProd encBits (encProd encBits encBits))))) encBool fun q =>
      ddhTransferTail Gs F H W msgLen q.fst q.snd.fst q.snd.snd.fst q.snd.snd.snd.fst
        q.snd.snd.snd.snd.fst q.snd.snd.snd.snd.snd := by
  let encDD := encProd F.encDDHInput encDrawnTransferData
  let encB5 := encProd encBits (encProd encBits (encProd encBits (encProd encBits encBits)))
  have hqp := ComputableInPolyTime.fst encDD encB5
  have hqb := ComputableInPolyTime.snd encDD encB5
  have hb₀ := ComputableInPolyTime.fst encBits _ |>.comp hqb
  have hr₀' := ComputableInPolyTime.snd encBits _ |>.comp hqb
  have hb₁ := ComputableInPolyTime.fst encBits _ |>.comp hr₀'
  have hr₁' := ComputableInPolyTime.snd encBits _ |>.comp hr₀'
  have hb₂ := ComputableInPolyTime.fst encBits _ |>.comp hr₁'
  have hr₂' := ComputableInPolyTime.snd encBits _ |>.comp hr₁'
  have hb₃ := ComputableInPolyTime.fst encBits encBits |>.comp hr₂'
  have hb₄ := ComputableInPolyTime.snd encBits encBits |>.comp hr₂'
  have hfd := ComputableInPolyTime.fst F.encDDHInput encDrawnTransferData |>.comp hqp
  have htd := ComputableInPolyTime.snd F.encDDHInput encDrawnTransferData |>.comp hqp
  have hdx := F.encDDHInput_secParam_polyTime hfd
  have hdd := F.encDDHInput_groupParameters_polyTime hfd
  have hdu := F.encDDHInput_leftPublic_polyTime hfd
  have hdv := F.encDDHInput_rightPublic_polyTime hfd
  have hdw := F.encDDHInput_candidateShared_polyTime hfd
  have hσ := encDrawnTransferData_choiceBit_polyTime htd
  have hm₀ := encDrawnTransferData_offer0_polyTime htd
  have hm₁ := encDrawnTransferData_offer1_polyTime htd
  have hchosen := ComputableInPolyTime.ite' hσ hm₁ hm₀
  have hr₀E := encode_smul_gen_polyTime F hdd hb₀
  have hr₁E := encode_smul_gen_polyTime F hdd hb₁
  have hmasked := ComputableInPolyTime.encoding_comp
    ((kdfMask_polyTime F hH hdd hr₀E hm₀).prod (kdfMask_polyTime F hH hdd hr₁E hm₁))
  have htJ := ddhSimDDHOTTransferWords_polyTime F hdd hσ hdu hdv hdw hr₀E hr₁E hmasked hb₂ hb₃ hb₄
  have htsPre := (ComputableInPolyTime.listAppend encPlainTransferWords).comp
    ((encDrawnTransferData_prefixTransfers_polyTime htd).prod
      ((ComputableInPolyTime.cons encPlainTransferWords).comp (htJ.prod (.const []))))
  have hansPre := (ComputableInPolyTime.listAppend encBits).comp
    ((encDrawnTransferData_prefixAnswers_polyTime htd).prod
      ((ComputableInPolyTime.cons encBits).comp (hchosen.prod (.const []))))
  exact isPPTOn_finishTransferWord F H c W msgLen heff hH hmsg hW hdx hdd htd htsPre hansPre

/-- **Certified DDH distinguisher** for the drawn-transfer hybrid (`kdfDDHDrawnTransferWord`):
plays `F.ddhRealGame` / `F.ddhRandomGame` at the drawn transfer `td`. -/
noncomputable def ddhTransferOfWord {Fn : Type} (Gs : Scheme Fn)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
    (EWord : ℕ × F.Desc → ProbComp DrawnTransferData)
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool)
    (msgLen : ℕ → ℕ) : F.DDHDistinguisher :=
  fun n d u v w => do
    let td ← EWord (n, d)
    if td.done then
      finishTransferWord Gs F H W msgLen n d td td.prefixTransfers td.prefixAnswers
    else
      let r₀Bits ← F.sampleExpBits n d
      let r₁Bits ← F.sampleExpBits n d
      let bBits ← F.sampleExpBits n d
      let rBits ← F.sampleExpBits n d
      let sBits ← F.sampleExpBits n d
      ddhTransferTail Gs F H W msgLen (⟨⟨n, d, u, v⟩, w⟩, td) r₀Bits r₁Bits bBits rBits sBits

/-- `ddhTransferOfWord` is uniform strict PPT whenever `EWord` and `W` are PPT. -/
theorem isPPT_ddhTransferOfWord {Fn : Type} {Gs : Scheme Fn} {encFn : Fn ↪ List Bool}
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs}
    {EWord : ℕ × F.Desc → ProbComp DrawnTransferData}
    {W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool}
    {msgLen : ℕ → ℕ}
    (hEWord : IsPPTOn (encProd encUnary F.encDesc) encDrawnTransferData EWord)
    (heff : Gs.IsEfficient encFn) (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsg : ComputableInPolyTime msgLen encUnary encUnary)
    (hW : IsPPTOn (encGuessInputFields (kdfDDHProbEncoding Gs F H c)) encBool W) :
    (ddhTransferOfWord Gs F H EWord W msgLen).IsPPT := by
  let encD := F.encDDHInput
  have hE : IsPPTOn encD encDrawnTransferData (fun x : F.DDHInput =>
      EWord (x.secParam, x.groupParameters)) :=
    hEWord.preprocess ((F.encDDHInput_secParam_polyTime .id').prod
      (F.encDDHInput_groupParameters_polyTime .id'))
  have hfd := ComputableInPolyTime.fst F.encDDHInput encDrawnTransferData
  have hdx := F.encDDHInput_secParam_polyTime hfd
  have hdd := F.encDDHInput_groupParameters_polyTime hfd
  have hdtd := ComputableInPolyTime.snd F.encDDHInput encDrawnTransferData
  have hdone := isPPTOn_finishTransferWord F H c W msgLen heff hH hmsg hW hdx hdd hdtd
    (encDrawnTransferData_prefixTransfers_polyTime hdtd)
    (encDrawnTransferData_prefixAnswers_polyTime hdtd)
  have hbranch := isPPTOn_sampleExpBits_five_bind F hdx hdd
    (isPPTOn_ddhTransferTail (F := F) heff hH hmsg hW)
  have hcond := IsPPTOn.cond (encDrawnTransferData_done_polyTime hdtd) hdone hbranch
  exact (hE.bind_with hcond).congr fun x => by
    simp only [ddhTransferOfWord, pmf_norm]
    rfl

private theorem ddhOTProbProtocol_realJoint_evalCoal (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (K : Finset (Fin 2)) (hK : K = evalCoal)
    (x : (s : Fin 2) → OTIn (F.Carrier d) s) :
    (F.ddhOTProbProtocol n d).realJoint noOracleWorld K x =
      ((F.ddhOTProbProtocol n d).realJoint noOracleWorld evalCoal x).map
        (fun r => (fun i : K => r.fst ⟨i.val, hK ▸ i.property⟩, r.snd)) := by
  subst hK
  exact (PMF.map_id _).symm

private theorem map_realJoint_maskedOT_ddhOTProb (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc)
    (q : (s : Fin 2) → OTIn (List Bool) s) :
    (((maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)).compose fun _ =>
        F.ddhOTProbProtocol n d).realJoint noOracleWorld evalCoal q).map
      (fun res => (transferWordsOfMaskedDDH F d
          (res.fst ⟨1, Finset.mem_singleton_self 1⟩).coins
          (res.fst ⟨1, Finset.mem_singleton_self 1⟩).received, (res.snd 1 : List Bool))) =
      ProbComp.eval (realMaskedDDHTransferWords F H n d (q 1) (q 0).fst (q 0).snd) := by
  let m : List Bool × List Bool := q 0
  let b : Bool := q 1
  have hq_eta : q = Fin.cases (motive := OTIn (List Bool)) m (fun _ => b) := by
    funext i
    fin_cases i <;> rfl
  rw [hq_eta]
  have hsubJ : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal = evalCoal := by decide
  rw [Protocol.realJoint_compose_eq_kernelRun]
  have hpi : ProbComp.eval (OracleComp.pi (maskedOT (F.kdfMask H d) (F.kdfMask H d)
      (F.kdfPadsProb n d)).sampleCoins) =
      (ProbComp.eval (F.kdfPadsProb n d)).bind fun r =>
        PMF.pure (Fin.cases (motive := MaskedOTCoins (F.Carrier d)) r fun _ => ()) := by
    simp only [maskedOT, OracleComp.pi_succ, ProbComp.eval_bind, Fin.cases_succ]
    refine congrArg (ProbComp.eval (F.kdfPadsProb n d)).bind (funext fun r =>
      congrArg PMF.pure (funext fun i => ?_))
    fin_cases i <;> rfl
  rw [hpi]
  dsimp only [maskedOT]
  simp only [kernelRun_oracle, ddhOTProbProtocol_realJoint_evalCoal F n d _ hsubJ]
  have hq0 : Fin.cases (motive := OTIn (List Bool)) m (fun _ => b) 0 = m := rfl
  have hq1 : Fin.cases (motive := OTIn (List Bool)) m (fun _ => b) 1 = b := rfl
  have hmc0 : ∀ (p : F.Carrier d × F.Carrier d),
      Fin.cases (motive := MaskedOTCoins (F.Carrier d)) p (fun _ => ()) 0 = p := fun _ => rfl
  have hmc1 : ∀ (p : F.Carrier d × F.Carrier d),
      Fin.cases (motive := MaskedOTCoins (F.Carrier d)) p (fun _ => ()) 1 = () := fun _ => rfl
  have hmo1 : ∀ st, maskedOTOutput (G := F.Carrier d) (M := List Bool) (F.kdfMask H d) 1 st =
      (let b' : Bool := st.1.1.1
       F.kdfMask H d (st.1.2 1 rfl) (if b' then (st.2 rfl).2 else (st.2 rfl).1)) := fun _ => rfl
  have hdv1 : ∀ {q : ℕ} [Module (ZMod q) (F.Carrier d)] {C₀ C₁ : Type} (g : F.Carrier d)
      (proj₀ : C₀ → DDHOTSenderCoins q) (proj₁ : C₁ → ZMod q)
      (x : (i : Fin 2) → OTIn (F.Carrier d) i) (raw₀ : C₀) (raw₁ : C₁),
      ddhOTViewsWith g proj₀ proj₁ x raw₀ raw₁ 1 =
        ddhOTReceiverViewWith (x 1) raw₁ ((proj₀ raw₀).exponent • g)
          (ddhOTSenderReplyUnchecked g (x 0) (proj₀ raw₀)
            (ddhOTReceiverMsg g (x 1) (proj₁ raw₁) ((proj₀ raw₀).exponent • g))) :=
    fun _ _ _ _ _ _ => rfl
  simp only [kernelRun,
    PrimeOrderGroupFamily.ddhOTProbProtocol, evalWith_ddhOTProtocolWith, Protocol.realJoint,
    realMaskedDDHTransferWords, realMaskedDDHTransferWordsWith,
    PrimeOrderGroupFamily.kdfPadsProb, PrimeOrderGroupFamily.sampleDDHOTSenderBitCoins,
    DDHOTSenderBitCoins.toSenderCoins, hq0, hq1, hmc0, hmc1, hmo1, hdv1, maskedOTMsg,
    transferWordsOfMaskedDDH, ddhOTPairWords, ddhOTReceiverViewWith,
    ddhOTSenderReplyUnchecked, ddhOTReceiverMsg, pushRoundReceivedRestrict,
    Schedule.Received.append, Schedule.Received.split, Round.deliverMessage,
    Prod.map_apply, Finset.restrict, pushTupleRestrict, pushScheduleReceivedRestrict,
    Schedule.compose, ddhOTSchedule, maskedOTSchedule, pmf_norm]
  peel_binds r₀Bits r₁Bits aBits r₀'Bits s₀'Bits r₁'Bits s₁'Bits bBits
  refine congrArg PMF.pure (Prod.ext ?_ ?_)
  · cases b
    · simp only [Bool.false_eq_true, ite_false, ddhOTSenderReply, add_sub_cancel, ite_true]
      rfl
    · simp only [ite_true, ddhOTSenderReply, sub_add_cancel]
      rfl
  · cases b
    · simp only [Bool.false_eq_true, ite_false, ddhOTSenderReply, add_sub_cancel, ite_true,
        ddhOTReceiverOutput, ddhOTReceiverOutput_encryptBranch]
      rfl
    · simp only [ite_true, ddhOTSenderReply, sub_add_cancel,
        ddhOTReceiverOutput, ddhOTReceiverOutput_encryptBranch]
      rfl

private theorem maskedOT_ddhOTProb_realJoint_evalCoal (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc)
    (K : Finset (Fin 2)) (hK : K = evalCoal) (q : (s : Fin 2) → OTIn (List Bool) s) :
    (((maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)).compose fun _ =>
        F.ddhOTProbProtocol n d).realJoint noOracleWorld K q) =
      ((((maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)).compose fun _ =>
        F.ddhOTProbProtocol n d).realJoint noOracleWorld evalCoal q).map
        fun r => (fun i : K => r.fst ⟨i.val, hK ▸ i.property⟩, r.snd)) := by
  subst hK
  exact (PMF.map_id _).symm

private theorem simSeqTransfersWord_map_eq_mapM (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n msgLen : ℕ) (d : F.Desc) :
    ∀ qs : List (Bool × List Bool × List Bool),
      simSeqTransfersWord F H n msgLen qs.length d (qs.map Prod.fst)
        (qs.map fun q => if q.fst then q.snd.snd else q.snd.fst) =
      qs.mapM fun q =>
        simMaskedDDHTransferWords F H n msgLen d q.fst (if q.fst then q.snd.snd else q.snd.fst)
  | [] => by simp [simSeqTransfersWord]
  | q :: qs => by
    rw [List.length_cons, simSeqTransfersWord, List.range_succ_eq_map, List.mapM_cons,
      List.mapM_cons, List.mapM_map]
    simp only [Function.comp_def, List.map_cons, List.getD_cons_zero]
    refine congrArg (Bind.bind _) (funext fun hd => ?_)
    have ih := simSeqTransfersWord_map_eq_mapM F H n msgLen d qs
    simp only [simSeqTransfersWord] at ih
    refine congrArg (Bind.bind · fun tl => pure (hd :: tl)) ?_
    simpa only [List.getD_cons_succ] using ih

private def otQueryChosen (q : (s : Fin 2) → OTIn (List Bool) s) : List Bool :=
  let b : Bool := q 1
  if b then (q 0).snd else (q 0).fst

private theorem eval_idealJoint_maskedOT_ddhOT_map (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n msgLen : ℕ) (d : F.Desc)
    (Sm : (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hSm : Sm {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList msgLen))
    (hS₂ : S₂ {1} = F.ddhOTReceiverSimProb n d)
    (J : Finset (Fin 2)) (hJ : J = evalCoal) (q : (s : Fin 2) → OTIn (List Bool) s) :
    (ProbComp.eval (idealJoint (otWorld (List Bool) ()) J
        (composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
          (Sm J) (fun _ => S₂)) q)).map
      (fun r => (transferWordsOfMaskedDDH F d
          (r.fst ⟨1, hJ ▸ Finset.mem_singleton_self 1⟩).coins
          (r.fst ⟨1, hJ ▸ Finset.mem_singleton_self 1⟩).received, r.snd)) =
      (ProbComp.eval (simMaskedDDHTransferWords F H n msgLen d (q 1) (otQueryChosen q))).map
        fun w => (w, otOutputs q) := by
  subst hJ
  have hsim0 := transferWords_maskedOT_ddhOT_sim F H n msgLen d Sm S₂ hSm hS₂ (q 1)
    (otQueryChosen q)
  rw [eval_idealJoint]
  simp only [otWorld, otFunctionality, Functionality.ofDeterministic, ProbComp.eval_pure,
    PMF.pure_bind, PMF.map_comp, Function.comp_def]
  have hceq : composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
      (Sm evalCoal) (fun _ => S₂) (evalCoal.restrict q) (evalCoal.restrict (otOutputs q)) =
      composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)) (Sm evalCoal)
        (fun _ => S₂)
        (fun i => (Finset.mem_singleton.mp i.property).symm ▸ (q 1 : OTIn (List Bool) 1))
        (fun i => (Finset.mem_singleton.mp i.property).symm ▸
          (otQueryChosen q : OTOut (List Bool) 1)) := by
    refine congr (congrArg
      (composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
        (Sm evalCoal) (fun _ => S₂)) ?_) ?_
    · funext ⟨u, hu⟩
      obtain rfl : u = 1 := Finset.mem_singleton.mp hu
      rfl
    · funext ⟨u, hu⟩
      obtain rfl : u = 1 := Finset.mem_singleton.mp hu
      dsimp only [Finset.restrict, otOutputs, otQueryChosen]
      cases (q 1 : Bool) <;> rfl
  rw [hceq]
  rw [← hsim0, PMF.map_comp]
  rfl

private theorem eval_kernelRun_seqOTSteps_map_bind
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc)
    (Sm : (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (OTOut (F.Carrier d)) J)
    (k : ℕ) {State Out : Fin 2 → Type}
    (query : Fin (k + 1) → (s : Fin 2) → State s → OTIn (List Bool) s)
    (output : (s : Fin 2) → State s → (Fin (k + 1) → OTOut (List Bool) s) → Out s)
    (st : (i : Fin 2) → State i)
    (hsubJ : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal = evalCoal) :
    ((ProbComp.eval (idealJoint (otWorld (List Bool) ())
          (subCoalition (Function.Embedding.refl (Fin 2)) evalCoal)
          (composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
            (Sm _) (fun () => S₂)) (fun s => query 0 s (st s)))).bind fun r =>
        (ProbComp.eval ((List.finRange k).mapM fun t =>
          simMaskedDDHTransferWords F H n (msgLen n) d (query t.succ 1 (st 1))
            (otQueryChosen fun s => query t.succ s (st s)))).map fun tl =>
          (transferWordsOfMaskedDDH F d
            (r.fst ⟨1, hsubJ ▸ Finset.mem_singleton_self 1⟩).coins
            (r.fst ⟨1, hsubJ ▸ Finset.mem_singleton_self 1⟩).received :: tl,
           fun i => output i (st i) (Fin.cons (r.snd i) fun t =>
            Fin.cases (motive := fun i => OTOut (List Bool) i)
              () (fun _ => otQueryChosen fun s => query t.succ s (st s)) i))) =
      ((ProbComp.eval (idealJoint (otWorld (List Bool) ())
          (subCoalition (Function.Embedding.refl (Fin 2)) evalCoal)
          (composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
            (Sm _) (fun () => S₂)) (fun s => query 0 s (st s)))).map fun r =>
          (transferWordsOfMaskedDDH F d
            (r.fst ⟨1, hsubJ ▸ Finset.mem_singleton_self 1⟩).coins
            (r.fst ⟨1, hsubJ ▸ Finset.mem_singleton_self 1⟩).received, r.snd)).bind fun wr =>
        (ProbComp.eval ((List.finRange k).mapM fun t =>
          simMaskedDDHTransferWords F H n (msgLen n) d (query t.succ 1 (st 1))
            (otQueryChosen fun s => query t.succ s (st s)))).map fun tl =>
          (wr.fst :: tl, fun i => output i (st i) (Fin.cons (wr.snd i) fun t =>
            Fin.cases (motive := fun i => OTOut (List Bool) i)
              () (fun _ => otQueryChosen fun s => query t.succ s (st s)) i)) := by
  rw [PMF.bind_map]
  rfl

private theorem eval_kernelRun_seqOTSteps_map_ih
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc)
    (Sm : (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (OTOut (F.Carrier d)) J)
    (k : ℕ) {State Out : Fin 2 → Type}
    (query : Fin (k + 1) → (s : Fin 2) → State s → OTIn (List Bool) s)
    (output : (s : Fin 2) → State s → (Fin (k + 1) → OTOut (List Bool) s) → Out s)
    (st : (i : Fin 2) → State i)
    (hsubJ : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal = evalCoal)
    (r : ((s : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal) →
        PartyView ((otSpec (List Bool)).Query ())
          (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
            (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
          (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (maskedOTSchedule (F.Carrier d) (List Bool))) s) ×
      ((s : Fin 2) → OTOut (List Bool) s))
    (hih : (kernelRun (fun _ J q => ProbComp.eval (idealJoint (otWorld (List Bool) ()) J
        (composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
          (Sm J) (fun _ => S₂)) q))
        evalCoal (seqOTSteps k (fun j s st' => query j.succ s st'.fst)
          (fun s st' ans => output s st'.fst (Fin.cons (st'.snd s rfl) ans)))
        (fun i => (st i, Round.deliverOracle (spec := otSpec (List Bool)) (op := ())
          (Function.Embedding.refl (Fin 2)) r.snd i))).map
        (fun res => (transferWordsOfSeqOT F d k (res.fst ⟨1, Finset.mem_singleton_self 1⟩).fst
          (res.fst ⟨1, Finset.mem_singleton_self 1⟩).snd, res.snd)) =
      (ProbComp.eval ((List.finRange k).mapM fun t =>
          simMaskedDDHTransferWords F H n (msgLen n) d (query t.succ 1 (st 1))
            (otQueryChosen fun s => query t.succ s (st s)))).map
        fun suf => (suf, fun i => output i (st i) (Fin.cons (r.snd i) fun t =>
          Fin.cases (motive := fun i => OTOut (List Bool) i)
            () (fun _ => otQueryChosen fun s => query t.succ s (st s)) i))) :
    ((kernelRun (fun _ J q => ProbComp.eval (idealJoint (otWorld (List Bool) ()) J
        (composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
          (Sm J) (fun _ => S₂)) q))
      evalCoal (seqOTSteps k (fun j s st' => query j.succ s st'.fst)
        (fun s st' ans => output s st'.fst (Fin.cons (st'.snd s rfl) ans)))
      (fun i => (st i, Round.deliverOracle (spec := otSpec (List Bool)) (op := ())
        (Function.Embedding.refl (Fin 2)) r.snd i))).map
      (fun res => (transferWordsOfSeqOT F d (k + 1)
        (pushTupleRestrict (Function.Embedding.refl (Fin 2)) evalCoal
          (fun s => (r.fst s).coins) ⟨1, Finset.mem_singleton_self 1⟩,
          (res.fst ⟨1, Finset.mem_singleton_self 1⟩).fst)
        (Schedule.Received.append
          (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) evalCoal
            (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
              (maskedOTSchedule (F.Carrier d) (List Bool)))
            (fun s => (r.fst s).received) ⟨1, Finset.mem_singleton_self 1⟩)
          (res.fst ⟨1, Finset.mem_singleton_self 1⟩).snd), res.snd))) =
    (ProbComp.eval ((List.finRange k).mapM fun t =>
        simMaskedDDHTransferWords F H n (msgLen n) d (query t.succ 1 (st 1))
          (otQueryChosen fun s => query t.succ s (st s)))).map
      fun tl => (transferWordsOfMaskedDDH F d
          (r.fst ⟨1, hsubJ ▸ Finset.mem_singleton_self 1⟩).coins
          (r.fst ⟨1, hsubJ ▸ Finset.mem_singleton_self 1⟩).received :: tl,
        fun i => output i (st i) (Fin.cons (r.snd i) fun t =>
          Fin.cases (motive := fun i => OTOut (List Bool) i)
            () (fun _ => otQueryChosen fun s => query t.succ s (st s)) i)) := by
  have hr_rec : transferWordsOfMaskedDDH F d
        (r.fst ⟨1, hsubJ ▸ Finset.mem_singleton_self 1⟩).coins
        (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) evalCoal
          (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (maskedOTSchedule (F.Carrier d) (List Bool)))
          (fun s => (r.fst s).received) ⟨1, Finset.mem_singleton_self 1⟩) =
      transferWordsOfMaskedDDH F d
        (r.fst ⟨1, hsubJ ▸ Finset.mem_singleton_self 1⟩).coins
        (r.fst ⟨1, hsubJ ▸ Finset.mem_singleton_self 1⟩).received := rfl
  conv_lhs =>
    arg 1
    ext res
    simp only [transferWordsOfSeqOT, Schedule.Received.split_append, pushTupleRestrict, hr_rec]
  have hmap_tl : (PMF.map (fun tl =>
      (transferWordsOfMaskedDDH F d
          (r.fst ⟨1, hsubJ ▸ Finset.mem_singleton_self 1⟩).coins
          (r.fst ⟨1, hsubJ ▸ Finset.mem_singleton_self 1⟩).received :: tl,
        fun i => output i (st i) (Fin.cons (r.snd i) fun t =>
          Fin.cases (motive := fun i => OTOut (List Bool) i)
            () (fun _ => otQueryChosen fun s => query t.succ s (st s)) i)))
      (ProbComp.eval ((List.finRange k).mapM fun t =>
        simMaskedDDHTransferWords F H n (msgLen n) d (query t.succ 1 (st 1))
          (otQueryChosen fun s => query t.succ s (st s))))) =
      PMF.map (fun p : List PlainTransferWords × ((i : Fin 2) → Out i) =>
        (transferWordsOfMaskedDDH F d
          (r.fst ⟨1, hsubJ ▸ Finset.mem_singleton_self 1⟩).coins
          (r.fst ⟨1, hsubJ ▸ Finset.mem_singleton_self 1⟩).received :: p.fst, p.snd))
        (ProbComp.eval ((List.finRange k).mapM fun t =>
          simMaskedDDHTransferWords F H n (msgLen n) d (query t.succ 1 (st 1))
            (otQueryChosen fun s => query t.succ s (st s))) |>.map
          fun suf => (suf, fun i => output i (st i) (Fin.cons (r.snd i) fun t =>
            Fin.cases (motive := fun i => OTOut (List Bool) i)
              () (fun _ => otQueryChosen fun s => query t.succ s (st s)) i))) := by
    rw [PMF.map_comp]
    rfl
  rw [hmap_tl, ← hih, PMF.map_comp]
  rfl

private theorem eval_kernelRun_seqOTSteps_map
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc)
    (Sm : (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hSm : Sm {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : S₂ {1} = F.ddhOTReceiverSimProb n d) :
    ∀ (k : ℕ) {State Out : Fin 2 → Type}
      (query : Fin k → (s : Fin 2) → State s → OTIn (List Bool) s)
      (output : (s : Fin 2) → State s → (Fin k → OTOut (List Bool) s) → Out s)
      (st : (i : Fin 2) → State i),
      (kernelRun (fun _ J q => ProbComp.eval (idealJoint (otWorld (List Bool) ()) J
          (composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
            (Sm J) (fun _ => S₂)) q))
        evalCoal (seqOTSteps k query output) st).map
        (fun res => (transferWordsOfSeqOT F d k (res.fst ⟨1, Finset.mem_singleton_self 1⟩).fst
          (res.fst ⟨1, Finset.mem_singleton_self 1⟩).snd, res.snd)) =
      (ProbComp.eval ((List.finRange k).mapM fun t =>
          simMaskedDDHTransferWords F H n (msgLen n) d (query t 1 (st 1))
            (otQueryChosen fun s => query t s (st s)))).map
        fun suf => (suf, fun i => output i (st i) fun t =>
          Fin.cases (motive := fun i => OTOut (List Bool) i)
            () (fun _ => otQueryChosen fun s => query t s (st s)) i)
  | 0, _, _, query, output, st => by
    simp only [seqOTSteps, kernelRun, transferWordsOfSeqOT, pmf_norm,
      List.replicate_zero, Fin.isValue, Nat.reduceAdd, List.finRange_zero,
      List.mapM_nil, ProbComp.eval_pure, PMF.pure_map]
    refine congrArg PMF.pure (congrArg (Prod.mk []) (funext fun i =>
      congrArg (output i (st i)) (funext fun t => t.elim0)))
  | k + 1, State, Out, query, output, st => by
    dsimp only [seqOTSteps]
    rw [kernelRun_oracle]
    have hsubJ : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal = evalCoal := by decide
    have hhead := eval_idealJoint_maskedOT_ddhOT_map F H n (msgLen n) d Sm S₂ hSm hS₂
      (subCoalition (Function.Embedding.refl (Fin 2)) evalCoal) hsubJ (fun s => query 0 s (st s))
    have hq0 : (fun s => query 0 s (st ((Function.Embedding.refl (Fin 2)) s))) =
        fun s => query 0 s (st s) := rfl
    rw [hq0, PMF.map_bind]
    refine Eq.trans (b := (ProbComp.eval (idealJoint (otWorld (List Bool) ())
        (subCoalition (Function.Embedding.refl (Fin 2)) evalCoal)
        (composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
          (Sm _) (fun _ => S₂)) (fun s => query 0 s (st s)))).bind fun r =>
        (ProbComp.eval ((List.finRange k).mapM fun t =>
          simMaskedDDHTransferWords F H n (msgLen n) d (query t.succ 1 (st 1))
            (otQueryChosen fun s => query t.succ s (st s)))).map fun tl =>
          (transferWordsOfMaskedDDH F d
            (r.fst ⟨1, hsubJ ▸ Finset.mem_singleton_self 1⟩).coins
            (r.fst ⟨1, hsubJ ▸ Finset.mem_singleton_self 1⟩).received :: tl,
           fun i => output i (st i) (Fin.cons (r.snd i) fun t =>
            Fin.cases (motive := fun i => OTOut (List Bool) i)
              () (fun _ => otQueryChosen fun s => query t.succ s (st s)) i)))
      (congrArg (PMF.bind _) (funext fun r => ?_)) ?_
    · rw [PMF.map_comp]
      have hih := eval_kernelRun_seqOTSteps_map F H msgLen n d Sm S₂ hSm hS₂ k
        (fun j s st' => query j.succ s st'.fst)
        (fun s st' ans => output s st'.fst (Fin.cons (st'.snd s rfl) ans))
        (fun i => (st i, Round.deliverOracle (spec := otSpec (List Bool)) (op := ())
          (Function.Embedding.refl (Fin 2)) r.snd i))
      exact eval_kernelRun_seqOTSteps_map_ih F H msgLen n d Sm S₂ k query output st hsubJ r hih
    · rw [eval_kernelRun_seqOTSteps_map_bind F H msgLen n d Sm S₂ k query output st hsubJ,
        hhead, PMF.bind_map]
      simp only [List.finRange_succ, List.mapM_cons, List.mapM_map, Function.comp_def, pmf_norm]
      refine congrArg (PMF.bind _) (funext fun hd => congrArg (PMF.bind _) (funext fun tl => ?_))
      refine congrArg PMF.pure (Prod.ext rfl (funext fun i =>
        congrArg (output i (st i)) (funext fun t => ?_)))
      refine Fin.cases ?_ (fun t' => ?_) t
      · fin_cases i
        · rfl
        · by_cases hb : (query 0 1 (st 1) : Bool) = true <;> simp [otOutputs, otQueryChosen, hb]
      · fin_cases i <;> rfl

private noncomputable def seqOTRoundWordRunner (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc)
    (qs : List (Bool × List Bool × List Bool)) (jCap : ℕ)
    (preTs : List PlainTransferWords) (preAns : List (List Bool))
    (doneCont : List PlainTransferWords → List (List Bool) → ProbComp Bool)
    (chalCont : Bool → List Bool → List Bool → List PlainTransferWords → List (List Bool) →
      List (Bool × List Bool × List Bool) → ProbComp Bool) : ProbComp Bool := do
  let pre ← realSeqTransfersWord F H n d (qs.take jCap)
  let ts := preTs ++ pre.map Prod.fst
  let ans := preAns ++ pre.map Prod.snd
  if h : jCap < qs.length then
    let qj := qs[jCap]
    chalCont qj.fst qj.snd.fst qj.snd.snd ts ans (qs.drop (jCap + 1))
  else
    doneCont ts ans

private theorem seqOTRoundWordRunner_zero (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc)
    (q₀ : Bool × List Bool × List Bool) (qs : List (Bool × List Bool × List Bool))
    (preTs : List PlainTransferWords) (preAns : List (List Bool))
    (doneCont : List PlainTransferWords → List (List Bool) → ProbComp Bool)
    (chalCont : Bool → List Bool → List Bool → List PlainTransferWords → List (List Bool) →
      List (Bool × List Bool × List Bool) → ProbComp Bool) :
    seqOTRoundWordRunner F H n d (q₀ :: qs) 0 preTs preAns doneCont chalCont =
      chalCont q₀.fst q₀.snd.fst q₀.snd.snd preTs preAns qs := by
  simp [seqOTRoundWordRunner, realSeqTransfersWord]

private theorem seqOTRoundWordRunner_succ (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc)
    (q₀ : Bool × List Bool × List Bool) (qs : List (Bool × List Bool × List Bool))
    (jCap : ℕ) (preTs : List PlainTransferWords) (preAns : List (List Bool))
    (doneCont : List PlainTransferWords → List (List Bool) → ProbComp Bool)
    (chalCont : Bool → List Bool → List Bool → List PlainTransferWords → List (List Bool) →
      List (Bool × List Bool × List Bool) → ProbComp Bool) :
    seqOTRoundWordRunner F H n d (q₀ :: qs) (jCap + 1) preTs preAns doneCont chalCont =
      (do
        let wa ← realMaskedDDHTransferWords F H n d q₀.fst q₀.snd.fst q₀.snd.snd
        seqOTRoundWordRunner F H n d qs jCap (preTs ++ [wa.fst]) (preAns ++ [wa.snd])
          doneCont chalCont) := by
  simp only [seqOTRoundWordRunner, realSeqTransfersWord, List.take_succ_cons, List.mapM_cons,
    List.map_cons, List.length_cons, Nat.add_lt_add_iff_right, List.drop_succ_cons, bind_assoc,
    pure_bind, List.append_assoc, List.cons_append, List.nil_append]
  refine congrArg (Bind.bind (realMaskedDDHTransferWords F H n d q₀.fst q₀.snd.fst q₀.snd.snd))
    (funext fun wa => ?_)
  refine congrArg (Bind.bind _) (funext fun pre => ?_)
  split_ifs <;> rfl

private theorem eval_roundDistinguisher_seqOTSteps_split (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc)
    (Sm : (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (k : ℕ) {State Out : Fin 2 → Type}
    (query : Fin (k + 1) → (s : Fin 2) → State s → OTIn (List Bool) s)
    (output : (s : Fin 2) → State s → (Fin (k + 1) → OTOut (List Bool) s) → Out s)
    (st : (i : Fin 2) → State i)
    (preTs : List PlainTransferWords)
    (evalOut : List PlainTransferWords → ((i : Fin 2) → Out i) → ProbComp Bool)
    (vJ : (s : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal) →
      PartyView ((otSpec (List Bool)).Query ())
        (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool))) s)
    (ansJ : (s : Fin 2) → OTOut (List Bool) s)
    (hsub : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal = evalCoal) :
    (kernelRun (fun _ J q => ProbComp.eval (idealJoint (otWorld (List Bool) ()) J
      (composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
        (Sm J) (fun _ => S₂)) q)) evalCoal
      (seqOTSteps k (fun j s st' => query j.succ s st'.fst)
        (fun s st' ans => output s st'.fst (Fin.cons (st'.snd s rfl) ans)))
      (fun i => (st i, Round.deliverOracle (spec := otSpec (List Bool)) (op := ())
        (Function.Embedding.refl (Fin 2)) ansJ i))).bind
      (fun res => ProbComp.eval (evalOut (preTs ++ transferWordsOfSeqOT F d (k + 1)
        (pushTupleRestrict (Function.Embedding.refl (Fin 2)) evalCoal
          (fun s => (vJ s).coins) ⟨1, Finset.mem_singleton_self 1⟩,
          (res.fst ⟨1, Finset.mem_singleton_self 1⟩).fst)
        (Schedule.Received.append
          (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) evalCoal
            (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
              (maskedOTSchedule (F.Carrier d) (List Bool)))
            (fun s => (vJ s).received) ⟨1, Finset.mem_singleton_self 1⟩)
          (res.fst ⟨1, Finset.mem_singleton_self 1⟩).snd)) res.snd)) =
      ((kernelRun (fun _ J q => ProbComp.eval (idealJoint (otWorld (List Bool) ()) J
        (composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
          (Sm J) (fun _ => S₂)) q)) evalCoal
        (seqOTSteps k (fun j s st' => query j.succ s st'.fst)
          (fun s st' ans => output s st'.fst (Fin.cons (st'.snd s rfl) ans)))
        (fun i => (st i, Round.deliverOracle (spec := otSpec (List Bool)) (op := ())
          (Function.Embedding.refl (Fin 2)) ansJ i))).map
        fun res => (transferWordsOfSeqOT F d k
          (res.fst ⟨1, Finset.mem_singleton_self 1⟩).fst
          (res.fst ⟨1, Finset.mem_singleton_self 1⟩).snd, res.snd)).bind
        fun pair => ProbComp.eval (evalOut
          (preTs ++ [transferWordsOfMaskedDDH F d
            (vJ ⟨1, hsub ▸ Finset.mem_singleton_self 1⟩).coins
            (vJ ⟨1, hsub ▸ Finset.mem_singleton_self 1⟩).received] ++ pair.fst)
          pair.snd) := by
  rw [PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun res => congrArg ProbComp.eval (congrArg
    (fun ts => evalOut ts res.snd) ?_))
  rw [List.append_assoc, List.singleton_append]
  congr 1

private theorem eval_roundDistinguisher_seqOTSteps (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (Sm : (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hSm : Sm {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : S₂ {1} = F.ddhOTReceiverSimProb n d)
    (k : ℕ) {State Out : Fin 2 → Type}
    (query : Fin (k + 1) → (s : Fin 2) → State s → OTIn (List Bool) s)
    (output : (s : Fin 2) → State s → (Fin (k + 1) → OTOut (List Bool) s) → Out s)
    (st : (i : Fin 2) → State i)
    (preTs : List PlainTransferWords) (preAns : List (List Bool))
    (evalOut : List PlainTransferWords → ((i : Fin 2) → Out i) → ProbComp Bool)
    (doneCont : List PlainTransferWords → List (List Bool) → ProbComp Bool)
    (hdone : ∀ (ts : List PlainTransferWords) (ans : Fin (k + 1) → List Bool),
      ProbComp.eval (evalOut ts fun i =>
        output i (st i) (Fin.cases (motive := fun s => Fin (k + 1) → OTOut (List Bool) s)
          (fun _ => ()) (fun _ => ans) i)) =
        ProbComp.eval (doneCont ts (preAns ++ List.ofFn ans)))
    (vJ : (s : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal) →
      PartyView ((otSpec (List Bool)).Query ())
        (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool))) s)
    (ansJ : (s : Fin 2) → OTOut (List Bool) s) :
    let sufQs : List (Bool × List Bool × List Bool) := List.ofFn fun t : Fin k =>
      ((query t.succ 1 (st 1) : Bool), (query t.succ 0 (st 0)).fst, (query t.succ 0 (st 0)).snd)
    have hsub : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal = evalCoal := by decide
    ProbComp.eval (roundDistinguisher (otWorld (List Bool))
        (fun _ J => composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
          (Sm J) (fun _ => S₂))
        evalCoal (seqOTSteps k (fun j s st' => query j.succ s st'.fst)
          (fun s st' ans => output s st'.fst (Fin.cons (st'.snd s rfl) ans)))
        st
        (fun res => evalOut (preTs ++ transferWordsOfSeqOT F d (k + 1)
          (res.fst ⟨1, Finset.mem_singleton_self 1⟩).fst
          (res.fst ⟨1, Finset.mem_singleton_self 1⟩).snd) res.snd)
        (vJ, ansJ)) =
      ProbComp.eval (do
        let suf ← simSeqTransfersWord F H n (msgLen n) sufQs.length d
          (sufQs.map Prod.fst) (sufQs.map fun q => if q.fst then q.snd.snd else q.snd.fst)
        let ans₁ : List Bool := ansJ 1
        doneCont
          (preTs ++ [transferWordsOfMaskedDDH F d
            (vJ ⟨1, hsub ▸ Finset.mem_singleton_self 1⟩).coins
            (vJ ⟨1, hsub ▸ Finset.mem_singleton_self 1⟩).received] ++ suf)
          (preAns ++ [ans₁] ++
            sufQs.map fun q => if q.fst then q.snd.snd else q.snd.fst)) := by
  intro sufQs hsub
  dsimp only [roundDistinguisher]
  rw [ProbComp.eval_bind, eval_kernelProg]
  have hmap := eval_kernelRun_seqOTSteps_map F H msgLen n d Sm S₂ hSm hS₂ k
    (fun j s st' => query j.succ s st'.fst)
    (fun s st' ans => output s st'.fst (Fin.cons (st'.snd s rfl) ans))
    (fun i => (st i, Round.deliverOracle (spec := otSpec (List Bool)) (op := ())
      (Function.Embedding.refl (Fin 2)) ansJ i))
  rw [eval_roundDistinguisher_seqOTSteps_split F H n d Sm S₂ k query output st preTs evalOut vJ
    ansJ hsub, hmap, PMF.bind_map, simSeqTransfersWord_map_eq_mapM]
  simp only [sufQs, List.ofFn_eq_map, List.mapM_map, Function.comp_def, ProbComp.eval_bind,
    List.map_map]
  refine congrArg (PMF.bind _) (funext fun suf => ?_)
  let ans₁ : List Bool := ansJ 1
  have harg : (fun i => output i (st i)
        (Fin.cons (Round.deliverOracle (spec := otSpec (List Bool)) (op := ())
          (Function.Embedding.refl (Fin 2)) ansJ i i rfl)
          fun t => Fin.cases (motive := fun i => OTOut (List Bool) i)
            () (fun _ => otQueryChosen fun s => query t.succ s (st s)) i)) =
      fun i => output i (st i) (Fin.cases (motive := fun s => Fin (k + 1) → OTOut (List Bool) s)
        (fun _ => ()) (fun _ => Fin.cons ans₁
          fun t => otQueryChosen fun s => query t.succ s (st s)) i) := by
    funext i
    congr 1
    funext t
    refine Fin.cases ?_ (fun t' => ?_) t <;> fin_cases i <;> rfl
  rw [harg]
  refine Eq.trans (hdone _ (Fin.cons ans₁
      fun t => otQueryChosen fun s => query t.succ s (st s))) ?_
  refine congrArg (fun x => ProbComp.eval (doneCont _ x)) ?_
  simp only [List.ofFn_succ, List.ofFn_eq_map, List.append_assoc, otQueryChosen]
  exact congrArg (preAns ++ ·)
    (congrArg₂ (· :: ·) rfl (List.map_congr_left fun _ _ => rfl))

private theorem eval_roundEnv_seqOTSteps_zero (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (Sm : (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hSm : Sm {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : S₂ {1} = F.ddhOTReceiverSimProb n d)
    (doneCont : List PlainTransferWords → List (List Bool) → ProbComp Bool)
    (chalCont : Bool → List Bool → List Bool → List PlainTransferWords → List (List Bool) →
      List (Bool × List Bool × List Bool) → ProbComp Bool)
    (handler : RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool))) → PMF Bool)
    (k : ℕ) {State Out : Fin 2 → Type}
    (query : Fin (k + 1) → (s : Fin 2) → State s → OTIn (List Bool) s)
    (output : (s : Fin 2) → State s → (Fin (k + 1) → OTOut (List Bool) s) → Out s)
    (st : (i : Fin 2) → State i)
    (preTs : List PlainTransferWords) (preAns : List (List Bool))
    (qPred : ((s : Fin 2) → OTIn (List Bool) s) → Prop)
    (evalOut : List PlainTransferWords → ((i : Fin 2) → Out i) → ProbComp Bool)
    (hdone : ∀ (ts : List PlainTransferWords) (ans : Fin (k + 1) → List Bool),
      ProbComp.eval (evalOut ts fun i =>
        output i (st i) (Fin.cases (motive := fun s => Fin (k + 1) → OTOut (List Bool) s)
          (fun _ => ()) (fun _ => ans) i)) =
        ProbComp.eval (doneCont ts (preAns ++ List.ofFn ans)))
    (hq0 : qPred (fun s => query 0 s (st s)))
    (hhand : ∀ (q₀ : (s : Fin 2) → OTIn (List Bool) s), qPred q₀ →
      ∀ (J : Finset (Fin 2)) (hJ : J = evalCoal) (sufQs : List (Bool × List Bool × List Bool))
      (guess : ((s : J) → PartyView (OTIn (List Bool))
        (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool))) s) ×
        ((s : Fin 2) → OTOut (List Bool) s) → ProbComp Bool),
      (∀ vJ ansJ, ProbComp.eval (guess (vJ, ansJ)) = ProbComp.eval do
        let suf ← simSeqTransfersWord F H n (msgLen n) sufQs.length d
          (sufQs.map Prod.fst) (sufQs.map fun q => if q.fst then q.snd.snd else q.snd.fst)
        let ans₁ : List Bool := ansJ 1
        doneCont
          (preTs ++ [transferWordsOfMaskedDDH F d
            (vJ ⟨1, hJ ▸ Finset.mem_singleton_self 1⟩).coins
            (vJ ⟨1, hJ ▸ Finset.mem_singleton_self 1⟩).received] ++ suf)
          (preAns ++ [ans₁] ++
            sufQs.map fun q => if q.fst then q.snd.snd else q.snd.fst)) →
      handler ⟨(), J, q₀, guess⟩ =
        ProbComp.eval (chalCont (q₀ 1) (q₀ 0).fst (q₀ 0).snd preTs preAns sufQs)) :
    let qs : List (Bool × List Bool × List Bool) := List.ofFn fun t : Fin (k + 1) =>
      ((query t 1 (st 1) : Bool), (query t 0 (st 0)).fst, (query t 0 (st 0)).snd)
    (roundEnv (otWorld (List Bool))
        (fun _ J => composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
          (Sm J) (fun _ => S₂))
        (fun _ J q => (((maskedOT (F.kdfMask H d) (F.kdfMask H d)
          (F.kdfPadsProb n d)).compose fun _ => F.ddhOTProbProtocol n d).realJoint
          noOracleWorld J q))
        evalCoal (seqOTSteps (k + 1) query output) 0 st fun res =>
          evalOut (preTs ++ transferWordsOfSeqOT F d (k + 1)
            (res.fst ⟨1, Finset.mem_singleton_self 1⟩).fst
            (res.fst ⟨1, Finset.mem_singleton_self 1⟩).snd) res.snd).bind
        (Sum.elim PMF.pure handler) =
      ProbComp.eval (seqOTRoundWordRunner F H n d qs 0 preTs preAns doneCont chalCont) := by
  dsimp only [seqOTSteps, roundEnv]
  have hsubJ : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal = evalCoal := by decide
  rw [PMF.pure_bind, Sum.elim_inr]
  let sufQs : List (Bool × List Bool × List Bool) := List.ofFn fun t : Fin k =>
    ((query t.succ 1 (st 1) : Bool), (query t.succ 0 (st 0)).fst, (query t.succ 0 (st 0)).snd)
  have hq0_eq : (fun s => query 0 s (st ((Function.Embedding.refl (Fin 2)) s))) =
      fun s => query 0 s (st s) := rfl
  rw [hq0_eq, List.ofFn_succ, seqOTRoundWordRunner_zero]
  refine hhand (fun s => query 0 s (st s)) hq0
    (subCoalition (Function.Embedding.refl (Fin 2)) evalCoal) hsubJ sufQs _ fun vJ ansJ => ?_
  exact eval_roundDistinguisher_seqOTSteps F H msgLen n d Sm S₂ hSm hS₂ k query
    output st preTs preAns evalOut doneCont hdone vJ ansJ

private theorem eval_roundEnv_seqOTSteps_eq (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (Sm : (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hSm : Sm {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : S₂ {1} = F.ddhOTReceiverSimProb n d)
    (doneCont : List PlainTransferWords → List (List Bool) → ProbComp Bool)
    (chalCont : Bool → List Bool → List Bool → List PlainTransferWords → List (List Bool) →
      List (Bool × List Bool × List Bool) → ProbComp Bool)
    (handler : RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool))) → PMF Bool)
    (qPred : ((s : Fin 2) → OTIn (List Bool) s) → Prop) :
    ∀ (k j : ℕ) {State Out : Fin 2 → Type}
      (query : Fin k → (s : Fin 2) → State s → OTIn (List Bool) s)
      (output : (s : Fin 2) → State s → (Fin k → OTOut (List Bool) s) → Out s)
      (st : (i : Fin 2) → State i)
      (preTs : List PlainTransferWords) (preAns : List (List Bool))
      (evalOut : List PlainTransferWords → ((i : Fin 2) → Out i) → ProbComp Bool),
      (∀ (ts : List PlainTransferWords) (ans : Fin k → List Bool),
        ProbComp.eval (evalOut ts fun i =>
          output i (st i) (Fin.cases (motive := fun s => Fin k → OTOut (List Bool) s)
            (fun _ => ()) (fun _ => ans) i)) =
          ProbComp.eval (doneCont ts (preAns ++ List.ofFn ans))) →
      (∀ t : Fin k, qPred (fun s => query t s (st s))) →
      (∀ (q₀ : (s : Fin 2) → OTIn (List Bool) s), qPred q₀ →
        ∀ (pTs : List PlainTransferWords) (pAns : List (List Bool)) (J : Finset (Fin 2))
        (hJ : J = evalCoal) (sufQs : List (Bool × List Bool × List Bool))
        (guess : ((s : J) → PartyView (OTIn (List Bool))
          (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
            (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
          (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (maskedOTSchedule (F.Carrier d) (List Bool))) s) ×
          ((s : Fin 2) → OTOut (List Bool) s) → ProbComp Bool),
        (∀ vJ ansJ, ProbComp.eval (guess (vJ, ansJ)) = ProbComp.eval do
          let suf ← simSeqTransfersWord F H n (msgLen n) sufQs.length d
            (sufQs.map Prod.fst) (sufQs.map fun q => if q.fst then q.snd.snd else q.snd.fst)
          let ans₁ : List Bool := ansJ 1
          doneCont
            (pTs ++ [transferWordsOfMaskedDDH F d
              (vJ ⟨1, hJ ▸ Finset.mem_singleton_self 1⟩).coins
              (vJ ⟨1, hJ ▸ Finset.mem_singleton_self 1⟩).received] ++ suf)
            (pAns ++ [ans₁] ++
              sufQs.map fun q => if q.fst then q.snd.snd else q.snd.fst)) →
        handler ⟨(), J, q₀, guess⟩ =
          ProbComp.eval (chalCont (q₀ 1) (q₀ 0).fst (q₀ 0).snd pTs pAns sufQs)) →
      (roundEnv (otWorld (List Bool))
          (fun _ J => composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
            (Sm J) (fun _ => S₂))
          (fun _ J q => (((maskedOT (F.kdfMask H d) (F.kdfMask H d)
            (F.kdfPadsProb n d)).compose fun _ => F.ddhOTProbProtocol n d).realJoint
            noOracleWorld J q))
          evalCoal (seqOTSteps k query output) j st fun res =>
            evalOut (preTs ++ transferWordsOfSeqOT F d k
              (res.fst ⟨1, Finset.mem_singleton_self 1⟩).fst
              (res.fst ⟨1, Finset.mem_singleton_self 1⟩).snd) res.snd).bind
          (Sum.elim PMF.pure handler) =
        ProbComp.eval (seqOTRoundWordRunner F H n d
          (List.ofFn fun t : Fin k => (query t 1 (st 1), (query t 0 (st 0)).fst,
            (query t 0 (st 0)).snd))
          j preTs preAns doneCont chalCont)
  | 0, j, _, _, query, output, st, preTs, preAns, evalOut, hdone, _, _ => by
    simp only [seqOTSteps, roundEnv, PMF.bind_map, Function.comp_def, Sum.elim_inl,
      PMF.bind_pure, transferWordsOfSeqOT, List.append_nil, seqOTRoundWordRunner,
      List.ofFn_zero, List.take_nil, realSeqTransfersWord, List.mapM_nil, ProbComp.eval_pure,
      ProbComp.eval_bind, PMF.pure_bind, List.map_nil, List.length_nil, Nat.not_lt_zero,
      ↓reduceDIte]
    have h0 := hdone preTs Fin.elim0
    have hfin : (fun i => output i (st i) Fin.elim0) = fun i => output i (st i)
        (Fin.cases (motive := fun s => Fin 0 → OTOut (List Bool) s) (fun _ => ())
          (fun _ => Fin.elim0) i) := by
      funext i
      congr 1
      funext t
      exact t.elim0
    rw [List.ofFn_zero, List.append_nil] at h0
    rw [hfin]
    exact h0
  | k + 1, 0, _, _, query, output, st, preTs, preAns, evalOut, hdone, hq, hhand =>
    eval_roundEnv_seqOTSteps_zero F H msgLen n d Sm S₂ hSm hS₂ doneCont chalCont handler k
      query output st preTs preAns qPred evalOut hdone (hq 0)
      (fun q₀ hq₀ J hJ sufQs guess hg => hhand q₀ hq₀ preTs preAns J hJ sufQs guess hg)
  | k + 1, j + 1, _, _, query, output, st, preTs, preAns, evalOut, hdone, hq, hhand => by
    dsimp only [seqOTSteps, roundEnv]
    have hq0 : (fun s => query 0 s (st ((Function.Embedding.refl (Fin 2)) s))) =
        fun s => query 0 s (st s) := rfl
    have hsubJ : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal = evalCoal := by decide
    have hreal := map_realJoint_maskedOT_ddhOTProb F H n d (fun s => query 0 s (st s))
    rw [hq0, List.ofFn_succ, seqOTRoundWordRunner_succ, ProbComp.eval_bind, ← hreal,
      maskedOT_ddhOTProb_realJoint_evalCoal F H n d _ hsubJ]
    simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    let ans₁ : List Bool := r.snd 1
    let ansOfBit : (List Bool) → (s : Fin 2) → OTOut (List Bool) s := fun b =>
      Fin.cases (motive := fun s => OTOut (List Bool) s) () (fun _ => b)
    have hr2 : r.snd = ansOfBit ans₁ := by
      funext i
      fin_cases i <;> rfl
    conv_lhs => rw [hr2]
    have hih := eval_roundEnv_seqOTSteps_eq F H msgLen n d Sm S₂ hSm hS₂ doneCont chalCont
      handler qPred k j (fun j' s st' => query j'.succ s st'.fst)
      (fun s st' ans => output s st'.fst (Fin.cons (st'.snd s rfl) ans))
      (fun i => (st i, Round.deliverOracle (spec := otSpec (List Bool)) (op := ())
        (Function.Embedding.refl (Fin 2)) (ansOfBit ans₁) i))
      (preTs ++ [transferWordsOfMaskedDDH F d (r.fst ⟨1, Finset.mem_singleton_self 1⟩).coins
        (r.fst ⟨1, Finset.mem_singleton_self 1⟩).received])
      (preAns ++ [ans₁]) evalOut
      (fun ts ans => by
        refine (Eq.trans ?_ (hdone ts (Fin.cons (ansOfBit ans₁ 1 : List Bool) ans))).trans ?_
        · refine congrArg (fun f => ProbComp.eval (evalOut ts f)) (funext fun i =>
            congrArg (output i (st i)) (funext fun t => ?_))
          refine Fin.cases ?_ (fun t' => ?_) t <;> fin_cases i <;> rfl
        · simp only [List.ofFn_succ, List.append_assoc]
          rfl)
      (fun t => hq t.succ) hhand
    convert hih using 3
    ext res
    congr 1
    rw [List.append_assoc, List.singleton_append]
    congr 1

/-! ### Stage B2 equivalences: connecting `DrawnTransfer` to word reductions -/

private noncomputable def doneYaoWord {Fn : Type} (Gs : Scheme Fn) (F : PrimeOrderGroupFamily)
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool)
    (n : ℕ) (d : F.Desc) (gMsg : Message) (envState x₁Words : List Bool)
    (ts : List PlainTransferWords) (ans : List (List Bool)) : ProbComp Bool :=
  W (n, d, envState,
    encPi encBits fun (_ : evalCoal) => encPlainViewWords
      (evalViewWordsFromTransfers x₁Words gMsg ts),
    encPi encBits fun (_ : Fin 2) =>
      (Gs.decode gMsg.decInfo (Gs.evalGarbled gMsg.fn (gMsg.labels ++ ans).flatten)).getD [])

private theorem finishTransferWord_of_done {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) (td : DrawnTransferData)
    (hsuf : td.suffixQueries = []) (tsPre : List PlainTransferWords)
    (ansPre : List (List Bool)) :
    ProbComp.eval (finishTransferWord Gs F H W msgLen n d td tsPre ansPre) =
      ProbComp.eval (doneYaoWord Gs F W n d td.gMsg td.envState td.evalInput tsPre ansPre) := by
  simp only [finishTransferWord, hsuf, List.map_nil, List.length_nil, simSeqTransfersWord,
    List.range_zero, List.mapM_nil, List.append_nil, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind, doneYaoWord]

private theorem realGarblerMsgWords_eq_garblerMessage {Fn : Type} {Gs : Scheme Fn}
    (n : ℕ) (c₀ : Params Gs) (x₀ : BitString c₀.garblerLen) (coins : List Bool) :
    realGarblerMsgWords (Gs.gb n c₀.fn coins) (Gs.inLen c₀.fn) c₀.garblerLen (List.ofFn x₀) =
      garblerMessage Gs n c₀ x₀ coins := by
  simp only [realGarblerMsgWords, garblerMessage]
  congr 1
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs
  rfl

private theorem realEvaluatorQueries_eq_ofFn {Fn : Type} {Gs : Scheme Fn}
    (n : ℕ) (c₀ : Params Gs) (x₁ : BitString c₀.evaluatorLen) (coins : List Bool) :
    realEvaluatorQueries (Gs.gb n c₀.fn coins).encInfo (Gs.inLen c₀.fn) c₀.garblerLen
        c₀.evaluatorLen (List.ofFn x₁) =
      List.ofFn fun t : Fin c₀.evaluatorLen =>
        (x₁ t, garblerOffer Gs n c₀ coins t false, garblerOffer Gs n c₀ coins t true) := by
  refine List.ext_getElem (by simp [realEvaluatorQueries]) fun i hi _ => ?_
  rw [realEvaluatorQueries, List.length_map, List.length_range] at hi
  simp only [realEvaluatorQueries, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, garblerOffer]
  split_ifs
  rfl

private theorem eval_yaoOuter_roundDistinguisher {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
    (c : ℕ → Params Gs) (n : ℕ) (d : F.Desc)
    (Sm : (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (OTOut (F.Carrier d)) J)
    {Z : Environment (kdfDDHProbFamily Gs F H c) {1}}
    {W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool}
    (hWeq : ∀ g : GuessInput (kdfDDHProbFamily Gs F H c) {1},
      Z.guess g.secParam g.desc g.state (g.views, g.outputs) =
        W (g.secParam, g.desc, g.state,
          (kdfDDHProbEncoding Gs F H c).view.encCoalition g.secParam g.desc {1} g.views,
          (kdfDDHProbEncoding Gs F H c).output.encAll g.secParam g.desc g.outputs))
    (ch : InputChoice (kdfDDHProbFamily Gs F H c) n d) (c₀ : List Bool)
    (vOT : (s : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal) →
      PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
        (Schedule.ComposedCoins (fun _ => Schedule.ComposedCoins
          (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
          (fun _ => Unit) (seqBatchOTSchedule (c n).evaluatorLen (List Bool)))
        (Schedule.compose (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool)))
          (seqBatchOTSchedule (c n).evaluatorLen (List Bool))) s)
    (ansOT : (s : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Answer () s) :
    let x₀ : BitString (c n).garblerLen := ch.inputs 0
    let x₁ : BitString (c n).evaluatorLen := ch.inputs 1
    let c₁ : (i : Fin 2) → Coins i := Fin.cases (motive := Coins) c₀ fun _ => ()
    let gMsg := garblerMessage Gs n (c n) x₀ c₀
    let hsub : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal = evalCoal := by decide
    ProbComp.eval (roundDistinguisher (batchOTWorld (c n).evaluatorLen (List Bool))
        (fun _ J => composeSim (seqBatchOT (c n).evaluatorLen (List Bool))
          (seqBatchOTSim (c n).evaluatorLen (List Bool) J)
          (fun _ J => composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
            (Sm J) (fun _ => S₂)))
        evalCoal
        (.message (fun (((_, msg), ot) : AfterTransfer (c n) 1) =>
          evaluatorOutput Gs (msg rfl) (ot 1 rfl)) (.done (finalOutput Gs (c n))))
        (fun i => ((ch.inputs i, c₁ i),
          Round.deliverMessage (spec := batchOTSpec (c n).evaluatorLen (List Bool)) gMsg i))
        (fun res => Z.guess n d ch.state
          (fun i => ⟨ch.inputs i.val, (c₁ i.val, (res.fst i).fst),
            (Round.deliverMessage (spec := noOracleSpec) gMsg i.val,
              (res.fst i).snd)⟩, res.snd))
        (vOT, ansOT)) =
      ProbComp.eval (doneYaoWord Gs F W n d gMsg ch.state (List.ofFn x₁)
        (transferWordsOfSeqOT F d (c n).evaluatorLen
          (vOT ⟨1, hsub ▸ Finset.mem_singleton_self 1⟩).coins.snd
          (vOT ⟨1, hsub ▸ Finset.mem_singleton_self 1⟩).received)
        (List.ofFn (ansOT 1))) := by
  intro x₀ x₁ c₁ gMsg hsub
  dsimp only [roundDistinguisher]
  rw [ProbComp.eval_bind, eval_kernelProg]
  have h1 : (1 : Fin 2) ∈ subCoalition (Function.Embedding.refl (Fin 2)) evalCoal :=
    hsub ▸ Finset.mem_singleton_self 1
  simp only [kernelRun, pmf_norm]
  rw [hWeq ⟨n, d, ch.state, _, _⟩]
  rw [(kdfDDHProbEncoding Gs F H c).view.encCoalition_singleton n d 1]
  refine congrArg (fun p => ProbComp.eval (W p)) ?_
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))
  · refine congrArg (encPi encBits) (funext fun _ => congrArg encPlainViewWords ?_)
    exact kdfDDHProbViewWords_push_one_eq F H c n d x₁ gMsg hsub h1
      (fun s => ((vOT s).coins.snd, (vOT s).received)) _
  · refine congrArg (encPi encBits) (funext fun i => ?_)
    fin_cases i <;> rfl

private theorem roundDistinguisher_eval_congr {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (W₁ : MultiOracleWorld spec₁)
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    (I : Finset (Fin m)) {State Out : Fin m → Type} {op : spec₁.Op}
    {parties : Fin (spec₁.arity op) ↪ Fin m} {sc₁ : Schedule m spec₁}
    (next : Steps (fun i => State i × (Round.oracle op parties).Received i) Out sc₁)
    (st : (i : Fin m) → State i)
    (D₁ D₂ : ((i : I) → Schedule.SubCoins Coins₂ (.oracle op parties :: sc₁) i.val ×
      Schedule.Received (Schedule.compose sc₂ (.oracle op parties :: sc₁)) i.val) ×
        ((i : Fin m) → Out i) → ProbComp Bool)
    (hD : ∀ r, ProbComp.eval (D₁ r) = ProbComp.eval (D₂ r))
    (r : ((s : subCoalition parties I) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s) ×
      ((s : Fin (spec₁.arity op)) → spec₁.Answer op s)) :
    ProbComp.eval (roundDistinguisher W₁ S₂ I next st D₁ r) =
      ProbComp.eval (roundDistinguisher W₁ S₂ I next st D₂ r) := by
  simp only [roundDistinguisher, ProbComp.eval_bind]
  exact congrArg (PMF.bind _) (funext fun _ => hD _)

private theorem roundEnv_bind_elim_congr {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (W₁ : MultiOracleWorld spec₁)
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    (ν : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      ((s : Fin (spec₁.arity op)) → spec₁.Query op s) →
      PMF (((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s)))
    {I₁ I₂ : Finset (Fin m)} (hI : I₁ = I₂)
    {State Out : Fin m → Type} {sc₁ : Schedule m spec₁} (steps : Steps State Out sc₁)
    (j : ℕ) (st : (i : Fin m) → State i)
    (D₁ : ((i : I₁) → Schedule.SubCoins Coins₂ sc₁ i.val ×
      Schedule.Received (Schedule.compose sc₂ sc₁) i.val) × ((i : Fin m) → Out i) →
        ProbComp Bool)
    (D₂ : ((i : I₂) → Schedule.SubCoins Coins₂ sc₁ i.val ×
      Schedule.Received (Schedule.compose sc₂ sc₁) i.val) × ((i : Fin m) → Out i) →
        ProbComp Bool)
    (handler : RoundChallenge sc₂ Coins₂ → PMF Bool)
    (hD : ∀ (h : I₁ = I₂) r,
      ProbComp.eval (D₁ (fun i => r.fst ⟨i.val, h ▸ i.property⟩, r.snd)) =
        ProbComp.eval (D₂ r))
    (hH : ∀ {op J q g₁ g₂}, (∀ r, ProbComp.eval (g₁ r) = ProbComp.eval (g₂ r)) →
      handler ⟨op, J, q, g₁⟩ = handler ⟨op, J, q, g₂⟩) :
    (roundEnv W₁ S₂ ν I₁ steps j st D₁).bind (Sum.elim PMF.pure handler) =
      (roundEnv W₁ S₂ ν I₂ steps j st D₂).bind (Sum.elim PMF.pure handler) := by
  subst hI
  have hD' : ∀ r, ProbComp.eval (D₁ r) = ProbComp.eval (D₂ r) := fun r => hD rfl r
  clear hD
  induction steps generalizing j with
  | done output =>
    simp only [roundEnv, PMF.bind_map, Function.comp_def, Sum.elim_inl, PMF.bind_pure]
    exact hD' _
  | message send next ih =>
    exact ih j _ _ _ fun r => hD' _
  | oracle query next ih =>
    cases j with
    | zero =>
      simp only [roundEnv, PMF.pure_bind, Sum.elim_inr]
      exact hH fun r => roundDistinguisher_eval_congr W₁ S₂ _ next st D₁ D₂ hD' r
    | succ j =>
      simp only [roundEnv, PMF.bind_bind]
      exact congrArg (PMF.bind _) (funext fun _ => ih j _ _ _ fun r => hD' _)

private theorem eval_composeRoundEnv_yaoOuter {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
    (c : ℕ → Params Gs) (n : ℕ) (d : F.Desc) (Sm : (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (OTOut (F.Carrier d)) J)
    {Z : Environment (kdfDDHProbFamily Gs F H c) {1}}
    (ch : InputChoice (kdfDDHProbFamily Gs F H c) n d) (j : ℕ) :
    (composeRoundEnv (protocol Gs n (c n)) (batchOTWorld (c n).evaluatorLen (List Bool))
        noOracleWorld
        (fun _ => (seqBatchOT (c n).evaluatorLen (List Bool)).compose fun _ =>
          (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)).compose fun _ =>
            F.ddhOTProbProtocol n d)
        (fun _ J => composeSim (seqBatchOT (c n).evaluatorLen (List Bool))
          (seqBatchOTSim (c n).evaluatorLen (List Bool) J)
          (fun _ J => composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
            (Sm J) (fun _ => S₂)))
        evalCoal ch.inputs (Z.guess n d ch.state) 0).bind
      (Sum.elim (fun b => PMF.pure (Sum.inl b)) fun c' =>
        composeRoundEnv (seqBatchOT (c n).evaluatorLen (List Bool)) (otWorld (List Bool))
          noOracleWorld
          (fun _ => (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)).compose
            fun _ => F.ddhOTProbProtocol n d)
          (fun _ => fun J => composeSim
            (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)) (Sm J) (fun _ => S₂))
          c'.coalition c'.query c'.guess j) =
      (ProbComp.eval (BitString.sampleList (Gs.coins n (c n).fn))).bind fun c₀ =>
        let x₀ : BitString (c n).garblerLen := ch.inputs 0
        let c₁ : (i : Fin 2) → Coins i := Fin.cases (motive := Coins) c₀ fun _ => ()
        let gMsg := garblerMessage Gs n (c n) x₀ c₀
        roundEnv (otWorld (List Bool))
          (fun _ J => composeSim
            (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)) (Sm J) (fun _ => S₂))
          (fun _ J q => (((maskedOT (F.kdfMask H d) (F.kdfMask H d)
            (F.kdfPadsProb n d)).compose fun _ => F.ddhOTProbProtocol n d).realJoint
            noOracleWorld J q))
          (subCoalition (Function.Embedding.refl (Fin 2)) evalCoal)
          (seqBatchOT (c n).evaluatorLen (List Bool)).steps j
          (fun i => (transferQuery Gs n (c n) i ((ch.inputs i, c₁ i),
            Round.deliverMessage gMsg i), ()))
          (fun res => roundDistinguisher (batchOTWorld (c n).evaluatorLen (List Bool))
            (fun _ J => composeSim (seqBatchOT (c n).evaluatorLen (List Bool))
              (seqBatchOTSim (c n).evaluatorLen (List Bool) J)
              (fun _ J => composeSim
                (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
                (Sm J) (fun _ => S₂)))
            evalCoal
            (.message (fun (((_, msg), ot) : AfterTransfer (c n) 1) =>
              evaluatorOutput Gs (msg rfl) (ot 1 rfl)) (.done (finalOutput Gs (c n))))
            (fun i => ((ch.inputs i, c₁ i), Round.deliverMessage
              (spec := batchOTSpec (c n).evaluatorLen (List Bool)) gMsg i))
            (fun r => Z.guess n d ch.state
              (fun i => ⟨ch.inputs i.val, (c₁ i.val, (r.fst i).fst),
                (Round.deliverMessage (spec := noOracleSpec) gMsg i.val,
                  (r.fst i).snd)⟩, r.snd))
            (fun s => ⟨transferQuery Gs n (c n) s.val
              ((ch.inputs s.val, c₁ s.val), Round.deliverMessage gMsg s.val),
              ((), (res.fst s).fst), (res.fst s).snd⟩, res.snd)) := by
  have hpi : ProbComp.eval (OracleComp.pi (protocol Gs n (c n)).sampleCoins) =
      (ProbComp.eval (BitString.sampleList (Gs.coins n (c n).fn))).bind fun c₀ =>
        PMF.pure (Fin.cases (motive := Coins) c₀ fun _ => ()) := by
    simp only [protocol, oneSidedProtocol, OracleComp.pi_succ, ProbComp.eval_bind,
      Fin.cases_succ, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun c₀ => congrArg PMF.pure (funext fun i => ?_))
    fin_cases i <;> rfl
  dsimp only [composeRoundEnv]
  rw [hpi, PMF.bind_bind, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun c₀ => ?_)
  dsimp only [protocol]
  simp only [PMF.pure_bind, roundEnv, Sum.elim_inr]
  have hpiSeq :
      ProbComp.eval (OracleComp.pi (seqBatchOT (c n).evaluatorLen (List Bool)).sampleCoins) =
        PMF.pure (fun _ : Fin 2 => ()) := by
    simp only [seqBatchOT, OracleComp.pi_succ, OracleComp.pi_zero, pmf_norm]
  rw [hpiSeq, PMF.pure_bind]
  rfl

private theorem seqOTRoundWordRunner_eq_buildDrawn {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) (j k : ℕ)
    (gMsg : Message) (envState x₁ : List Bool)
    (qs : List (Bool × List Bool × List Bool)) (hqlen : qs.length = k)
    (chalCont : Message → List Bool → List Bool → Bool → List Bool → List Bool →
      List PlainTransferWords → List (List Bool) → List (Bool × List Bool × List Bool) →
      ProbComp Bool) :
    ProbComp.eval (seqOTRoundWordRunner F H n d qs j [] []
        (doneYaoWord Gs F W n d gMsg envState x₁) (chalCont gMsg envState x₁)) =
      (ProbComp.eval (realSeqTransfersWord F H n d (qs.take (min k j)))).bind fun pre =>
        let td := buildDrawnTransferData (min k j) envState x₁ gMsg qs pre
        ProbComp.eval (if td.done then
          finishTransferWord Gs F H W msgLen n d td td.prefixTransfers td.prefixAnswers
        else
          chalCont td.gMsg td.envState td.evalInput td.choiceBit td.offer0 td.offer1
            td.prefixTransfers td.prefixAnswers td.suffixQueries) := by
  have htake : qs.take (min k j) = qs.take j := by
    by_cases hj : j ≤ qs.length
    · rw [hqlen] at hj
      rw [min_eq_right hj]
    · have hj' : k ≤ j := by
        rw [hqlen] at hj
        omega
      rw [min_eq_left hj', List.take_of_length_le hqlen.le, List.take_of_length_le (by omega)]
  have hlt : min k j < qs.length ↔ j < qs.length := by
    rw [hqlen]
    omega
  have hmin : j < qs.length → min k j = j := fun hj =>
    min_eq_right (Nat.le_of_lt (hqlen ▸ hj))
  dsimp only [seqOTRoundWordRunner, buildDrawnTransferData]
  rw [htake, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun pre => ?_)
  by_cases hj : j < qs.length
  · simp only [hj, ↓reduceDIte, List.nil_append, hmin hj, ↓reduceIte, Bool.false_eq_true,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  · have hlt' : ¬ min k j < qs.length := mt hlt.mp hj
    simp only [hj, ↓reduceDIte, List.nil_append, hlt', ↓reduceIte]
    exact (finishTransferWord_of_done F H W msgLen n d
      { done := true, envState := envState, evalInput := x₁, gMsg := gMsg,
        choiceBit := false, offer0 := [], offer1 := [],
        prefixTransfers := List.map Prod.fst pre, prefixAnswers := List.map Prod.snd pre,
        suffixQueries := [] } rfl _ _).symm

private theorem pmf_bind_eq_of_support {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext y
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ha]

private theorem drawnTransferData_eta_false {td : DrawnTransferData} (h : td.done = false) :
    DrawnTransferData.mk false td.envState td.evalInput td.gMsg td.choiceBit td.offer0 td.offer1
      td.prefixTransfers td.prefixAnswers td.suffixQueries = td := by
  cases td
  simp_all

private theorem realEvaluatorQueries_eq_batchOTQueryAt {Fn : Type} {Gs : Scheme Fn}
    (n : ℕ) (P : Params Gs) (x₀ : BitString P.garblerLen) (x₁ : BitString P.evaluatorLen)
    (c₀ : List Bool) (gMsg : Message) :
    realEvaluatorQueries (Gs.gb n P.fn c₀).encInfo (Gs.inLen P.fn) P.garblerLen P.evaluatorLen
        (List.ofFn x₁) =
      List.ofFn fun t : Fin P.evaluatorLen =>
        ((batchOTQueryAt t 1 (transferQuery Gs n P 1 ((x₁, ()), Round.deliverMessage gMsg 1)) :
            Bool),
          (batchOTQueryAt t 0 (transferQuery Gs n P 0 ((x₀, c₀), Round.deliverMessage gMsg 0))).fst,
          (batchOTQueryAt t 0
            (transferQuery Gs n P 0 ((x₀, c₀), Round.deliverMessage gMsg 0))).snd) := by
  rw [realEvaluatorQueries_eq_ofFn n P x₁ c₀]
  rfl

private theorem eval_kdfDDHTransferEnv_bind_elim {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params Gs) (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1})
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool)
    (hWeq : ∀ g : GuessInput (kdfDDHProbFamily Gs F H c) {1},
      Z.guess g.secParam g.desc g.state (g.views, g.outputs) =
        W (g.secParam, g.desc, g.state,
          (kdfDDHProbEncoding Gs F H c).view.encCoalition g.secParam g.desc {1} g.views,
          (kdfDDHProbEncoding Gs F H c).output.encAll g.secParam g.desc g.outputs))
    (n : ℕ) (d : F.Desc) (j : ℕ)
    (hSm : Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (handler : RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool))) → PMF Bool)
    (hhandler : ∀ {op J q g₁ g₂}, (∀ r, ProbComp.eval (g₁ r) = ProbComp.eval (g₂ r)) →
      handler ⟨op, J, q, g₁⟩ = handler ⟨op, J, q, g₂⟩)
    (chalCont : Message → List Bool → List Bool →
      Bool → List Bool → List Bool → List PlainTransferWords → List (List Bool) →
      List (Bool × List Bool × List Bool) → ProbComp Bool)
    (qPred : ((s : Fin 2) → OTIn (List Bool) s) → Prop)
    (hq : ∀ (_x₀ : BitString (c n).garblerLen) (x₁ : BitString (c n).evaluatorLen)
        (c₀ : List Bool),
      c₀ ∈ (ProbComp.eval (BitString.sampleList (Gs.coins n (c n).fn))).support →
      ∀ t : Fin (c n).evaluatorLen,
        qPred (Fin.cases (motive := OTIn (List Bool))
          (garblerOffer Gs n (c n) c₀ t false, garblerOffer Gs n (c n) c₀ t true)
          fun _ => x₁ t))
    (hchal : ∀ (gMsg : Message) (envState x₁Words : List Bool)
        (q₀ : (s : Fin 2) → OTIn (List Bool) s), qPred q₀ →
        ∀ (pTs : List PlainTransferWords) (pAns : List (List Bool)) (J : Finset (Fin 2))
        (hJ : J = evalCoal) (sufQs : List (Bool × List Bool × List Bool))
        (guess : ((s : J) → PartyView (OTIn (List Bool))
          (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
            (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
          (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (maskedOTSchedule (F.Carrier d) (List Bool))) s) ×
          ((s : Fin 2) → OTOut (List Bool) s) → ProbComp Bool),
      (∀ vJ ansJ, ProbComp.eval (guess (vJ, ansJ)) = ProbComp.eval do
        let suf ← simSeqTransfersWord F H n (msgLen n) sufQs.length d
          (sufQs.map Prod.fst) (sufQs.map fun q => if q.fst then q.snd.snd else q.snd.fst)
        let ans₁ : List Bool := ansJ 1
        doneYaoWord Gs F W n d gMsg envState x₁Words
          (pTs ++ [transferWordsOfMaskedDDH F d
            (vJ ⟨1, hJ ▸ Finset.mem_singleton_self 1⟩).coins
            (vJ ⟨1, hJ ▸ Finset.mem_singleton_self 1⟩).received] ++ suf)
          (pAns ++ [ans₁] ++
            sufQs.map fun q => if q.fst then q.snd.snd else q.snd.fst)) →
      handler ⟨(), J, q₀, guess⟩ =
        ProbComp.eval (chalCont gMsg envState x₁Words (q₀ 1) (q₀ 0).fst (q₀ 0).snd
          pTs pAns sufQs)) :
    (ProbComp.eval (kdfDDHTransferEnv F H c Sm S₂ Z j n d)).bind (Sum.elim PMF.pure handler) =
      ProbComp.eval (do
        let ch ← Z.choose n d
        let c₀ ← BitString.sampleList (Gs.coins n (c n).fn)
        let gb := Gs.gb n (c n).fn c₀
        let x₀ := List.ofFn (ch.inputs 0 : BitString (c n).garblerLen)
        let x₁ := List.ofFn (ch.inputs 1 : BitString (c n).evaluatorLen)
        let gMsg := realGarblerMsgWords gb (Gs.inLen (c n).fn) (c n).garblerLen x₀
        let queries := realEvaluatorQueries gb.encInfo (Gs.inLen (c n).fn) (c n).garblerLen
          (c n).evaluatorLen x₁
        let jCap := min (c n).evaluatorLen j
        let pre ← realSeqTransfersWord F H n d (queries.take jCap)
        let td := buildDrawnTransferData jCap ch.state x₁ gMsg queries pre
        if td.done then
          finishTransferWord Gs F H W msgLen n d td td.prefixTransfers td.prefixAnswers
        else
          chalCont td.gMsg td.envState td.evalInput td.choiceBit td.offer0 td.offer1
            td.prefixTransfers td.prefixAnswers td.suffixQueries) := by
  simp only [kdfDDHTransferEnv, ProbComp.eval_bind, PMF.bind_bind,
    eval_composeSeqBatchOTRoundEnvProg, composeSeqBatchOTRoundEnv,
    eval_composeRoundEnv_yaoOuter F H c n d (Sm n d) (S₂ n d) _ j]
  refine congrArg (PMF.bind (ProbComp.eval (Z.choose n d))) (funext fun ch => ?_)
  refine pmf_bind_eq_of_support (ProbComp.eval (BitString.sampleList (Gs.coins n (c n).fn)))
    fun c₀ hc₀ => ?_
  let x₀ : BitString (c n).garblerLen := ch.inputs 0
  let x₁ : BitString (c n).evaluatorLen := ch.inputs 1
  set gMsg := garblerMessage Gs n (c n) x₀ c₀
  let c₁ : (i : Fin 2) → Coins i := Fin.cases (motive := Coins) c₀ fun _ => ()
  let st₀ := fun i : Fin 2 =>
    (transferQuery Gs n (c n) i ((ch.inputs i, c₁ i), Round.deliverMessage gMsg i), ())
  have hsub : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal = evalCoal := by decide
  rw [roundEnv_bind_elim_congr (otWorld (List Bool)) _ _ hsub _ j st₀ _
    (fun res => doneYaoWord Gs F W n d gMsg ch.state (List.ofFn x₁)
      (transferWordsOfSeqOT F d (c n).evaluatorLen
        (res.fst ⟨1, Finset.mem_singleton_self 1⟩).fst
        (res.fst ⟨1, Finset.mem_singleton_self 1⟩).snd)
      (List.ofFn (res.snd 1)))
    handler
    (fun h res => eval_yaoOuter_roundDistinguisher F H c n d (Sm n d) (S₂ n d) hWeq ch c₀
      (fun s => ⟨transferQuery Gs n (c n) s.val ((ch.inputs s.val, c₁ s.val),
          Round.deliverMessage gMsg s.val),
        ((), (res.fst ⟨s.val, (Finset.ext_iff.mp h s.val).mp s.property⟩).fst),
        (res.fst ⟨s.val, (Finset.ext_iff.mp h s.val).mp s.property⟩).snd⟩) res.snd)
    hhandler]
  have hq' : ∀ t : Fin (c n).evaluatorLen, qPred (fun s => batchOTQueryAt t s (st₀ s).fst) := by
    intro t
    have heq : (fun s => batchOTQueryAt t s (st₀ s).fst) =
        Fin.cases (motive := OTIn (List Bool))
          (garblerOffer Gs n (c n) c₀ t false, garblerOffer Gs n (c n) c₀ t true)
          fun _ => x₁ t := by
      funext s
      fin_cases s <;> rfl
    exact heq ▸ hq x₀ x₁ c₀ hc₀ t
  have hrun := eval_roundEnv_seqOTSteps_eq F H msgLen n d (Sm n d) (S₂ n d) hSm hS₂
    (doneYaoWord Gs F W n d gMsg ch.state (List.ofFn x₁))
    (chalCont gMsg ch.state (List.ofFn x₁)) handler qPred (c n).evaluatorLen j
    (fun t s (st : _ × Unit) => batchOTQueryAt t s st.fst)
    (fun s _ ans => batchOTAnswerOfRounds s ans) st₀ [] []
    (fun ts res => doneYaoWord Gs F W n d gMsg ch.state (List.ofFn x₁) ts (List.ofFn (res 1)))
    (fun _ _ => by rw [List.nil_append]; rfl) hq'
    (fun q₀ hq₀ pTs pAns J hJ sufQs guess hg =>
      hchal gMsg ch.state (List.ofFn x₁) q₀ hq₀ pTs pAns J hJ sufQs guess hg)
  refine hrun.trans ?_
  rw [realGarblerMsgWords_eq_garblerMessage n (c n) x₀ c₀,
    realEvaluatorQueries_eq_batchOTQueryAt n (c n) x₀ x₁ c₀ gMsg]
  exact seqOTRoundWordRunner_eq_buildDrawn (Gs := Gs) F H W msgLen n d j (c n).evaluatorLen
    gMsg ch.state (List.ofFn x₁)
    (List.ofFn fun t : Fin (c n).evaluatorLen =>
      ((batchOTQueryAt t 1 (st₀ 1).fst : Bool), (batchOTQueryAt t 0 (st₀ 0).fst).fst,
        (batchOTQueryAt t 0 (st₀ 0).fst).snd))
    List.length_ofFn chalCont

private theorem eval_kdfPadTest_challenge {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool)
    (n : ℕ) (d : F.Desc) (u v : F.Carrier d) (key : List Bool)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hS₂ : S₂ {1} = F.ddhOTReceiverSimProb n d)
    (gMsg : Message) (envState x₁Words : List Bool)
    (q₀ : (s : Fin 2) → OTIn (List Bool) s) (pTs : List PlainTransferWords)
    (pAns : List (List Bool)) (J : Finset (Fin 2)) (hJ : J = evalCoal)
    (sufQs : List (Bool × List Bool × List Bool))
    (guess : ((s : J) → PartyView (OTIn (List Bool))
      (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
      (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool))) s) ×
      ((s : Fin 2) → OTOut (List Bool) s) → ProbComp Bool)
    (hguess : ∀ vJ ansJ, ProbComp.eval (guess (vJ, ansJ)) = ProbComp.eval do
      let suf ← simSeqTransfersWord F H n (msgLen n) sufQs.length d
        (sufQs.map Prod.fst) (sufQs.map fun q => if q.fst then q.snd.snd else q.snd.fst)
      let ans₁ : List Bool := ansJ 1
      doneYaoWord Gs F W n d gMsg envState x₁Words
        (pTs ++ [transferWordsOfMaskedDDH F d
          (vJ ⟨1, hJ ▸ Finset.mem_singleton_self 1⟩).coins
          (vJ ⟨1, hJ ▸ Finset.mem_singleton_self 1⟩).received] ++ suf)
        (pAns ++ [ans₁] ++
          sufQs.map fun q => if q.fst then q.snd.snd else q.snd.fst)) :
    (if h : J = evalCoal then
      let σ : Bool := q₀ 1
      ProbComp.eval (maskedOTPadTest (F.kdfMask H d) q₀
        (fun r => (composeDistinguisher (maskedOT (F.kdfMask H d) (F.kdfMask H d)
          (F.kdfPadsProb n d)) (fun _ => S₂) J q₀ guess)
          (fun s => r.fst ⟨s.val, h ▸ s.property⟩, r.snd))
        u (BitString.listXor key.length [key, if σ then (q₀ 0).fst else (q₀ 0).snd]))
    else PMF.pure false) =
      ProbComp.eval (do
        let aBits ← F.sampleExpBits n d
        let bBits ← F.sampleExpBits n d
        let r'Bits ← F.sampleExpBits n d
        let s'Bits ← F.sampleExpBits n d
        let kBits ← F.sampleExpBits n d
        let cBits ← F.sampleExpBits n d
        kdfTransferTail Gs F H W msgLen
          (⟨⟨n, d, u, v⟩, key⟩,
            { done := false, envState := envState, evalInput := x₁Words, gMsg := gMsg,
              choiceBit := q₀ 1, offer0 := (q₀ 0).fst, offer1 := (q₀ 0).snd,
              prefixTransfers := pTs, prefixAnswers := pAns, suffixQueries := sufQs })
          aBits bBits r'Bits s'Bits kBits cBits) := by
  subst hJ
  have hsubJ : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal = evalCoal := by decide
  simp only [↓reduceDIte, maskedOTPadTest, composeDistinguisher, maskedOT,
    expandSimSteps, ProbComp.eval_bind, eval_coalSim_congr S₂ hsubJ, hS₂,
    PrimeOrderGroupFamily.ddhOTReceiverSimProb, pure_bind, bind_assoc, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind (ProbComp.eval (F.sampleExpBits n d))) (funext fun aBits => ?_)
  refine congrArg (PMF.bind (ProbComp.eval (F.sampleExpBits n d))) (funext fun bBits => ?_)
  refine congrArg (PMF.bind (ProbComp.eval (F.sampleExpBits n d))) (funext fun r'Bits => ?_)
  refine congrArg (PMF.bind (ProbComp.eval (F.sampleExpBits n d))) (funext fun s'Bits => ?_)
  refine congrArg (PMF.bind (ProbComp.eval (F.sampleExpBits n d))) (funext fun kBits => ?_)
  refine congrArg (PMF.bind (ProbComp.eval (F.sampleExpBits n d))) (funext fun cBits => ?_)
  rw [hguess]
  simp only [kdfTransferTail, finishTransferWord, simSeqTransfersWord, ProbComp.eval_bind]
  let bq : Bool := q₀ 1
  have hq : q₀ = Fin.cases (motive := OTIn (List Bool)) (q₀ 0) (fun _ => bq) := by
    funext s
    fin_cases s <;> rfl
  rw [hq]
  refine congrArg (PMF.bind _) (funext fun suf => congrArg ProbComp.eval
    (congrArg₂ (doneYaoWord Gs F W n d gMsg envState x₁Words)
      (congrArg (fun t => pTs ++ [t] ++ suf) ?_)
      (congrArg (fun a => pAns ++ [a] ++
        sufQs.map fun q => if q.fst then q.snd.snd else q.snd.fst) ?_)))
  · dsimp only [transferWordsOfMaskedDDH]
    rw [Schedule.Received.split_append, ddhOTPairWords_eq_raw]
    cases bq <;> rfl
  · cases bq <;> rfl

private noncomputable def kdfTransferHandler (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc) (u : F.Carrier d) (key : List Bool)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (OTOut (F.Carrier d)) J) :
    RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool))) → PMF Bool :=
  fun c' =>
    if h : c'.coalition = ({1} : Finset (Fin 2)) then
      let σ : Bool := c'.query 1
      ProbComp.eval (maskedOTPadTest (F.kdfMask H d) c'.query
        (fun r => (composeDistinguisher (maskedOT (F.kdfMask H d) (F.kdfMask H d)
          (F.kdfPadsProb n d)) (fun _ => S₂) c'.coalition c'.query c'.guess)
          (fun s => r.fst ⟨s.val, h ▸ s.property⟩, r.snd))
        u (BitString.listXor key.length [key, if σ then (c'.query 0).fst else (c'.query 0).snd]))
    else PMF.pure false

private theorem kdfTransferHandler_congr (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc) (u : F.Carrier d) (key : List Bool)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (OTOut (F.Carrier d)) J)
    {op J q g₁ g₂} (hg : ∀ r, ProbComp.eval (g₁ r) = ProbComp.eval (g₂ r)) :
    kdfTransferHandler F H n d u key S₂ ⟨op, J, q, g₁⟩ =
      kdfTransferHandler F H n d u key S₂ ⟨op, J, q, g₂⟩ := by
  dsimp only [kdfTransferHandler]
  by_cases hJ : J = {1}
  · simp only [hJ, ↓reduceDIte, maskedOTPadTest, composeDistinguisher, ProbComp.eval_bind]
    exact congrArg (PMF.bind _) (funext fun sub => hg _)
  · simp only [hJ, ↓reduceDIte]

private theorem eval_drawnTransferWord_tail_eq {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params Gs) (Z : Environment (kdfDDHProbFamily Gs F H c) {1})
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool)
    (n : ℕ) (d : F.Desc) (j : ℕ)
    (chalCont : Message → List Bool → List Bool → Bool → List Bool → List Bool →
      List PlainTransferWords → List (List Bool) → List (Bool × List Bool × List Bool) →
      ProbComp Bool)
    (chalBody : DrawnTransferData → ProbComp Bool)
    (hchalBody : ∀ td : DrawnTransferData, td.done = false →
      chalBody td = chalCont td.gMsg td.envState td.evalInput td.choiceBit td.offer0 td.offer1
        td.prefixTransfers td.prefixAnswers td.suffixQueries) :
    ProbComp.eval (do
        let ch ← Z.choose n d
        let c₀ ← BitString.sampleList (Gs.coins n (c n).fn)
        let gb := Gs.gb n (c n).fn c₀
        let x₀ := List.ofFn (ch.inputs 0 : BitString (c n).garblerLen)
        let x₁ := List.ofFn (ch.inputs 1 : BitString (c n).evaluatorLen)
        let gMsg := realGarblerMsgWords gb (Gs.inLen (c n).fn) (c n).garblerLen x₀
        let queries := realEvaluatorQueries gb.encInfo (Gs.inLen (c n).fn) (c n).garblerLen
          (c n).evaluatorLen x₁
        let jCap := min (c n).evaluatorLen j
        let pre ← realSeqTransfersWord F H n d (queries.take jCap)
        let td := buildDrawnTransferData jCap ch.state x₁ gMsg queries pre
        if td.done then
          finishTransferWord Gs F H W msgLen n d td td.prefixTransfers td.prefixAnswers
        else
          chalCont td.gMsg td.envState td.evalInput td.choiceBit td.offer0 td.offer1
            td.prefixTransfers td.prefixAnswers td.suffixQueries) =
      ProbComp.eval (do
        let ch ← Z.choose n d
        let c₀ ← BitString.sampleList (Gs.coins n (c n).fn)
        let gb := Gs.gb n (c n).fn c₀
        let x₀ := List.ofFn (ch.inputs 0 : BitString (c n).garblerLen)
        let x₁ := List.ofFn (ch.inputs 1 : BitString (c n).evaluatorLen)
        let gMsg := realGarblerMsgWords gb (Gs.inLen (c n).fn) (c n).garblerLen x₀
        let queries := realEvaluatorQueries gb.encInfo (Gs.inLen (c n).fn) (c n).garblerLen
          (c n).evaluatorLen x₁
        let jCap := min (c n).evaluatorLen j
        let pre ← realSeqTransfersWord F H n d (queries.take jCap)
        let td ← pure (buildDrawnTransferData jCap ch.state x₁ gMsg queries pre)
        if td.done then
          finishTransferWord Gs F H W msgLen n d td td.prefixTransfers td.prefixAnswers
        else
          chalBody td) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  refine congrArg (PMF.bind (ProbComp.eval (Z.choose n d))) (funext fun ch => ?_)
  refine congrArg (PMF.bind (ProbComp.eval (BitString.sampleList (Gs.coins n (c n).fn))))
    (funext fun c₀ => ?_)
  refine congrArg (PMF.bind _) (funext fun pre => ?_)
  by_cases hdone : (buildDrawnTransferData (min (c n).evaluatorLen j) ch.state
      (List.ofFn (ch.inputs 1))
      (realGarblerMsgWords (Gs.gb n (c n).fn c₀) (Gs.inLen (c n).fn) (c n).garblerLen
        (List.ofFn (ch.inputs 0)))
      (realEvaluatorQueries (Gs.gb n (c n).fn c₀).encInfo (Gs.inLen (c n).fn)
        (c n).garblerLen (c n).evaluatorLen (List.ofFn (ch.inputs 1))) pre).done
  · simp only [hdone, ↓reduceIte]
  · simp only [hdone, Bool.false_eq_true, ↓reduceIte,
      hchalBody _ (Bool.eq_false_iff.mpr hdone)]

private theorem eval_kdfTransferOfWord_eq {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1})
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool) (L : ℕ → ℕ)
    (hWeq : ∀ g : GuessInput (kdfDDHProbFamily Gs F H c) {1},
      Z.guess g.secParam g.desc g.state (g.views, g.outputs) =
        W (g.secParam, g.desc, g.state,
          (kdfDDHProbEncoding Gs F H c).view.encCoalition g.secParam g.desc {1} g.views,
          (kdfDDHProbEncoding Gs F H c).output.encAll g.secParam g.desc g.outputs))
    {n : ℕ} {d : F.Desc}
    (hSm : Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (u v : F.Carrier d) (key : List Bool) :
    ProbComp.eval (F.roundEnvToKDFDistinguisher H
        (F.padHidingEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))
        n d u v key) =
      ProbComp.eval (kdfTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen
        n d u v key) := by
  simp only [PrimeOrderGroupFamily.roundEnvToKDFDistinguisher,
    PrimeOrderGroupFamily.padHidingEnv, kdfDDHDrawnTransferEnv, kdfTransferOfWord,
    kdfDDHDrawnTransferWord, ProbComp.eval_bind, ProbComp.eval_map, PMF.map_bind, PMF.bind_bind,
    PMF.bind_map]
  refine congrArg (PMF.bind (ProbComp.eval (ProbComp.sampleBinaryNat (L n)))) (funext fun j => ?_)
  let chalCont : Message → List Bool → List Bool → Bool → List Bool → List Bool →
      List PlainTransferWords → List (List Bool) → List (Bool × List Bool × List Bool) →
      ProbComp Bool :=
    fun gMsg envState x₁Words σ m₀ m₁ pTs pAns sufQs => do
      let aBits ← F.sampleExpBits n d
      let bBits ← F.sampleExpBits n d
      let r'Bits ← F.sampleExpBits n d
      let s'Bits ← F.sampleExpBits n d
      let kBits ← F.sampleExpBits n d
      let cBits ← F.sampleExpBits n d
      kdfTransferTail Gs F H W msgLen
        (⟨⟨n, d, u, v⟩, key⟩,
          { done := false, envState := envState, evalInput := x₁Words, gMsg := gMsg,
            choiceBit := σ, offer0 := m₀, offer1 := m₁,
            prefixTransfers := pTs, prefixAnswers := pAns, suffixQueries := sufQs })
        aBits bBits r'Bits s'Bits kBits cBits
  calc _ = (ProbComp.eval (kdfDDHTransferEnv F H c Sm S₂ Z j n d)).bind
          (Sum.elim PMF.pure (kdfTransferHandler F H n d u key (S₂ n d))) := by
        refine congrArg (PMF.bind (ProbComp.eval (kdfDDHTransferEnv F H c Sm S₂ Z j n d)))
          (funext fun x => ?_)
        cases x with
        | inl b => simp [ProbComp.eval_pure]
        | inr c' =>
          simp only [Sum.elim_inr, kdfTransferHandler]
          by_cases h : c'.coalition = {1} <;> simp [h, ProbComp.eval_pure]
    _ = _ := by
      refine (eval_kdfDDHTransferEnv_bind_elim F H msgLen c Sm S₂ Z W hWeq n d j hSm hS₂
        (kdfTransferHandler F H n d u key (S₂ n d))
        (fun {_ _ _ _ _} hg => kdfTransferHandler_congr F H n d u key (S₂ n d) hg) chalCont
        (fun _ => True) (fun _ _ _ _ _ => trivial)
        fun gMsg envState x₁Words q₀ _ pTs pAns J hJ sufQs guess hg =>
          eval_kdfPadTest_challenge F H msgLen W n d u v key (S₂ n d) hS₂ gMsg envState x₁Words
            q₀ pTs pAns J hJ sufQs guess hg).trans ?_
      rw [eval_drawnTransferWord_tail_eq F H msgLen c Z W n d j chalCont
        (fun td => do
          let aBits ← F.sampleExpBits n d
          let bBits ← F.sampleExpBits n d
          let r'Bits ← F.sampleExpBits n d
          let s'Bits ← F.sampleExpBits n d
          let kBits ← F.sampleExpBits n d
          let cBits ← F.sampleExpBits n d
          kdfTransferTail Gs F H W msgLen (⟨⟨n, d, u, v⟩, key⟩, td)
            aBits bBits r'Bits s'Bits kBits cBits)
        fun td hdone => by simp only [chalCont, drawnTransferData_eta_false hdone]]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]

private theorem eval_maskedOT_sampleCoins (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc) :
    ProbComp.eval (OracleComp.pi (maskedOT (F.kdfMask H d) (F.kdfMask H d)
      (F.kdfPadsProb n d)).sampleCoins) =
      (ProbComp.eval (F.kdfPadsProb n d)).bind fun r =>
        PMF.pure (Fin.cases (motive := MaskedOTCoins (F.Carrier d)) r fun _ => ()) := by
  simp only [maskedOT, OracleComp.pi_succ, ProbComp.eval_bind, Fin.cases_succ]
  refine congrArg (ProbComp.eval (F.kdfPadsProb n d)).bind (funext fun r =>
    congrArg PMF.pure (funext fun i => ?_))
  fin_cases i <;> rfl

private theorem eval_ddhPadTransfer_challenge {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool)
    (n : ℕ) (d : F.Desc) (u v w : F.Carrier d)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hH : ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (gMsg : Message) (envState x₁Words : List Bool)
    (q₀ : (s : Fin 2) → OTIn (List Bool) s) (pTs : List PlainTransferWords)
    (pAns : List (List Bool)) (J : Finset (Fin 2)) (hJ : J = evalCoal)
    (sufQs : List (Bool × List Bool × List Bool))
    (hlen : (let σ : Bool := q₀ 1
      (if σ then (q₀ 0).snd else (q₀ 0).fst).length = msgLen n))
    (guess : ((s : J) → PartyView (OTIn (List Bool))
      (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
      (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool))) s) ×
      ((s : Fin 2) → OTOut (List Bool) s) → ProbComp Bool)
    (hguess : ∀ vJ ansJ, ProbComp.eval (guess (vJ, ansJ)) = ProbComp.eval do
      let suf ← simSeqTransfersWord F H n (msgLen n) sufQs.length d
        (sufQs.map Prod.fst) (sufQs.map fun q => if q.fst then q.snd.snd else q.snd.fst)
      let ans₁ : List Bool := ansJ 1
      doneYaoWord Gs F W n d gMsg envState x₁Words
        (pTs ++ [transferWordsOfMaskedDDH F d
          (vJ ⟨1, hJ ▸ Finset.mem_singleton_self 1⟩).coins
          (vJ ⟨1, hJ ▸ Finset.mem_singleton_self 1⟩).received] ++ suf)
        (pAns ++ [ans₁] ++
          sufQs.map fun q => if q.fst then q.snd.snd else q.snd.fst)) :
    (ProbComp.eval (composeRoundEnvProg (maskedOT (F.kdfMask H d) (F.kdfMask H d)
        (F.kdfPadsProb n d)) (otWorld (F.Carrier d))
        (fun _ J' q => (F.ddhOTProbProtocol n d).realJointProg noOracleWorld J' q)
        (fun _ => S₂) J q₀ guess 0)).bind
      (Sum.elim PMF.pure fun c' =>
        if h : c'.coalition = {1} then
          ProbComp.eval (F.ddhOTProbReduction n d c'.query
            (fun r => c'.guess (fun s => r.fst ⟨s.val, h ▸ s.property⟩, r.snd)) u v w)
        else PMF.pure false) =
      ProbComp.eval (do
        let r₀Bits ← F.sampleExpBits n d
        let r₁Bits ← F.sampleExpBits n d
        let bBits ← F.sampleExpBits n d
        let rBits ← F.sampleExpBits n d
        let sBits ← F.sampleExpBits n d
        ddhTransferTail Gs F H W msgLen
          (⟨⟨n, d, u, v⟩, w⟩,
            { done := false, envState := envState, evalInput := x₁Words, gMsg := gMsg,
              choiceBit := q₀ 1, offer0 := (q₀ 0).fst, offer1 := (q₀ 0).snd,
              prefixTransfers := pTs, prefixAnswers := pAns, suffixQueries := sufQs })
          r₀Bits r₁Bits bBits rBits sBits) := by
  subst hJ
  have hsubJ : subCoalition (Function.Embedding.refl (Fin 2)) evalCoal = evalCoal := by decide
  dsimp only [composeRoundEnvProg]
  rw [ProbComp.eval_bind, eval_maskedOT_sampleCoins F H n d]
  simp only [maskedOT, roundEnvProg, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind, Sum.elim_inr, hsubJ, ↓reduceDIte, PrimeOrderGroupFamily.kdfPadsProb,
    PrimeOrderGroupFamily.ddhOTProbReduction, ddhOTReductionWithCoinsOf, roundDistinguisher,
    kernelProg, pure_bind]
  refine congrArg (PMF.bind (ProbComp.eval (F.sampleExpBits n d))) (funext fun r₀Bits => ?_)
  refine congrArg (PMF.bind (ProbComp.eval (F.sampleExpBits n d))) (funext fun r₁Bits => ?_)
  refine congrArg (PMF.bind (ProbComp.eval (F.sampleExpBits n d))) (funext fun bBits => ?_)
  refine congrArg (PMF.bind (ProbComp.eval (F.sampleExpBits n d))) (funext fun rBits => ?_)
  refine congrArg (PMF.bind (ProbComp.eval (F.sampleExpBits n d))) (funext fun sBits => ?_)
  rw [hguess]
  simp only [ddhTransferTail, finishTransferWord, simSeqTransfersWord, ProbComp.eval_bind]
  let q := F.order d
  let g := F.generator d
  let r₀ := (BitString.binaryValue r₀Bits : ZMod q) • g
  let r₁ := (BitString.binaryValue r₁Bits : ZMod q) • g
  let bq : Bool := q₀ 1
  have hq : q₀ = Fin.cases (motive := OTIn (List Bool)) (q₀ 0) (fun _ => bq) := by
    funext s
    fin_cases s <;> rfl
  dsimp only at hlen
  change (if bq then (q₀ 0).snd else (q₀ 0).fst).length = msgLen n at hlen
  rw [hq]
  refine congrArg (PMF.bind _) (funext fun suf => congrArg ProbComp.eval
    (congrArg₂ (doneYaoWord Gs F W n d gMsg envState x₁Words)
      (congrArg (fun t => pTs ++ [t] ++ suf) ?_)
      (congrArg (fun a => pAns ++ [a] ++
        sufQs.map fun q => if q.fst then q.snd.snd else q.snd.fst) ?_)))
  · dsimp only [transferWordsOfMaskedDDH]
    rw [Schedule.Received.split_append, ddhOTPairWords_eq_raw]
    congr 1
    let e₀ := (BitString.binaryValue rBits : ZMod q) • g +
      (BitString.binaryValue sBits : ZMod q) • u
    let b := (BitString.binaryValue bBits : ZMod q)
    cases bq
    · change ddhOTPairWordsRaw (F.encode d e₀) (F.encode d (b • e₀ + r₀))
        (F.encode d v) (F.encode d (w - b • v + r₁)) =
        ddhOTPairWordsRaw (F.encode d e₀) (F.add (d, F.encode d (b • e₀), F.encode d r₀))
          (F.encode d v) (F.add (d, F.encode d (w - b • v), F.encode d r₁))
      rw [F.add_encode, F.add_encode]
    · change ddhOTPairWordsRaw (F.encode d v) (F.encode d (w - b • v + r₀))
        (F.encode d e₀) (F.encode d (b • e₀ + r₁)) =
        ddhOTPairWordsRaw (F.encode d v) (F.add (d, F.encode d (w - b • v), F.encode d r₀))
          (F.encode d e₀) (F.add (d, F.encode d (b • e₀), F.encode d r₁))
      rw [F.add_encode, F.add_encode]
  · cases hσ : bq
    · simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hlen
      exact F.kdfMask_kdfMask H d r₀ (hlen.trans (hH r₀).symm)
    · simp only [hσ, ↓reduceIte] at hlen
      exact F.kdfMask_kdfMask H d r₁ (hlen.trans (hH r₁).symm)

private theorem garblerOffer_length_of_hasTokenLength {Fn : Type} {Gs : Scheme Fn}
    {n : ℕ} {c₀Params : Params Gs} {L : ℕ} (hlabel : Gs.HasTokenLength n c₀Params.fn L)
    {c₀ : List Bool}
    (hc₀ : c₀ ∈ (ProbComp.eval (BitString.sampleList (Gs.coins n c₀Params.fn))).support)
    (t : Fin c₀Params.evaluatorLen) (b : Bool) :
    (garblerOffer Gs n c₀Params c₀ t b).length = L := by
  have hcoins : c₀.length = Gs.coins n c₀Params.fn :=
    BitString.mem_support_uniformList_iff.mp (BitString.eval_sampleList _ ▸ hc₀)
  have he := hlabel _ (Gs.mem_support_eval_garble_iff.mpr ⟨c₀, hcoins, rfl⟩)
  have hpos : 0 < 2 * Gs.inLen c₀Params.fn := by
    have ht : (t : ℕ) < Gs.inLen c₀Params.fn - c₀Params.garblerLen := t.isLt
    omega
  exact (BitString.length_listRow _ _ _).trans (he ▸ Nat.mul_div_cancel_left L hpos)

private noncomputable def ddhTransferHandler (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc) (u v w : F.Carrier d)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (OTOut (F.Carrier d)) J) :
    RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool))) → PMF Bool :=
  fun c' =>
    (ProbComp.eval (composeRoundEnvProg (maskedOT (F.kdfMask H d) (F.kdfMask H d)
        (F.kdfPadsProb n d)) (otWorld (F.Carrier d))
      (fun _ J' q => (F.ddhOTProbProtocol n d).realJointProg noOracleWorld J' q)
      (fun _ => S₂) c'.coalition c'.query c'.guess 0)).bind
      (Sum.elim PMF.pure fun c'' =>
        if h : c''.coalition = {1} then
          ProbComp.eval (F.ddhOTProbReduction n d c''.query
            (fun r => c''.guess (fun s => r.fst ⟨s.val, h ▸ s.property⟩, r.snd)) u v w)
        else PMF.pure false)

private theorem ddhTransferHandler_congr (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc) (u v w : F.Carrier d)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (OTOut (F.Carrier d)) J)
    {op J q g₁ g₂} (hg : ∀ r, ProbComp.eval (g₁ r) = ProbComp.eval (g₂ r)) :
    ddhTransferHandler F H n d u v w S₂ ⟨op, J, q, g₁⟩ =
      ddhTransferHandler F H n d u v w S₂ ⟨op, J, q, g₂⟩ := by
  simp only [ddhTransferHandler, composeRoundEnvProg, roundEnvProg, maskedOT, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, Sum.elim_inr]
  refine congrArg (PMF.bind _) (funext fun c₁ => ?_)
  by_cases hJ : subCoalition (Function.Embedding.refl (Fin 2)) J = {1}
  · simp only [hJ, ↓reduceDIte, PrimeOrderGroupFamily.ddhOTProbReduction,
      ddhOTReductionWithCoinsOf, roundDistinguisher, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun bBits =>
      congrArg (PMF.bind _) (funext fun rBits =>
        congrArg (PMF.bind _) (funext fun sBits =>
          congrArg (PMF.bind _) (funext fun res => hg _))))
  · simp only [hJ, ↓reduceDIte]

private theorem eval_ddhTransferOfWord_eq {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1})
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool) (L : ℕ → ℕ)
    (hWeq : ∀ g : GuessInput (kdfDDHProbFamily Gs F H c) {1},
      Z.guess g.secParam g.desc g.state (g.views, g.outputs) =
        W (g.secParam, g.desc, g.state,
          (kdfDDHProbEncoding Gs F H c).view.encCoalition g.secParam g.desc {1} g.views,
          (kdfDDHProbEncoding Gs F H c).output.encAll g.secParam g.desc g.outputs))
    {n : ℕ} {d : F.Desc}
    (hSm : Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (hH : ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hlabel : Gs.HasTokenLength n (c n).fn (msgLen n))
    (u v w : F.Carrier d) :
    ProbComp.eval (F.roundEnvToDDHDistinguisher
        (F.padTransferEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))
        n d u v w) =
      ProbComp.eval (ddhTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen
        n d u v w) := by
  simp only [PrimeOrderGroupFamily.roundEnvToDDHDistinguisher,
    PrimeOrderGroupFamily.padTransferEnv, kdfDDHDrawnTransferEnv, ddhTransferOfWord,
    kdfDDHDrawnTransferWord, ProbComp.eval_bind, PMF.bind_bind]
  refine congrArg (PMF.bind (ProbComp.eval (ProbComp.sampleBinaryNat (L n)))) (funext fun j => ?_)
  let chalCont : Message → List Bool → List Bool → Bool → List Bool → List Bool →
      List PlainTransferWords → List (List Bool) → List (Bool × List Bool × List Bool) →
      ProbComp Bool :=
    fun gMsg envState x₁Words σ m₀ m₁ pTs pAns sufQs => do
      let r₀Bits ← F.sampleExpBits n d
      let r₁Bits ← F.sampleExpBits n d
      let bBits ← F.sampleExpBits n d
      let rBits ← F.sampleExpBits n d
      let sBits ← F.sampleExpBits n d
      ddhTransferTail Gs F H W msgLen
        (⟨⟨n, d, u, v⟩, w⟩,
          { done := false, envState := envState, evalInput := x₁Words, gMsg := gMsg,
            choiceBit := σ, offer0 := m₀, offer1 := m₁,
            prefixTransfers := pTs, prefixAnswers := pAns, suffixQueries := sufQs })
        r₀Bits r₁Bits bBits rBits sBits
  calc _ = (ProbComp.eval (kdfDDHTransferEnv F H c Sm S₂ Z j n d)).bind
          (Sum.elim PMF.pure (ddhTransferHandler F H n d u v w (S₂ n d))) := by
        refine congrArg (PMF.bind (ProbComp.eval (kdfDDHTransferEnv F H c Sm S₂ Z j n d)))
          (funext fun x => ?_)
        cases x
        · simp [ProbComp.eval_pure, PMF.pure_bind]
        · simp only [Sum.elim_inr, ddhTransferHandler]
          refine congrArg (PMF.bind _) (funext fun res => ?_)
          cases res with
          | inl b => simp [ProbComp.eval_pure]
          | inr c'' => by_cases h : c''.coalition = {1} <;> simp [h, ProbComp.eval_pure]
    _ = _ := by
      refine (eval_kdfDDHTransferEnv_bind_elim F H msgLen c Sm S₂ Z W hWeq n d j hSm hS₂
        (ddhTransferHandler F H n d u v w (S₂ n d))
        (fun {_ _ _ _ _} hg => ddhTransferHandler_congr F H n d u v w (S₂ n d) hg) chalCont
        (fun q₀ => let σ : Bool := q₀ 1; (if σ then (q₀ 0).snd else (q₀ 0).fst).length = msgLen n)
        (fun x₀ x₁ c₀ hc₀ t => by
          cases x₁ t
          · exact garblerOffer_length_of_hasTokenLength hlabel hc₀ t false
          · exact garblerOffer_length_of_hasTokenLength hlabel hc₀ t true)
        fun gMsg envState x₁Words q₀ hlen pTs pAns J hJ sufQs guess hg =>
          eval_ddhPadTransfer_challenge F H msgLen W n d u v w (S₂ n d) hH gMsg envState x₁Words
            q₀ pTs pAns J hJ sufQs hlen guess hg).trans ?_
      rw [eval_drawnTransferWord_tail_eq F H msgLen c Z W n d j chalCont
        (fun td => do
          let r₀Bits ← F.sampleExpBits n d
          let r₁Bits ← F.sampleExpBits n d
          let bBits ← F.sampleExpBits n d
          let rBits ← F.sampleExpBits n d
          let sBits ← F.sampleExpBits n d
          ddhTransferTail Gs F H W msgLen (⟨⟨n, d, u, v⟩, w⟩, td)
            r₀Bits r₁Bits bBits rBits sBits)
        fun td hdone => by simp only [chalCont, drawnTransferData_eta_false hdone]]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]

/-- The four key-derivation and DDH games on `kdfTransferOfWord` and `ddhTransferOfWord`
applied to `kdfDDHDrawnTransferWord` coincide with the non-certified games on
`kdfDDHDrawnTransferEnv`. -/
theorem eval_kdfDDHDrawnTransferWord_games_eq {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1})
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool) (L : ℕ → ℕ)
    (hWeq : ∀ g : GuessInput (kdfDDHProbFamily Gs F H c) {1},
      Z.guess g.secParam g.desc g.state (g.views, g.outputs) =
        W (g.secParam, g.desc, g.state,
          (kdfDDHProbEncoding Gs F H c).view.encCoalition g.secParam g.desc {1} g.views,
          (kdfDDHProbEncoding Gs F H c).output.encAll g.secParam g.desc g.outputs))
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (hH : ∀ n d, d ∈ (ProbComp.eval (setup n)).support →
      ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n)) (n : ℕ) :
    F.kdfIdealGame (fun m => ProbComp.eval (setup m)) msgLen
        (kdfTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen) n =
      F.kdfIdealGame (fun m => ProbComp.eval (setup m)) msgLen
        (F.roundEnvToKDFDistinguisher H
          (F.padHidingEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))) n ∧
    F.kdfRealGame (fun m => ProbComp.eval (setup m)) H
        (kdfTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen) n =
      F.kdfRealGame (fun m => ProbComp.eval (setup m)) H
        (F.roundEnvToKDFDistinguisher H
          (F.padHidingEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))) n ∧
    F.ddhRealGame (fun m => ProbComp.eval (setup m))
        (ddhTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen) n =
      F.ddhRealGame (fun m => ProbComp.eval (setup m))
        (F.roundEnvToDDHDistinguisher
          (F.padTransferEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))) n ∧
    F.ddhRandomGame (fun m => ProbComp.eval (setup m))
        (ddhTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen) n =
      F.ddhRandomGame (fun m => ProbComp.eval (setup m))
        (F.roundEnvToDDHDistinguisher
          (F.padTransferEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))) n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine congrArg (PMF.bind (ProbComp.eval (setup n))) (funext fun d => ?_)
    refine congrArg (PMF.bind _) (funext fun a =>
      congrArg (PMF.bind _) (funext fun b =>
        congrArg (PMF.bind _) (funext fun key => ?_)))
    exact (eval_kdfTransferOfWord_eq F H msgLen c Sm S₂ Z W L hWeq (hSm n d) (hS₂ n d)
      (a • F.generator d) (b • F.generator d) key).symm
  · refine congrArg (PMF.bind (ProbComp.eval (setup n))) (funext fun d => ?_)
    refine congrArg (PMF.bind _) (funext fun a =>
      congrArg (PMF.bind _) (funext fun b =>
        congrArg (PMF.bind _) (funext fun r => ?_)))
    exact (eval_kdfTransferOfWord_eq F H msgLen c Sm S₂ Z W L hWeq (hSm n d) (hS₂ n d)
      (a • F.generator d) (b • F.generator d) (H (d, F.encode d (r • F.generator d)))).symm
  · rw [PrimeOrderGroupFamily.ddhRealGame, Game.withSetup]
    refine pmf_bind_eq_of_support (ProbComp.eval (setup n)) fun d hd => ?_
    dsimp only
    rw [eval_ddhRealExperiment, eval_ddhRealExperiment]
    refine congrArg (PMF.bind _) (funext fun a =>
      congrArg (PMF.bind _) (funext fun b => ?_))
    exact (eval_ddhTransferOfWord_eq F H msgLen c Sm S₂ Z W L hWeq (hSm n d) (hS₂ n d)
      (hH n d hd) (hlabel n) (a • F.generator d) (b • F.generator d)
      ((a * b) • F.generator d)).symm
  · rw [PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup]
    refine pmf_bind_eq_of_support (ProbComp.eval (setup n)) fun d hd => ?_
    dsimp only
    rw [eval_ddhRandomExperiment, eval_ddhRandomExperiment]
    refine congrArg (PMF.bind _) (funext fun a =>
      congrArg (PMF.bind _) (funext fun b =>
        congrArg (PMF.bind _) (funext fun r => ?_)))
    exact (eval_ddhTransferOfWord_eq F H msgLen c Sm S₂ Z W L hWeq (hSm n d) (hS₂ n d)
      (hH n d hd) (hlabel n) (a • F.generator d) (b • F.generator d)
      (r • F.generator d)).symm

/-- `F.kdfIdealGame` of `kdfTransferOfWord` over `kdfDDHDrawnTransferWord` equals `F.kdfIdealGame`
of `roundEnvToKDFDistinguisher` over `kdfDDHDrawnTransferEnv`. -/
theorem eval_kdfDDHDrawnTransferWord_kdfIdealGame_eq {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1})
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool) (L : ℕ → ℕ)
    (hWeq : ∀ g : GuessInput (kdfDDHProbFamily Gs F H c) {1},
      Z.guess g.secParam g.desc g.state (g.views, g.outputs) =
        W (g.secParam, g.desc, g.state,
          (kdfDDHProbEncoding Gs F H c).view.encCoalition g.secParam g.desc {1} g.views,
          (kdfDDHProbEncoding Gs F H c).output.encAll g.secParam g.desc g.outputs))
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (hH : ∀ n d, d ∈ (ProbComp.eval (setup n)).support →
      ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n)) (n : ℕ) :
    F.kdfIdealGame (fun m => ProbComp.eval (setup m)) msgLen
        (kdfTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen) n =
      F.kdfIdealGame (fun m => ProbComp.eval (setup m)) msgLen
        (F.roundEnvToKDFDistinguisher H
          (F.padHidingEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))) n :=
  (eval_kdfDDHDrawnTransferWord_games_eq F setup H msgLen c Sm S₂ Z W L hWeq hSm hS₂ hH hlabel
    n).1

/-- `F.kdfRealGame` of `kdfTransferOfWord` over `kdfDDHDrawnTransferWord` equals `F.kdfRealGame`
of `roundEnvToKDFDistinguisher` over `kdfDDHDrawnTransferEnv`. -/
theorem eval_kdfDDHDrawnTransferWord_kdfRealGame_eq {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1})
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool) (L : ℕ → ℕ)
    (hWeq : ∀ g : GuessInput (kdfDDHProbFamily Gs F H c) {1},
      Z.guess g.secParam g.desc g.state (g.views, g.outputs) =
        W (g.secParam, g.desc, g.state,
          (kdfDDHProbEncoding Gs F H c).view.encCoalition g.secParam g.desc {1} g.views,
          (kdfDDHProbEncoding Gs F H c).output.encAll g.secParam g.desc g.outputs))
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (hH : ∀ n d, d ∈ (ProbComp.eval (setup n)).support →
      ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n)) (n : ℕ) :
    F.kdfRealGame (fun m => ProbComp.eval (setup m)) H
        (kdfTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen) n =
      F.kdfRealGame (fun m => ProbComp.eval (setup m)) H
        (F.roundEnvToKDFDistinguisher H
          (F.padHidingEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))) n :=
  (eval_kdfDDHDrawnTransferWord_games_eq F setup H msgLen c Sm S₂ Z W L hWeq hSm hS₂ hH hlabel
    n).2.1

/-- `F.ddhRealGame` of `ddhTransferOfWord` over `kdfDDHDrawnTransferWord` equals `F.ddhRealGame`
of `roundEnvToDDHDistinguisher` over `kdfDDHDrawnTransferEnv`. -/
theorem eval_kdfDDHDrawnTransferWord_ddhRealGame_eq {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1})
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool) (L : ℕ → ℕ)
    (hWeq : ∀ g : GuessInput (kdfDDHProbFamily Gs F H c) {1},
      Z.guess g.secParam g.desc g.state (g.views, g.outputs) =
        W (g.secParam, g.desc, g.state,
          (kdfDDHProbEncoding Gs F H c).view.encCoalition g.secParam g.desc {1} g.views,
          (kdfDDHProbEncoding Gs F H c).output.encAll g.secParam g.desc g.outputs))
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (hH : ∀ n d, d ∈ (ProbComp.eval (setup n)).support →
      ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n)) (n : ℕ) :
    F.ddhRealGame (fun m => ProbComp.eval (setup m))
        (ddhTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen) n =
      F.ddhRealGame (fun m => ProbComp.eval (setup m))
        (F.roundEnvToDDHDistinguisher
          (F.padTransferEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))) n :=
  (eval_kdfDDHDrawnTransferWord_games_eq F setup H msgLen c Sm S₂ Z W L hWeq hSm hS₂ hH hlabel
    n).2.2.1

/-- `F.ddhRandomGame` of `ddhTransferOfWord` over `kdfDDHDrawnTransferWord` equals
`F.ddhRandomGame` of `roundEnvToDDHDistinguisher` over `kdfDDHDrawnTransferEnv`. -/
theorem eval_kdfDDHDrawnTransferWord_ddhRandomGame_eq {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1})
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool) (L : ℕ → ℕ)
    (hWeq : ∀ g : GuessInput (kdfDDHProbFamily Gs F H c) {1},
      Z.guess g.secParam g.desc g.state (g.views, g.outputs) =
        W (g.secParam, g.desc, g.state,
          (kdfDDHProbEncoding Gs F H c).view.encCoalition g.secParam g.desc {1} g.views,
          (kdfDDHProbEncoding Gs F H c).output.encAll g.secParam g.desc g.outputs))
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (hH : ∀ n d, d ∈ (ProbComp.eval (setup n)).support →
      ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n)) (n : ℕ) :
    F.ddhRandomGame (fun m => ProbComp.eval (setup m))
        (ddhTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen) n =
      F.ddhRandomGame (fun m => ProbComp.eval (setup m))
        (F.roundEnvToDDHDistinguisher
          (F.padTransferEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))) n :=
  (eval_kdfDDHDrawnTransferWord_games_eq F setup H msgLen c Sm S₂ Z W L hWeq hSm hS₂ hH hlabel
    n).2.2.2

/-! ### Plain-model evaluator security (Stage C of #5293 / #6045) -/

private theorem evaluatorLen_le_two_pow_log_succ (k : ℕ) : k ≤ 2 ^ (Nat.log 2 k + 1) :=
  (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k).le

private theorem two_pow_log_succ_le (k : ℕ) : 2 ^ (Nat.log 2 k + 1) ≤ 2 * k + 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · calc
      2 ^ (Nat.log 2 k + 1) = 2 * 2 ^ Nat.log 2 k := by rw [pow_succ']
      _ ≤ 2 * k := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.ne_of_gt hk))
      _ ≤ 2 * k + 2 := Nat.le_add_right _ 2

private theorem polynomiallyBounded_two_pow_log_succ {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} {c : ℕ → Params Gs}
    (heff : Gs.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn)) :
    PolynomiallyBounded fun n => 2 ^ (Nat.log 2 (c n).evaluatorLen + 1) := by
  have hkPoly : PolynomiallyBounded fun n => (c n).evaluatorLen :=
    (encParams_evaluatorLen_polyTime hc heff.inLen).polynomiallyBounded
  have hlin : PolynomiallyBounded fun n => 2 * (c n).evaluatorLen + 2 := by fun_prop
  exact PolynomiallyBounded.mono hlin (Filter.Eventually.of_forall fun n => two_pow_log_succ_le _)

private theorem hn_eq_on_support {F : PrimeOrderGroupFamily} (H : F.Desc × List Bool → List Bool)
    (len : ℕ) (d : F.Desc) (hd : ∀ r : F.Carrier d, (H (d, F.encode d r)).length = len)
    (r : F.Carrier d) :
    (H (d, F.encode d r) ++ List.replicate len false).take len = H (d, F.encode d r) := by
  rw [List.take_left' (hd r)]

private theorem hn_kdfMask_eq {F : PrimeOrderGroupFamily} (H Hn : F.Desc × List Bool → List Bool)
    (d : F.Desc) (heq : ∀ r : F.Carrier d, Hn (d, F.encode d r) = H (d, F.encode d r)) :
    F.kdfMask Hn d = F.kdfMask H d := by
  funext r m
  simp only [PrimeOrderGroupFamily.kdfMask, heq r]

private noncomputable def truncEnv {Fn : Type} {Gs : Scheme Fn} (F : PrimeOrderGroupFamily)
    {H : F.Desc × List Bool → List Bool} (Hn : F.Desc × List Bool → List Bool)
    (c : ℕ → Params Gs) (Z : Environment (kdfDDHProbFamily Gs F H c) {1}) :
    Environment (kdfDDHProbFamily Gs F Hn c) {1} where
  choose n d := (fun ch => ⟨ch.inputs, ch.state⟩) <$> Z.choose n d
  guess n d st r :=
    Z.guess n d st (fun i => ⟨(r.fst i).input, (r.fst i).coins, (r.fst i).received⟩, r.snd)

private theorem kdfDDHProbFamily_hn_eq {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H Hn : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (T₁ : (n : ℕ) → (I : Finset (Fin 2)) →
      CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I)
    (Sm Smn : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1}) (n : ℕ)
    (hmask : ∀ d ∈ (ProbComp.eval (setup n)).support, F.kdfMask Hn d = F.kdfMask H d)
    (hSm : ∀ d ∈ (ProbComp.eval (setup n)).support, Smn n d = Sm n d) :
    (kdfDDHProbFamily Gs F Hn c).idealGame (fun m => ProbComp.eval (setup m)) {1}
        (kdfDDHProbSim F Hn c T₁ Smn S₂ {1}) (truncEnv F Hn c Z) n =
      (kdfDDHProbFamily Gs F H c).idealGame (fun m => ProbComp.eval (setup m)) {1}
        (kdfDDHProbSim F H c T₁ Sm S₂ {1}) Z n ∧
    (kdfDDHProbFamily Gs F Hn c).realGame (fun m => ProbComp.eval (setup m)) {1}
        (truncEnv F Hn c Z) n =
      (kdfDDHProbFamily Gs F H c).realGame (fun m => ProbComp.eval (setup m)) {1} Z n := by
  refine ⟨?_, ?_⟩
  · simp only [ProtocolFamily.idealGame]
    refine pmf_bind_eq_of_support (ProbComp.eval (setup n)) fun d hd => ?_
    simp only [truncEnv, ProbComp.eval_map, kdfDDHProbFamily, kdfDDHProbSim,
      hmask d hd, hSm d hd]
    peel_binds ch r
    exact congrArg (fun x => ProbComp.eval (Z.guess n d ch.state x))
      (Prod.ext (funext fun i => PartyView.ext rfl rfl rfl) rfl)
  · simp only [ProtocolFamily.realGame]
    refine pmf_bind_eq_of_support (ProbComp.eval (setup n)) fun d hd => ?_
    simp only [truncEnv, ProbComp.eval_map, kdfDDHProbFamily, hmask d hd]
    peel_binds ch r
    exact congrArg (fun x => ProbComp.eval (Z.guess n d ch.state x))
      (Prod.ext (funext fun i => PartyView.ext rfl rfl rfl) rfl)

private theorem kdfDDHProbEnvToPrvSim_hn_eq {Fn Λ : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H Hn : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs) (Φ : SideInfo Fn Λ)
    (S : ℕ → PrvSimulator Λ)
    (Sm Smn : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1}) (n : ℕ)
    (hmask : ∀ d ∈ (ProbComp.eval (setup n)).support, F.kdfMask Hn d = F.kdfMask H d)
    (hSm : ∀ d ∈ (ProbComp.eval (setup n)).support, Smn n d = Sm n d) :
    prvSimAdvantage Gs Φ n (S n)
        (kdfDDHProbEnvToPrvSim F setup Hn c Smn S₂ (truncEnv F Hn c Z) n) =
      prvSimAdvantage Gs Φ n (S n) (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z n) := by
  have hExp : ∀ b : Bool,
      ProbComp.eval (prvSimExperiment Gs Φ n (S n)
        (kdfDDHProbEnvToPrvSim F setup Hn c Smn S₂ (truncEnv F Hn c Z) n) b) =
      ProbComp.eval (prvSimExperiment Gs Φ n (S n)
        (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z n) b) := fun b => by
    simp only [prvSimExperiment, kdfDDHProbEnvToPrvSim, evaluatorEnvToPrvSim,
      evaluatorDistinguisherToPrvSim, truncEnv, pmf_norm]
    refine pmf_bind_eq_of_support (ProbComp.eval (setup n)) fun d hd => ?_
    simp only [hmask d hd, hSm d hd]
  simp only [prvSimAdvantage, Experiment.advantage, hExp false, hExp true]

private theorem kdf_ddh_games_hn_eq {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H Hn : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (Sm Smn : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1}) (L : ℕ → ℕ) (n : ℕ)
    (heq : ∀ d ∈ (ProbComp.eval (setup n)).support,
      ∀ r : F.Carrier d, Hn (d, F.encode d r) = H (d, F.encode d r))
    (hSm : ∀ d ∈ (ProbComp.eval (setup n)).support, Smn n d = Sm n d) :
    F.kdfIdealGame (fun m => ProbComp.eval (setup m)) msgLen
        (F.roundEnvToKDFDistinguisher Hn (F.padHidingEnv Hn F.kdfPadsProb S₂
          (kdfDDHDrawnTransferEnv F Hn c Smn S₂ (truncEnv F Hn c Z) L))) n =
      F.kdfIdealGame (fun m => ProbComp.eval (setup m)) msgLen
        (F.roundEnvToKDFDistinguisher H
          (F.padHidingEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))) n ∧
    F.kdfRealGame (fun m => ProbComp.eval (setup m)) Hn
        (F.roundEnvToKDFDistinguisher Hn (F.padHidingEnv Hn F.kdfPadsProb S₂
          (kdfDDHDrawnTransferEnv F Hn c Smn S₂ (truncEnv F Hn c Z) L))) n =
      F.kdfRealGame (fun m => ProbComp.eval (setup m)) H
        (F.roundEnvToKDFDistinguisher H
          (F.padHidingEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))) n ∧
    F.ddhRealGame (fun m => ProbComp.eval (setup m))
        (F.roundEnvToDDHDistinguisher (F.padTransferEnv Hn F.kdfPadsProb S₂
          (kdfDDHDrawnTransferEnv F Hn c Smn S₂ (truncEnv F Hn c Z) L))) n =
      F.ddhRealGame (fun m => ProbComp.eval (setup m))
        (F.roundEnvToDDHDistinguisher
          (F.padTransferEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))) n ∧
    F.ddhRandomGame (fun m => ProbComp.eval (setup m))
        (F.roundEnvToDDHDistinguisher (F.padTransferEnv Hn F.kdfPadsProb S₂
          (kdfDDHDrawnTransferEnv F Hn c Smn S₂ (truncEnv F Hn c Z) L))) n =
      F.ddhRandomGame (fun m => ProbComp.eval (setup m))
        (F.roundEnvToDDHDistinguisher
          (F.padTransferEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))) n := by
  have hpoint : ∀ d ∈ (ProbComp.eval (setup n)).support,
      ProbComp.eval (kdfDDHDrawnTransferEnv F Hn c Smn S₂ (truncEnv F Hn c Z) L n d) =
        ProbComp.eval (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L n d) := by
    intro d hd
    have hmask : F.kdfMask Hn d = F.kdfMask H d := hn_kdfMask_eq H Hn d (heq d hd)
    simp only [kdfDDHDrawnTransferEnv, kdfDDHTransferEnv, hmask, hSm d hd, pmf_norm]
    peel_binds j
    simp only [truncEnv, ProbComp.eval_map, PMF.bind_map]
    rfl
  have hpad : ∀ d ∈ (ProbComp.eval (setup n)).support,
      (fun u v key => ProbComp.eval (F.roundEnvToKDFDistinguisher Hn (F.padHidingEnv Hn
        F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F Hn c Smn S₂ (truncEnv F Hn c Z) L)) n d
          u v key)) =
      (fun u v key => ProbComp.eval (F.roundEnvToKDFDistinguisher H (F.padHidingEnv H
        F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L)) n d u v key)) ∧
      (fun u v w => ProbComp.eval (F.roundEnvToDDHDistinguisher (F.padTransferEnv Hn
        F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F Hn c Smn S₂ (truncEnv F Hn c Z) L)) n d
          u v w)) =
      (fun u v w => ProbComp.eval (F.roundEnvToDDHDistinguisher (F.padTransferEnv H
        F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L)) n d u v w)) := by
    intro d hd
    have hmask : F.kdfMask Hn d = F.kdfMask H d := hn_kdfMask_eq H Hn d (heq d hd)
    refine ⟨funext₃ fun u v key => ?_, funext₃ fun u v w => ?_⟩
    · simp only [PrimeOrderGroupFamily.roundEnvToKDFDistinguisher,
        PrimeOrderGroupFamily.padHidingEnv, pmf_norm, hmask, hpoint d hd]
    · simp only [PrimeOrderGroupFamily.roundEnvToDDHDistinguisher,
        PrimeOrderGroupFamily.padTransferEnv, pmf_norm, hmask, hpoint d hd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine pmf_bind_eq_of_support (ProbComp.eval (setup n)) fun d hd => ?_
    simp only [pmf_norm]
    peel_binds a b key
    exact congrFun (congrFun (congrFun (hpad d hd).1 _) _) _
  · refine pmf_bind_eq_of_support (ProbComp.eval (setup n)) fun d hd => ?_
    simp only [pmf_norm, heq d hd]
    peel_binds a b r
    exact congrFun (congrFun (congrFun (hpad d hd).1 _) _) _
  · rw [PrimeOrderGroupFamily.ddhRealGame, PrimeOrderGroupFamily.ddhRealGame, Game.withSetup,
      Game.withSetup]
    refine pmf_bind_eq_of_support (ProbComp.eval (setup n)) fun d hd => ?_
    rw [eval_ddhRealExperiment, eval_ddhRealExperiment]
    peel_binds a b
    exact congrFun (congrFun (congrFun (hpad d hd).2 _) _) _
  · rw [PrimeOrderGroupFamily.ddhRandomGame, PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup,
      Game.withSetup]
    refine pmf_bind_eq_of_support (ProbComp.eval (setup n)) fun d hd => ?_
    rw [eval_ddhRandomExperiment, eval_ddhRandomExperiment]
    peel_binds a b r
    exact congrFun (congrFun (congrFun (hpad d hd).2 _) _) _

private theorem advantage_kdfDDHProbFamily_evaluator_bound_n {Fn Λ : Type} {Gs : Scheme Fn}
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (T₁ : (n : ℕ) → (I : Finset (Fin 2)) →
      CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1})
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool)
    (hWeq : ∀ g : GuessInput (kdfDDHProbFamily Gs F H c) {1},
      Z.guess g.secParam g.desc g.state (g.views, g.outputs) =
        W (g.secParam, g.desc, g.state,
          (kdfDDHProbEncoding Gs F H c).view.encCoalition g.secParam g.desc {1} g.views,
          (kdfDDHProbEncoding Gs F H c).output.encAll g.secParam g.desc g.outputs))
    (L : ℕ → ℕ) (hL : ∀ n, L n = Nat.log 2 (c n).evaluatorLen + 1)
    (hT₁ : ∀ n, T₁ n {1} = evaluatorSim Gs Φ S n (c n))
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (hH_len : ∀ n d, d ∈ (ProbComp.eval (setup n)).support →
      ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n))
    (n : ℕ) (hn : 0 < n) :
    Game.advantage
        ((kdfDDHProbFamily Gs F H c).realGame (fun m => ProbComp.eval (setup m)) {1} Z n)
        ((kdfDDHProbFamily Gs F H c).idealGame (fun m => ProbComp.eval (setup m)) {1}
          (kdfDDHProbSim F H c T₁ Sm S₂ {1}) Z n) ≤
      prvSimAdvantage Gs Φ n (S n) (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z n) +
        (2 ^ L n : ℝ≥0) *
          (Game.advantage
              (F.kdfIdealGame (fun m => ProbComp.eval (setup m)) msgLen
                (kdfTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen) n)
              (F.kdfRealGame (fun m => ProbComp.eval (setup m)) H
                (kdfTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen) n) +
            (Game.advantage
                (F.ddhRealGame (fun m => ProbComp.eval (setup m))
                  (ddhTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen) n)
                (F.ddhRandomGame (fun m => ProbComp.eval (setup m))
                  (ddhTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen) n) +
              18 / 2 ^ n)) := by
  let Hn : F.Desc × List Bool → List Bool := fun p =>
    (H p ++ List.replicate (msgLen n) false).take (msgLen n)
  let Smn : (k : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J := fun k d J =>
    if h : J = {1} then
      h ▸ maskedOTReceiverSim (F.kdfMask Hn d) (F.kdfPadsProb k d) (BitString.sampleList (msgLen k))
    else Sm k d J
  let Zn := truncEnv F Hn c Z
  have heqSup : ∀ d ∈ (ProbComp.eval (setup n)).support,
      ∀ r : F.Carrier d, Hn (d, F.encode d r) = H (d, F.encode d r) := fun d hd r =>
    hn_eq_on_support H (msgLen n) d (hH_len n d hd) r
  have hmaskSup : ∀ d ∈ (ProbComp.eval (setup n)).support, F.kdfMask Hn d = F.kdfMask H d :=
    fun d hd => hn_kdfMask_eq H Hn d (heqSup d hd)
  have hSmSup : ∀ d ∈ (ProbComp.eval (setup n)).support, Smn n d = Sm n d := by
    intro d hd
    funext J
    by_cases hJ : J = {1}
    · subst hJ
      simpa only [Smn, dite_eq_left, hmaskSup d hd] using (hSm n d).symm
    · exact dite_eq_right hJ
  have hFamEq := kdfDDHProbFamily_hn_eq F setup H Hn c T₁ Sm Smn S₂ Z n hmaskSup hSmSup
  have hPrvEq := kdfDDHProbEnvToPrvSim_hn_eq F setup H Hn c Φ S Sm Smn S₂ Z n hmaskSup hSmSup
  have hGamEq := kdf_ddh_games_hn_eq F setup H Hn msgLen c Sm Smn S₂ Z L n heqSup hSmSup
  have hWordEq := eval_kdfDDHDrawnTransferWord_games_eq F setup H msgLen c Sm S₂ Z W L hWeq
    hSm hS₂ hH_len hlabel n
  have hBound := advantage_idealGame_realGame_kdfDDHProbFamily_evaluator_le_mul hproj hcorrect F
    setup Hn msgLen c Φ S T₁ Smn S₂ Zn L hn (hT₁ n)
    (fun d => dite_eq_left rfl) (fun d => hS₂ n d)
    (fun d r => by
      simp only [Hn, List.length_take, List.length_append, List.length_replicate]
      omega)
    (hlabel n) (hL n ▸ evaluatorLen_le_two_pow_log_succ (c n).evaluatorLen)
  rw [Game.advantage_comm, ← hFamEq.1, ← hFamEq.2]
  refine hBound.trans (le_of_eq ?_)
  simp only [Zn, hPrvEq, hGamEq.1, hGamEq.2.1, hGamEq.2.2.1, hGamEq.2.2.2,
    hWordEq.1, hWordEq.2.1, hWordEq.2.2.1, hWordEq.2.2.2]

/-- **Main asymptotic evaluator security theorem (`PlainDDHOT`)**: given an efficient garbling
scheme `Gs` with projective encoding and correctness, a prime-order group family `F` (with group
descriptions sampled from `setup n`), and an evaluator simulator family
`kdfDDHProbSim F H c T₁ Sm S₂ {1}`, every uniform strict PPT environment `Z` has negligible
distinguishing advantage between the real and ideal games of `kdfDDHProbFamily Gs F H c`, assuming
universal simulation privacy of `Gs`, `F.SecureKDF` for `H`, and `F.DDH`. -/
theorem negligible_advantage_kdfDDHProbFamily_evaluator {Fn Λ : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool}
    (heff : Gs.IsEfficient encFn) (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (T₁ : (n : ℕ) → (I : Finset (Fin 2)) →
      CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1})
    (hT₁ : ∀ n, T₁ n {1} = evaluatorSim Gs Φ S n (c n))
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hH_ppt : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hH_len : ∀ n d, d ∈ (ProbComp.eval (setup n)).support →
      ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hmsg : ComputableInPolyTime msgLen encUnary encUnary)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n))
    (hsamp : IsPPTOn encUnary F.encDesc setup)
    (hprv : ∀ (σ : Type) (encσ : σ ↪ List Bool) (B : ℕ → PrvSimAdversary Fn σ),
      TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encPrvView) encBool encσ B →
        Negligible fun n => prvSimAdvantage Gs Φ n (S n) (B n))
    (hkdf : F.SecureKDF (fun n => ProbComp.eval (setup n)) H msgLen)
    (hddh : F.DDH (fun n => ProbComp.eval (setup n)))
    (hZ : Z.IsPPT (kdfDDHProbEncoding Gs F H c)) :
    Negligible fun n => Game.advantage
      ((kdfDDHProbFamily Gs F H c).realGame (fun m => ProbComp.eval (setup m)) {1} Z n)
      ((kdfDDHProbFamily Gs F H c).idealGame (fun m => ProbComp.eval (setup m)) {1}
        (kdfDDHProbSim F H c T₁ Sm S₂ {1}) Z n) := by
  let E := kdfDDHProbEncoding Gs F H c
  obtain ⟨W, hW, hWeq⟩ := hZ.guess.exists_bool_factor (encGuessInput_apply (I := {1}) E)
  let L : ℕ → ℕ := fun n => Nat.log 2 (c n).evaluatorLen + 1
  have hL_ppt : ComputableInPolyTime L encUnary encUnary := by
    have := encParams_evaluatorLen_polyTime hc heff.inLen
    dsimp only [L]; fun_prop
  have hEWord := isPPTOn_kdfDDHDrawnTransferWord F heff.inLen heff.coins heff.gb hc hH_ppt
    hL_ppt hZ
  have hPrvNeg : Negligible fun n => prvSimAdvantage Gs Φ n (S n)
      (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z n) := by
    simpa only [← prvSimAdvantage_kdfDDHProbEnvToPrvSimWord_eq] using
      hprv _ (encKdfDDHPrvSimState F) _ (isPPT_kdfDDHProbEnvToPrvSimWord F heff.inLen heff.ev
        hc hH_ppt hmsg hsamp hZ hSm hS₂)
  have hKdfNeg : Negligible fun n => Game.advantage
      (F.kdfIdealGame (fun m => ProbComp.eval (setup m)) msgLen
        (kdfTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen) n)
      (F.kdfRealGame (fun m => ProbComp.eval (setup m)) H
        (kdfTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen) n) := by
    simpa only [Game.advantage_comm] using
      hkdf _ (isPPT_kdfTransferOfWord hEWord heff hH_ppt hmsg hW)
  have hDdhNeg : Negligible fun n => Game.advantage
      (F.ddhRealGame (fun m => ProbComp.eval (setup m))
        (ddhTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen) n)
      (F.ddhRandomGame (fun m => ProbComp.eval (setup m))
        (ddhTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen) n) :=
    hddh _ (isPPT_ddhTransferOfWord hEWord heff hH_ppt hmsg hW)
  have hTailNeg : Negligible fun n => (2 ^ L n : ℝ≥0) *
      (Game.advantage
          (F.kdfIdealGame (fun m => ProbComp.eval (setup m)) msgLen
            (kdfTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen) n)
          (F.kdfRealGame (fun m => ProbComp.eval (setup m)) H
            (kdfTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen) n) +
        (Game.advantage
            (F.ddhRealGame (fun m => ProbComp.eval (setup m))
              (ddhTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen) n)
            (F.ddhRandomGame (fun m => ProbComp.eval (setup m))
              (ddhTransferOfWord Gs F H (kdfDDHDrawnTransferWord Gs F H c Z L) W msgLen) n) +
          18 / 2 ^ n)) := by
    simpa only [L, Pi.add_apply, Nat.cast_pow, Nat.cast_ofNat] using
      (hKdfNeg.add (hDdhNeg.add (negligible_const_div_two_pow 18))).polynomiallyBounded_mul
        (polynomiallyBounded_two_pow_log_succ heff hc)
  refine negligible_of_eventually_le (hPrvNeg.add hTailNeg) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  exact advantage_kdfDDHProbFamily_evaluator_bound_n hproj hcorrect F setup H msgLen c Φ S T₁ Sm
    S₂ Z W hWeq L (fun _ => rfl) hT₁ hSm hS₂ hH_len hlabel n hn

private noncomputable def evalSimT1 {Fn Λ : Type} (Gs : Scheme Fn) (Φ : SideInfo Fn Λ)
    (S : ℕ → PrvSimulator Λ) (c : ℕ → Params Gs) (n : ℕ) (I : Finset (Fin 2)) :
    CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I :=
  if h : I = {1} then h ▸ evaluatorSim Gs Φ S n (c n)
  else fun x _ => pure fun i =>
    ⟨x i, Fin.cases (motive := Coins) [] (fun _ => ()) i.val,
      (fun _ => ⟨[], [], []⟩, fun k _ => match k with | 0 => () | 1 => fun _ => [],
        fun _ => [], ())⟩

private noncomputable def evalSimSm (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) (J : Finset (Fin 2)) :
    CoalitionSimulator (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J :=
  if h : J = {1} then
    h ▸ maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d) (BitString.sampleList (msgLen n))
  else fun x _ => pure fun i =>
    ⟨x i, Fin.cases (motive := MaskedOTCoins (F.Carrier d)) (0, 0) (fun _ => ()) i.val,
      (fun k _ => match k with | 0 => () | 1 => (0 : F.Carrier d), fun _ => ([], []), ())⟩

private noncomputable def evalSimS2 (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (J : Finset (Fin 2)) :
    CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J :=
  if h : J = {1} then h ▸ F.ddhOTReceiverSimProb n d
  else fun x _ => pure fun i =>
    ⟨x i, Fin.cases (motive := DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      ⟨[], [], [], [], []⟩ (fun _ => []) i.val,
      (fun _ => (0 : F.Carrier d), fun _ => ((0 : F.Carrier d), (0 : F.Carrier d)),
        fun _ => (((0 : F.Carrier d), (0 : F.Carrier d)), ((0 : F.Carrier d), (0 : F.Carrier d))),
        ())⟩

/-- Corrupted-evaluator step for plain-model semi-honest security of Yao's protocol under the
novel `Scheme.PrvSimSecureUniversal` assumption (#6045, criterion 2; cf. [LindellPinkas2009],
Theorem 7, Case 2). When `Gs` is an efficient, projective, correct garbling scheme satisfying
`Scheme.PrvSimSecureUniversal`, `setup` is a PPT group parameter sampler, `H` is polynomial-time
and produces `msgLen n`-bit keys on `setup n`'s support, `F.SecureKDF` holds for
`(setup, H, msgLen)`, `F.DDH` holds for `setup`, `c` is uniform PPT, and
`Gs.HasTokenLength n (c n).fn (msgLen n)` holds for all `n`, then `Yao.kdfDDHProbFamily Gs F H c`
satisfies `ProtocolFamily.SemiHonestSecure` at coalition `{1}` for `Yao.kdfDDHProbEncoding`. -/
theorem kdfDDHProbFamily_semiHonestSecure_evaluator_of_prvSimSecureUniversal
    {Fn Λ : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool}
    (heff : Gs.IsEfficient encFn) (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (Φ : SideInfo Fn Λ)
    (hprv : Gs.PrvSimSecureUniversal Φ encFn encΛ)
    (hΦ : ComputableInPolyTime Φ.phi encFn encΛ)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hH_ppt : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hH_len : ∀ n d, d ∈ (ProbComp.eval (setup n)).support →
      ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hmsg : ComputableInPolyTime msgLen encUnary encUnary)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n))
    (hsamp : IsPPTOn encUnary F.encDesc setup)
    (hkdf : F.SecureKDF (fun n => ProbComp.eval (setup n)) H msgLen)
    (hddh : F.DDH (fun n => ProbComp.eval (setup n))) :
    (kdfDDHProbFamily Gs F H c).SemiHonestSecure (fun n => ProbComp.eval (setup n)) {1}
      (kdfDDHProbEncoding Gs F H c) := by
  obtain ⟨S, hS, hsec⟩ := hprv
  let T₁ := evalSimT1 Gs Φ S c
  let Sm := evalSimSm F H msgLen
  let S₂ := evalSimS2 F
  have hT₁ : ∀ n, T₁ n {1} = evaluatorSim Gs Φ S n (c n) := fun n => dite_eq_left rfl
  have hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)) := fun n d => dite_eq_left rfl
  have hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d := fun n d => dite_eq_left rfl
  refine ⟨kdfDDHProbSim F H c T₁ Sm S₂ {1},
    isPPT_kdfDDHProbSim_evaluator F T₁ Sm S₂ hT₁ hSm hS₂ heff.inLen hΦ hc hH_ppt hmsg hS,
    fun Z hZ => negligible_advantage_kdfDDHProbFamily_evaluator heff hproj
      hcorrect F setup H msgLen c Φ S T₁ Sm S₂ Z hT₁ hSm hS₂ hc hH_ppt hH_len hmsg hlabel
      hsamp hsec hkdf hddh hZ⟩

end Cslib.Crypto.Protocols.MPC.Yao
