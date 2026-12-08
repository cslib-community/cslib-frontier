/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Cascade.ChildRouting
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.Memoize
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Single-key challenge program for cascade child channels

A client uses natural-number channels in order of first visit. The program draws a challenge
index using fair bits and rejects indices outside the channel budget. It memoizes random replies
on earlier channels, forwards the selected channel to a single external word oracle, and uses
independent private keys for later channels. Inputs are read as fixed-width blocks and replies
are capped at the state width.

## Main definitions

* `Cslib.Crypto.CascadeChildChallengeState`: first-use cursor and lazy answer cache.
* `Cslib.Crypto.cascadeChildChallengeHandler`: one simulated child query.
* `Cslib.Crypto.cascadeChildChallengeAtProgram`: simulate the client at a fixed index and key word.
* `Cslib.Crypto.cascadeChildChallengeWithIndex`: draw keys and simulate at a specified index.
* `Cslib.Crypto.cascadeChildChallengeProgram`: sample the challenge index and private keys,
  then simulate the client.

## Main results

* `Cslib.Crypto.isQueryBounded_cascadeChildChallengeProgram`: the simulation preserves
  the client's external query bound.
* `Cslib.Crypto.isOraclePPTOn_cascadeChildChallengeProgram`: strict oracle PPT for the
  sampled simulation given a strict certificate for its encoded client.

## References

* [BonehShoup2023], v0.6, Section 4.6.1 (printed pp. 152–154) and Section 6.4.2
  (printed pp. 229–230), for the adjacent-hybrid step.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-- State of the single-key simulation. The cursor counts channels already assigned, and
only channels before the challenge need an answer cache. -/
structure CascadeChildChallengeState where
  /-- Number of child channels assigned in first-use order. -/
  assigned : ℕ
  /-- Sampled ideal answers, keyed by channel number and normalized block. -/
  idealAnswers : List ((ℕ × List Bool) × List Bool)

/-- Answer a request for an already assigned channel or the next unused channel, below
`count`. Earlier channels have independent lazy random functions, `selected` calls the
external oracle, and later channels use separate `n`-bit rows of `keys`. -/
@[expose]
noncomputable def cascadeChildChallengeHandler
    (family : List Bool → List Bool → List Bool) (width n count selected : ℕ)
    (keys : List Bool) (request : ℕ × List Bool) (state : CascadeChildChallengeState) :
    WordOracleComp Unit (List Bool × CascadeChildChallengeState) :=
  if request.1 < count ∧ request.1 ≤ state.assigned then
    let block := BitString.listRow width 0 request.2
    let next := { state with assigned := max state.assigned (request.1 + 1) }
    if request.1 < selected then do
      let (reply, cache) ← ProbOracleComp.sample
        (memoize (fun _ => BitString.sampleList n) (request.1, block) state.idealAnswers)
      return (reply, { next with idealAnswers := cache })
    else if request.1 = selected then do
      let reply ← ProbOracleComp.query ((), block)
      return (reply.take n, next)
    else pure ((family (BitString.listRow n request.1 keys) block).take n, next)
  else pure ([], state)

/-- Framed unary cursor followed by the memoization cache. -/
private enc_structure encChallengeState : CascadeChildChallengeState where
  assigned : (encUnary), idealAnswers : (encMemoCache encCascadeChildRequest encBits)

private structure ChallengeParameters where
  width : ℕ
  security : ℕ
  count : ℕ
  selected : ℕ
  keys : List Bool

/-- Framed unary block width, security parameter and channel count, then a framed binary
challenge index and the private key word. -/
private enc_structure encChallengeParameters : ChallengeParameters where
  width : (encUnary), security : (encUnary), count : (encUnary), selected : (encNat),
  keys : (encBits)

/-- Input bundle for one cascade child challenge handler call. -/
private structure ChallengeCall where
  /-- Fixed challenge parameters `(width, security, count, selected, keys)`. -/
  params : ChallengeParameters
  /-- Incoming child request `(channel, block)`. -/
  request : ℕ × List Bool
  /-- Current challenge oracle state. -/
  state : CascadeChildChallengeState

/-- Encoding of `ChallengeCall`, encoding `(params, request, state)` in field order as
`encProd encChallengeParameters (encProd encCascadeChildRequest encChallengeState)`. -/
private enc_structure encChallengeCall : ChallengeCall where
  params : encChallengeParameters,
  request : encCascadeChildRequest,
  state : encChallengeState

private theorem isOraclePPTOn_challengeHandler {family : List Bool → List Bool → List Bool}
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsOraclePPTOn encChallengeCall (encProd encBits encChallengeState)
      (fun x : ChallengeCall => cascadeChildChallengeHandler family x.params.width x.params.security
        x.params.count x.params.selected x.params.keys x.request x.state) := by
  have hchannelBin : ComputableInPolyTime (fun x : ChallengeCall => x.request.1)
      encChallengeCall encNat := ComputableInPolyTime.unary_to_binary.comp (by polytime)
  simp only [cascadeChildChallengeHandler]
  refine IsOraclePPTOn.ite (by polytime) ?_
    (ComputableInPolyTime.isPPTOn (by polytime)).isOraclePPTOn
  refine IsOraclePPTOn.ite (hchannelBin.binary_lt' (by polytime)) ?_ ?_
  · have hsample := IsPPTOn.memoize (input := encChallengeCall)
      (keyEncoding := encCascadeChildRequest)
      (compute := fun (x : ChallengeCall) (_ : ℕ × List Bool) =>
        BitString.sampleList x.params.security)
      (query := fun x => (x.request.1, BitString.listRow x.params.width 0 x.request.2))
      (cache := fun x => x.state.idealAnswers)
      (ComputableInPolyTime.sampleList (by polytime)) (by polytime) (by polytime)
    simpa only [ProbOracleComp.sample_map, bind_pure_comp] using
      (hsample.isOraclePPTOn (Operation := Unit)).map_with
        (f := fun x out =>
          (out.1, CascadeChildChallengeState.mk (max x.state.assigned (x.request.1 + 1)) out.2))
        (by polytime)
  · refine IsOraclePPTOn.ite (hchannelBin.decide_eq' (by polytime)) ?_ ?_
    · simpa only [bind_pure_comp, Functor.map_map, Function.comp_def] using
        (IsOraclePPTOn.query_take (input := encChallengeCall) ()
          (request := fun x : ChallengeCall => BitString.listRow x.params.width 0 x.request.2)
          (limit := fun x => x.params.security) (by polytime) (by polytime)).map_with
          (f := fun (x : ChallengeCall) reply =>
            (reply, { x.state with assigned := max x.state.assigned (x.request.1 + 1) }))
          (by polytime)
    · exact (ComputableInPolyTime.isPPTOn (by polytime)).isOraclePPTOn

private theorem challengeHandler_bounds (family : List Bool → List Bool → List Bool)
    (width n count selected : ℕ) (keys : List Bool) (request : ℕ × List Bool)
    (state : CascadeChildChallengeState) (result : List Bool × CascadeChildChallengeState)
    (hwidth : ∀ entry ∈ state.idealAnswers, entry.2.length ≤ n)
    (hresult : result ∈ OracleComp.support
      (cascadeChildChallengeHandler family width n count selected keys request state)) :
    (∀ entry ∈ result.2.idealAnswers, entry.2.length ≤ n) ∧ result.1.length ≤ n ∧
      (encChallengeState result.2).length ≤ (encChallengeState state).length +
        (4 * (2 * count + 1 + width) + 2 * n + 5) := by
  unfold cascadeChildChallengeHandler at hresult
  split at hresult
  · rename_i hallowed
    have hcursor : max state.assigned (request.1 + 1) ≤ state.assigned + 1 := by
      have := hallowed.2
      omega
    have hchannel := hallowed.1
    split at hresult
    · obtain ⟨⟨reply, cache⟩, hcache, hreply⟩ := OracleComp.mem_supportWith_bind_iff.mp hresult
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hreply
      change (reply, cache) ∈ OracleComp.support (ProbOracleComp.sample (spec :=
        fun _ : Unit × List Bool => List Bool)
          (memoize (fun _ => BitString.sampleList n)
            (request.1, BitString.listRow width 0 request.2) state.idealAnswers)) at hcache
      rw [ProbOracleComp.support_sample, ProbComp.eval_memoize] at hcache
      simp only [BitString.eval_sampleList] at hcache
      obtain ⟨hreply, hwidth', hgrowth⟩ := memoize_call_size_le encCascadeChildRequest encBits
        (fun _ => BitString.uniformList n) (request.1, BitString.listRow width 0 request.2)
        state.idealAnswers n (by simpa only [encBits_apply] using hwidth)
        (fun word hw => by simpa only [encBits_apply] using
          (BitString.length_of_mem_support_uniformList hw).le) (reply, cache) hcache
      refine ⟨hwidth', hreply, ?_⟩
      enc_len [encChallengeState_apply, encCascadeChildRequest, BitString.length_listRow]
        at hgrowth ⊢
    · split at hresult
      · obtain ⟨reply, _, hreply⟩ := OracleComp.mem_supportWith_bind_iff.mp hresult
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hreply
        refine ⟨hwidth, List.length_take_le _ _, ?_⟩
        enc_len [encChallengeState_apply]
      · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hresult
        refine ⟨hwidth, List.length_take_le _ _, ?_⟩
        enc_len [encChallengeState_apply]
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hresult
    exact ⟨hwidth, Nat.zero_le _, Nat.le_add_right _ _⟩

/-- Run the simulated child oracle from an empty state with a fixed challenge channel and
key word. The sampled wrapper rejects out-of-range channels before calling this program. -/
@[expose]
noncomputable def cascadeChildChallengeAtProgram
    (family : List Bool → List Bool → List Bool) (width n count selected : ℕ)
    (keys : List Bool) (program : WordOracleComp ℕ Bool) : WordOracleComp Unit Bool :=
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (cascadeChildChallengeHandler family width n count selected keys))
    program).run ⟨0, []⟩

private def decodeChildRequest (word : List Bool) : ℕ × List Bool :=
  ((undelimit word).length, dropDelimited word)

private theorem decodeChildRequest_encode (request : ℕ × List Bool) :
    decodeChildRequest (encCascadeChildRequest request) = request := by
  rcases request with ⟨channel, block⟩
  simp only [decodeChildRequest, encCascadeChildRequest, undelimit_encProd,
    dropDelimited_encProd_encBits, encUnary_apply, List.length_replicate]

private def forwardChildRequest (request : ℕ × List Bool) : WordOracleComp Unit (List Bool) :=
  ProbOracleComp.query ((), encCascadeChildRequest request)

private theorem isOraclePPTOn_challengeAt {α : Type} {input : α ↪ List Bool}
    {program : α → WordOracleComp ℕ Bool} {family : List Bool → List Bool → List Bool}
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hprogram : IsOraclePPTOn input encBool
      (fun a => ProbOracleComp.simulate forwardChildRequest (program a))) :
    IsOraclePPTOn (encProd input encChallengeParameters) encBool (fun x : α × ChallengeParameters =>
      cascadeChildChallengeAtProgram family x.2.width x.2.security x.2.count
        x.2.selected x.2.keys (program x.1)) := by
  let encCaller := encProd input encChallengeParameters
  let encCall := encHandlerCall encCaller (encFinEnum Unit) encChallengeState
  let handler (x : α × ChallengeParameters) (request : Unit × List Bool) state :=
    cascadeChildChallengeHandler family x.2.width x.2.security x.2.count x.2.selected
      x.2.keys (decodeChildRequest request.2) state
  have hhandler : IsOraclePPTOn encCall (encProd encBits encChallengeState)
      (fun x => handler x.1 x.2.1 x.2.2) :=
    (isOraclePPTOn_challengeHandler hEval).preprocess (input := encCall)
      (prepare := fun x => ⟨x.1.2, decodeChildRequest x.2.1.2, x.2.2⟩)
      (by polytime [decodeChildRequest])
  have hrun := hprogram.run_interpret_preprocess_open
    (operationEncoding := encFinEnum Unit) (stateEncoding := encChallengeState)
    (handler := handler) (prepare := Prod.fst) (initial := fun _ => ⟨0, []⟩)
    (resources := fun x _ => 4 * (2 * x.2.count + 1 + x.2.width) + 2 * x.2.security + 5)
    (by polytime) hhandler (.const _)
    (fun x state => ∀ entry ∈ state.idealAnswers, entry.2.length ≤ x.2.security)
    (fun _ => by simp) (by polytime) (fun x request state hcache result hresult => by
      obtain ⟨hcache', hreply, hgrowth⟩ := challengeHandler_bounds family x.2.width x.2.security
        x.2.count x.2.selected x.2.keys (decodeChildRequest request.2) state result hcache hresult
      exact ⟨hcache', by omega, hgrowth⟩)
  refine (hrun.map (f := Prod.fst) (by polytime)).congr ?_
  intro x State oracle state
  unfold cascadeChildChallengeAtProgram
  rw [ProbOracleComp.interpret_simulate]
  simp only [forwardChildRequest, ProbOracleComp.interpret_query, decodeChildRequest_encode,
    handler]

/-- Draw the private keys and simulate the client at the specified challenge index. -/
@[expose]
noncomputable def cascadeChildChallengeWithIndex
    (family : List Bool → List Bool → List Bool) (width n count selected : ℕ)
    (program : WordOracleComp ℕ Bool) : WordOracleComp Unit Bool := do
  let keys ← ProbOracleComp.sample (BitString.sampleList (count * n))
  cascadeChildChallengeAtProgram family width n count selected keys program

/-- A child challenge at a computed binary index is strict oracle PPT. The caller supplies
the certificate for the client on the single word port. -/
theorem isOraclePPTOn_cascadeChildChallengeWithIndex {α : Type} {input : α ↪ List Bool}
    {program : α → WordOracleComp ℕ Bool} {family : List Bool → List Bool → List Bool}
    {width n count selected : α → ℕ}
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hprogram : IsOraclePPTOn input encBool (fun a => ProbOracleComp.simulate
      (fun request => ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), encCascadeChildRequest request)) (program a)))
    (hwidth : ComputableInPolyTime width input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hcount : ComputableInPolyTime count input encUnary)
    (hselected : ComputableInPolyTime selected input encNat) :
    IsOraclePPTOn input encBool
      (fun a => cascadeChildChallengeWithIndex family (width a) (n a) (count a)
        (selected a) (program a)) := by
  exact ((ComputableInPolyTime.sampleList (count := fun a => count a * n a)
    (by polytime)).isOraclePPTOn (Operation := Unit)).bind_with
    ((isOraclePPTOn_challengeAt hEval hprogram).preprocess (input := encProd input encBits)
      (prepare := fun p : α × List Bool => (p.1, ⟨width p.1, n p.1, count p.1, selected p.1, p.2⟩))
      (by polytime))

/-- Sample a challenge index from `indexBits` fair bits. If it is in range, draw one private
`n`-bit key per channel and run the client with the simulated child oracle. An out-of-range
index returns `false` before the client runs. -/
@[expose]
noncomputable def cascadeChildChallengeProgram
    (family : List Bool → List Bool → List Bool) (width n count indexBits : ℕ)
    (program : WordOracleComp ℕ Bool) : WordOracleComp Unit Bool := do
  let selected ← ProbOracleComp.sample (ProbComp.sampleBinaryNat indexBits)
  if selected < count then cascadeChildChallengeWithIndex family width n count selected program
  else pure false

/-- The sampled challenge simulation is strict oracle PPT for a client certified on the single
word port. The channel budget, block width and number of fair bits are unary computations, while
the sampled index stays binary even on the rejection branch. -/
theorem isOraclePPTOn_cascadeChildChallengeProgram {α : Type} {input : α ↪ List Bool}
    {program : α → WordOracleComp ℕ Bool} {family : List Bool → List Bool → List Bool}
    {width n count indexBits : α → ℕ}
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hprogram : IsOraclePPTOn input encBool (fun a => ProbOracleComp.simulate
      (fun request => ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), encCascadeChildRequest request)) (program a)))
    (hwidth : ComputableInPolyTime width input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hcount : ComputableInPolyTime count input encUnary)
    (hbits : ComputableInPolyTime indexBits input encUnary) :
    IsOraclePPTOn input encBool (fun a =>
      cascadeChildChallengeProgram family (width a) (n a) (count a) (indexBits a) (program a)) := by
  unfold cascadeChildChallengeProgram
  exact ((hbits.sampleBinaryNat).isOraclePPTOn (Operation := Unit)).bind_with (IsOraclePPTOn.ite
    (ComputableInPolyTime.binary_lt' (by polytime)
      (ComputableInPolyTime.unary_to_binary.comp (by polytime)))
    (isOraclePPTOn_cascadeChildChallengeWithIndex hEval
      (hprogram.preprocess (input := encProd input encNat) (prepare := Prod.fst) (by polytime))
      (width := fun p => width p.1) (n := fun p => n p.1) (count := fun p => count p.1)
      (selected := Prod.snd) (by polytime) (by polytime) (by polytime) (by polytime))
    ((ComputableInPolyTime.const false).isPPTOn.isOraclePPTOn))

private theorem isQueryBounded_cascadeChildChallengeHandler
    (family : List Bool → List Bool → List Bool) (width n count selected : ℕ)
    (keys : List Bool) (request : ℕ × List Bool) (state : CascadeChildChallengeState) :
    ProbOracleComp.IsQueryBounded
      (cascadeChildChallengeHandler family width n count selected keys request state) 1 := by
  unfold cascadeChildChallengeHandler
  split
  · dsimp only
    split
    · exact ((ProbOracleComp.IsQueryBounded.sample _).bind fun _ => .pure _ 0).mono (by decide)
    · split
      · exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
      · exact .pure _ 1
  · exact .pure _ 1

/-- The fixed-index simulation forwards at most one external query per client query. -/
theorem isQueryBounded_cascadeChildChallengeWithIndex
    (family : List Bool → List Bool → List Bool) (width n count selected : ℕ)
    {program : WordOracleComp ℕ Bool} {budget : ℕ}
    (hbudget : program.IsQueryBounded budget) :
    (cascadeChildChallengeWithIndex family width n count selected program).IsQueryBounded
      budget := by
  unfold cascadeChildChallengeWithIndex
  refine ((ProbOracleComp.IsQueryBounded.sample _).bind (m := budget) fun keys => ?_).mono
    (by simp)
  unfold cascadeChildChallengeAtProgram
  apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
  exact ProbOracleComp.IsCostBounded.run_interpret
    (isQueryBounded_cascadeChildChallengeHandler family width n count selected keys) hbudget _

/-- Local key and answer sampling consumes no external queries. The challenge channel forwards
at most one external query per client query. -/
theorem isQueryBounded_cascadeChildChallengeProgram
    (family : List Bool → List Bool → List Bool) (width n count indexBits : ℕ)
    {program : WordOracleComp ℕ Bool} {budget : ℕ}
    (hbudget : program.IsQueryBounded budget) :
    ProbOracleComp.IsQueryBounded
      (cascadeChildChallengeProgram family width n count indexBits program) budget := by
  unfold cascadeChildChallengeProgram
  refine ((ProbOracleComp.IsQueryBounded.sample _).bind (m := budget) fun selected => ?_).mono
    (by simp)
  split
  · exact isQueryBounded_cascadeChildChallengeWithIndex family width n count selected hbudget
  · exact .pure _ budget

end Cslib.Crypto
