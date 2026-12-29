/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Functionality
public import CslibFrontier.Languages.Probabilistic.BitString.UniformBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Ideal Randomized Multi-Round Reactive SFE: Semantics, State Codec, and Transition Bounds

Original library construction (no cited external theorem; historical background `#1212`, `#5285`,
and `#10521`) defining the stateful randomized multi-round reactive ideal functionality
`fReactiveRandSFE`, its binary state encoding (`encRandBaseState`, `encReactiveRandSFEState`),
polynomial-time / strict-PPT transition lemmas for party inputs and backdoors, and additive encoded
state-growth bounds consumed by `ReactiveSFE.Randomized.Functionality`.

At security parameter `κ`, `cfg : ReactiveSFEParams` and `wRand : ℕ → ℕ` fix `R := cfg.maxRounds κ`
rounds, hidden state width `cfg.wState κ` (initialized to `0^{wState κ}`), per-party input width
`cfg.wIn κ`, per-round random-tape width `wRand κ`, and per-party output width `cfg.wOut κ`. In
round `r < R`, once all `n` parties have submitted inputs `x_{r,0}, …, x_{r,n-1}`, the ideal
functionality draws a fresh uniform `wRand κ`-bit tape `tape_r` (`BitString.uniformBits`) and
evaluates `F (κ, st_r ‖ x_{r,0} ‖ ⋯ ‖ x_{r,n-1} ‖ tape_r)`, keeping the first `wState κ` bits as
`st_{r+1}` and releasing bits `[wState κ + i * wOut κ, wState κ + (i + 1) * wOut κ)` to party `i`
upon backdoor delivery (padded with `false` past the end of `F`'s output).

## Functionality box (textbook style)

```
+------------------------------------------------------------------------------+
| Functionality fReactiveRandSFE (n, cfg, wRand, F)                            |
| Parameters: n parties, cfg = (maxRounds, wState, wIn, wOut), wRand, F        |
+------------------------------------------------------------------------------+
| State: base : ReactiveSFEState n (inputs, delivered, aborted, canAbort),     |
|        tapes : List (List Bool) initialized to maxRounds κ copies of         |
|                0^{wRand κ} (placeholder slots overwritten in place).         |
|                                                                              |
| On (input r val) from party i:                                               |
|   If r < maxRounds κ, |val| = wIn κ, and (r, i) has not yet been recorded:   |
|     prepend ((r, i), val) to base.inputs; if all n parties have now          |
|     submitted round r, sample t ← {0,1}^{|tapes[r]|} and set tapes[r] := t.  |
|   Return none.                                                               |
|                                                                              |
| On (query r) from party i:                                                   |
|   If r < maxRounds κ, (r, i) ∈ delivered, and prefixSubmitted r:             |
|     return some (output (reactiveRandEvalAt … r i)) using tapes[0..r];       |
|   else behave identically to fReactiveSFE (aborted / none).                  |
|                                                                              |
| On backdoor q: delegate to base.onBackdoor cfg q (tapes unchanged/unleaked). |
+------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Main definitions

* `Cslib.Crypto.Protocols.UC.reactiveRandNextState`,
  `Cslib.Crypto.Protocols.UC.reactiveRandStateAt`,
  `Cslib.Crypto.Protocols.UC.reactiveRandEvalAt`: single-step hidden-state transition, iterated
  hidden state, and per-party round output on per-round random tapes.
* `Cslib.Crypto.Protocols.UC.ReactiveSFEState.roundSubmitted`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandSFEState`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandSFEState.onInput`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandSFEState.onBackdoor`,
  `Cslib.Crypto.Protocols.UC.fReactiveRandSFE`: randomized reactive ideal state, transitions, and
  functionality.
* `Cslib.Crypto.Protocols.UC.encRandBaseState`,
  `Cslib.Crypto.Protocols.UC.encReactiveRandSFEState`,
  `Cslib.Crypto.Protocols.UC.reactiveRandSFEStateDecoder`: binary word codec for
  `ReactiveRandSFEState (m + 1)`.

## Main results

* `Cslib.Crypto.Protocols.UC.comp_reactiveRandEvalAt`,
  `Cslib.Crypto.Protocols.UC.isPPTOn_reactiveRandOnInput_query`,
  `Cslib.Crypto.Protocols.UC.isPPTOn_reactiveRandOnInput_submit`,
  `Cslib.Crypto.Protocols.UC.comp_reactiveRandOnBackdoor`: strict-PPT / polynomial-time transition
  certificates for party polls, party submissions, and backdoor activations.
* `Cslib.Crypto.Protocols.UC.length_reactiveRandOnInput_le`,
  `Cslib.Crypto.Protocols.UC.length_reactiveRandOnBackdoor_le`: additive encoded state-length
  growth bounds for `fReactiveRandSFE` (with zero growth on in-place tape overwrite).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Randomized reactive transition semantics and ideal functionality -/

/-- Next `wState`-bit hidden state of one randomized transition step `F` on
`st ‖ x₀ ‖ ⋯ ‖ xₙ₋₁ ‖ tape`, padded with `false` past the end of `F`'s output. -/
@[expose] def reactiveRandNextState {n : ℕ} (wState : ℕ) (F : List Bool → List Bool)
    (st : List Bool) (x : Fin n → List Bool) (tape : List Bool) : List Bool :=
  let raw := F (st ++ (List.ofFn x).flatten ++ tape)
  List.ofFn fun j : Fin wState => raw.getD j.val false

/-- Hidden state entering round `r` under randomized transition `F`, starting from
`List.replicate wState false` at round `0` and folding per-round inputs `xs` and tapes `ts`. -/
@[expose] def reactiveRandStateAt {n : ℕ} (wState : ℕ) (F : List Bool → List Bool)
    (xs : ℕ → Fin n → List Bool) (ts : ℕ → List Bool) : ℕ → List Bool
  | 0 => List.replicate wState false
  | r + 1 =>
    reactiveRandNextState wState F (reactiveRandStateAt wState F xs ts r) (xs r) (ts r)

/-- Party `i`'s `wOut`-bit output in round `r` under randomized transition `F`, input schedule `xs`,
and per-round random tapes `ts`, taking bits `wState + i * wOut + j` (`j < wOut`) of
`F (st_r ‖ xs r 0 ‖ ⋯ ‖ xs r (n - 1) ‖ ts r)`, padded with `false` past the end of `F`'s output. -/
@[expose] def reactiveRandEvalAt {n : ℕ} (wState wOut : ℕ) (F : List Bool → List Bool)
    (xs : ℕ → Fin n → List Bool) (ts : ℕ → List Bool) (r : ℕ) (i : Fin n) : List Bool :=
  let raw := F (reactiveRandStateAt wState F xs ts r ++ (List.ofFn (xs r)).flatten ++ ts r)
  List.ofFn fun j : Fin wOut => raw.getD (wState + (i.val * wOut + j.val)) false

/-- Every hidden state produced by `reactiveRandStateAt` has exact length `wState`. -/
@[simp] theorem length_reactiveRandStateAt {n : ℕ} (wState : ℕ) (F : List Bool → List Bool)
    (xs : ℕ → Fin n → List Bool) (ts : ℕ → List Bool) (r : ℕ) :
    (reactiveRandStateAt wState F xs ts r).length = wState := by
  cases r <;> simp [reactiveRandStateAt, reactiveRandNextState]

/-- Every party output produced by `reactiveRandEvalAt` has exact length `wOut`. -/
@[simp] theorem length_reactiveRandEvalAt {n : ℕ} (wState wOut : ℕ) (F : List Bool → List Bool)
    (xs : ℕ → Fin n → List Bool) (ts : ℕ → List Bool) (r : ℕ) (i : Fin n) :
    (reactiveRandEvalAt wState wOut F xs ts r i).length = wOut := by
  simp [reactiveRandEvalAt]

/-- Decidable check that every party `j : Fin n` has submitted an input for round `r`. -/
@[expose] def ReactiveSFEState.roundSubmitted {n : ℕ} (s : ReactiveSFEState n) (r : ℕ) : Bool :=
  (List.finRange n).all fun j => (s.inputs.lookup (r, j)).isSome

/-- `s.roundSubmitted r = true` iff every party `j : Fin n` has a recorded input in round `r`. -/
theorem ReactiveSFEState.roundSubmitted_eq_true {n : ℕ} (s : ReactiveSFEState n) (r : ℕ) :
    s.roundSubmitted r = true ↔ ∀ j : Fin n, (s.inputs.lookup (r, j)).isSome = true := by
  simp only [roundSubmitted, List.all_eq_true, List.mem_finRange, forall_true_left]

/-- State of `fReactiveRandSFE`: the association-list state of `fReactiveSFE` together with a list
of per-round random tapes (pre-allocated with `false`-filled placeholders at initialization). -/
structure ReactiveRandSFEState (n : ℕ) : Type where
  /-- Submissions, deliveries, abort flags, and security parameter. -/
  base : ReactiveSFEState n := {}
  /-- Per-round random tapes (placeholder `0^{wRand κ}` until all `n` inputs for round `r` arrive).
  -/
  tapes : List (List Bool) := []
  deriving DecidableEq, Repr

namespace ReactiveRandSFEState

/-- Party-port activation of `fReactiveRandSFE n cfg wRand F`. When an accepted submission
completes round `r`, draws a fresh uniform tape of length `(s.tapes.getD r []).length` and stores
it in place at index `r`. -/
@[expose] def onInput {n : ℕ} (cfg : ReactiveSFEParams) (F : ℕ × List Bool → List Bool)
    (i : Fin n) (x : ReactiveSFEInput) (s : ReactiveRandSFEState n) :
    ProbComp (Option (SFEOutput (List Bool)) × ReactiveRandSFEState n) :=
  match x with
  | .input r val =>
    if decide (r < cfg.maxRounds s.base.secParam) &&
        decide (val.length = cfg.wIn s.base.secParam) &&
        (s.base.inputs.lookup (r, i)).isNone then
      let b : ReactiveSFEState n := { s.base with inputs := ((r, i), val) :: s.base.inputs }
      if b.roundSubmitted r then
        (fun t => (none, { base := b, tapes := s.tapes.set r t })) <$>
          BitString.uniformBits (s.tapes.getD r []).length
      else pure (none, { s with base := b })
    else pure (none, s)
  | .query r =>
    if decide (r < cfg.maxRounds s.base.secParam) then
      if s.base.delivered.contains (r, i) then
        if s.base.prefixSubmitted r then
          pure (some (.output (reactiveRandEvalAt (cfg.wState s.base.secParam)
            (cfg.wOut s.base.secParam) (fun u => F (s.base.secParam, u))
            s.base.roundInputs (fun t => s.tapes.getD t []) r i)), s)
        else pure (none, s)
      else if s.base.aborted then pure (some .aborted, s)
      else pure (none, s)
    else pure (none, s)

/-- Backdoor activation of `fReactiveRandSFE`: delegates to `ReactiveSFEState.onBackdoor`, leaving
`tapes` unchanged and unleaked. -/
@[expose] def onBackdoor {n : ℕ} (cfg : ReactiveSFEParams) (q : ReactiveSFEBackdoor n)
    (s : ReactiveRandSFEState n) : SFEBackdoorReply n × ReactiveRandSFEState n :=
  let res := s.base.onBackdoor cfg q
  (res.1, { s with base := res.2 })

end ReactiveRandSFEState

/-- Ideal `n`-party multi-round reactive stateful randomized SFE with corruption-gated malicious
abort, drawing an independent uniform `wRand κ`-bit random tape per completed round and evaluating
`F (κ, st_r ‖ x_{r,0} ‖ ⋯ ‖ x_{r,n-1} ‖ tape_r)` directly (mentions no circuit and no computability
assumption). -/
@[expose] def fReactiveRandSFE (n : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (F : ℕ × List Bool → List Bool) :
    IdealFunctionality n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEBackdoor n) (SFEBackdoorReply n) where
  State := ReactiveRandSFEState n
  init κ Cset := pure
    { base := { secParam := κ, canAbort := decide Cset.Nonempty }
      tapes := List.replicate (cfg.maxRounds κ) (List.replicate (wRand κ) false) }
  onInput i x s := s.onInput cfg F i x
  onBackdoor q s := pure (s.onBackdoor cfg q)

/-! ### Binary state encoding, transition computability, and state-growth bounds -/

/-- Framed binary encoding and total decoder for the base state `ReactiveSFEState (m + 1)`. -/
dec_structure encRandBaseState randBaseStateDecoder (m : ℕ) :
    ReactiveSFEState (m + 1) where
  secParam : Decoder.unary,
  inputs : (Decoder.list ((Decoder.nat.pair (WordPort.finDecoder (m + 1))).pair Decoder.bits)),
  delivered : (Decoder.list (Decoder.nat.pair (WordPort.finDecoder (m + 1)))),
  aborted : Decoder.bool,
  canAbort : Decoder.bool

/-- Framed binary encoding and total decoder for `ReactiveRandSFEState (m + 1)`. -/
dec_structure encReactiveRandSFEState reactiveRandSFEStateDecoder (m : ℕ) :
    ReactiveRandSFEState (m + 1) where
  base : (randBaseStateDecoder m),
  tapes : (Decoder.list Decoder.bits)

section RandIdealCodec

open ComputableInPolyTime

private abbrev encRandInKey (m : ℕ) : (ℕ × Fin (m + 1)) ↪ List Bool :=
  encProd encNat (encFinEnum (Fin (m + 1)))

private abbrev encBaseRound (m : ℕ) : (ReactiveSFEState (m + 1) × ℕ) ↪ List Bool :=
  encProd (encRandBaseState m) encNat

private abbrev encRandStateRound (m : ℕ) : (ReactiveRandSFEState (m + 1) × ℕ) ↪ List Bool :=
  encProd (encReactiveRandSFEState m) encNat

private theorem comp_padSlice {γ : Type} {e : γ ↪ List Bool}
    {l : γ → List Bool} {off len : γ → ℕ}
    (hl : ComputableInPolyTime l e encBits)
    (hoff : ComputableInPolyTime off e encUnary)
    (hlen : ComputableInPolyTime len e encUnary) :
    ComputableInPolyTime
      (fun a => List.ofFn fun j : Fin (len a) => (l a).getD (off a + j.val) false) e encBits :=
  (bitsTakeWithInput (bitsAppend (bitsDropWithInput hl hoff)
    ((bitsReplicate false).comp hlen)) hlen).of_enc_eq fun a =>
    congrArg encBits <| List.ext_getElem (by simp) fun j hj _ => by
      rw [List.length_ofFn] at hj
      by_cases h : off a + j < (l a).length <;>
        simp [List.getElem_append, h, Nat.lt_sub_iff_add_lt, Nat.add_comm j (off a)]

private theorem comp_tapeGetD {m : ℕ} {γ : Type} {e : γ ↪ List Bool}
    {s : γ → ReactiveRandSFEState (m + 1)} {t : γ → ℕ}
    (hs : ComputableInPolyTime s e (encReactiveRandSFEState m))
    (ht : ComputableInPolyTime t e encNat) :
    ComputableInPolyTime (fun a => (s a).tapes.getD (t a) []) e encBits :=
  (optionGetDWithInput (listGetElem?_binary_with (encReactiveRandSFEState_tapes_polyTime m hs) ht)
    (const [])).of_enc_eq fun _ => by simp [List.getD_eq_getElem?_getD]

private theorem comp_randStepRaw {m : ℕ} {γ : Type} {e : γ ↪ List Bool}
    {F : ℕ × List Bool → List Bool}
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits)
    {s : γ → ReactiveRandSFEState (m + 1)} {st : γ → List Bool} {t : γ → ℕ}
    (hs : ComputableInPolyTime s e (encReactiveRandSFEState m))
    (hst : ComputableInPolyTime st e encBits) (ht : ComputableInPolyTime t e encNat) :
    ComputableInPolyTime
      (fun a => F ((s a).base.secParam,
        st a ++ (List.ofFn ((s a).base.roundInputs (t a))).flatten ++ (s a).tapes.getD (t a) []))
      e encBits := by
  have hb := encReactiveRandSFEState_base_polyTime m hs
  have hri : ComputableInPolyTime (fun a => (s a).base.roundInputs (t a)) e
      (encFinFn (m + 1) encBits) :=
    finFn fun j => by
      have _ : ComputableInPolyTime (fun _ : γ => j) e (encFinEnum (Fin (m + 1))) := const j
      exact optionGetDWithInput (by realize_ppt :
        ComputableInPolyTime (fun a => (s a).base.inputs.lookup (t a, j)) e
          (encSilentOption encBits)) (const [])
  exact hF.comp ((encRandBaseState_secParam_polyTime m hb).prod
    (bitsAppend (bitsAppend hst (bitsFlatten (ofFn_finFn hri))) (comp_tapeGetD hs ht)))

/-- Polynomial-time computability of `reactiveRandEvalAt` on unary round indices. -/
theorem comp_reactiveRandEvalAt {m : ℕ} {wState wOut : ℕ → ℕ}
    {F : ℕ × List Bool → List Bool}
    (hwState : ComputableInPolyTime wState encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) (i : Fin (m + 1)) :
    ComputableInPolyTime
      (fun p : ReactiveRandSFEState (m + 1) × ℕ =>
        reactiveRandEvalAt (wState p.1.base.secParam) (wOut p.1.base.secParam)
          (fun u => F (p.1.base.secParam, u)) p.1.base.roundInputs (fun t => p.1.tapes.getD t [])
          p.2 i)
      (encProd (encReactiveRandSFEState m) encUnary) encBits := by
  let eU := encProd (encReactiveRandSFEState m) encUnary
  have hs := fst (encReactiveRandSFEState m) encUnary
  have hr := snd (encReactiveRandSFEState m) encUnary
  have hκ := encRandBaseState_secParam_polyTime m (encReactiveRandSFEState_base_polyTime m hs)
  have hwS := hwState.comp hκ
  let step (p : ReactiveRandSFEState (m + 1) × ℕ) (acc : List Bool) (t : ℕ) : List Bool :=
    reactiveRandNextState (wState p.1.base.secParam) (fun u => F (p.1.base.secParam, u))
      acc (p.1.base.roundInputs t) (p.1.tapes.getD t [])
  have hstep : ComputableInPolyTime (fun ((p, acc), t) => step p acc t)
      (encProd (encProd eU encBits) encUnary) encBits := by
    have hp := (fst (encProd eU encBits) encUnary).fst'
    have hacc := (fst (encProd eU encBits) encUnary).snd'
    have htB := unary_to_binary.comp (snd (encProd eU encBits) encUnary)
    exact (comp_padSlice (comp_randStepRaw hF (hs.comp hp) hacc htB) (const 0)
      (hwS.comp hp)).of_enc_eq fun _ => by simp [step, reactiveRandNextState]
  have hfold := foldlWith_inv (encA := encUnary) (encB := encBits) (encL := encList encUnary)
    (step := step) id' (ComputableInPolyTime.range.comp hr) ((bitsReplicate false).comp hwS) hstep
    (fun p acc => acc.length = wState p.1.base.secParam) (fun _ => List.length_replicate)
    (fun _ _ _ _ _ => by simp [step, reactiveRandNextState])
    hwS.polyBounded (fun _ _ hinv => hinv.le)
  have hst : ComputableInPolyTime (fun p : ReactiveRandSFEState (m + 1) × ℕ =>
      reactiveRandStateAt (wState p.1.base.secParam) (fun u => F (p.1.base.secParam, u))
        p.1.base.roundInputs (fun t => p.1.tapes.getD t []) p.2) eU encBits :=
    hfold.of_enc_eq fun ⟨s, r⟩ => congrArg encBits <| by
      dsimp only [step, Function.comp_apply]
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
        rfl
  have hwO := hwOut.comp hκ
  exact (comp_padSlice (comp_randStepRaw hF hs hst (unary_to_binary.comp hr))
    (unary_add' hwS (unary_mul' (const i.val) hwO)) hwO).of_enc_eq fun _ =>
    congrArg (fun l => encBits (List.ofFn l)) (funext fun _ => by
      simp only [Function.comp_apply, Nat.add_assoc])

private theorem lt_length_inputs_of_prefix {m : ℕ} {s : ReactiveSFEState (m + 1)} {r : ℕ}
    (h : s.prefixSubmitted r = true) : r < s.inputs.length := by
  have hsub : Finset.range (r + 1) ⊆ (s.inputs.map fun ((t, _), _) => t).toFinset := fun t ht => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
      ((s.prefixSubmitted_eq_true r).mp h t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) 0)
    rw [List.lookup_eq_map_find?, Option.map_eq_some_iff] at hv
    obtain ⟨⟨⟨t', j'⟩, v'⟩, he, _⟩ := hv
    have hk := List.find?_some he
    simp only [beq_iff_eq] at hk
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨((t', j'), v'), List.mem_of_find?_eq_some he,
      (congrArg Prod.fst hk).symm⟩)
  simpa [Finset.card_range] using (Finset.card_le_card hsub).trans (List.toFinset_card_le _)

private theorem comp_roundSubmitted (m : ℕ) :
    ComputableInPolyTime (fun p : ReactiveSFEState (m + 1) × ℕ => p.1.roundSubmitted p.2)
      (encBaseRound m) encBool :=
  allWithInput (encA := encFinEnum (Fin (m + 1))) (const (List.finRange (m + 1))) <| by
    let eQ := encProd (encBaseRound m) (encFinEnum (Fin (m + 1)))
    have hp := fst (encBaseRound m) (encFinEnum (Fin (m + 1)))
    have _ := snd (encBaseRound m) (encFinEnum (Fin (m + 1)))
    have _ := (fst (encRandBaseState m) encNat).comp hp
    have _ := (snd (encRandBaseState m) encNat).comp hp
    exact (by realize_ppt [eQ] : ComputableInPolyTime
      (fun (p, j) => p.1.inputs.lookup (p.2, j)) eQ (encSilentOption encBits)).optionIsSome

private theorem comp_basePrefixSubmitted (m : ℕ) :
    ComputableInPolyTime (fun p : ReactiveSFEState (m + 1) × ℕ => p.1.prefixSubmitted p.2)
      (encBaseRound m) encBool := by
  have hs := fst (encRandBaseState m) encNat
  have hr := snd (encRandBaseState m) encNat
  have hLU := length_list' (encRandBaseState_inputs_polyTime m hs)
  have hlt := binary_lt' hr (unary_to_binary.comp hLU)
  have hall : ComputableInPolyTime
      (fun p : ReactiveSFEState (m + 1) × ℕ =>
        (List.range p.1.inputs.length).all fun t =>
          decide (p.2 < t) || p.1.roundSubmitted t) (encBaseRound m) encBool :=
    allWithInput (ComputableInPolyTime.range.comp hLU) <| by
      have hp := fst (encBaseRound m) encUnary
      have htB := unary_to_binary.comp (snd (encBaseRound m) encUnary)
      exact bool_or' (binary_lt' (hr.comp hp) htB)
        ((comp_roundSubmitted m).comp ((hs.comp hp).prod htB))
  refine (bool_and' hlt hall).of_enc_eq fun ⟨s, r⟩ => congrArg encBool (Bool.eq_iff_iff.mpr ?_)
  dsimp only [Function.comp_apply]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, ReactiveSFEState.roundSubmitted_eq_true]
  exact ⟨fun hp => ⟨lt_length_inputs_of_prefix hp, fun t _ =>
      if hrt : r < t then .inl hrt
      else .inr ((s.prefixSubmitted_eq_true r).mp hp t (by omega))⟩,
    fun ⟨h1, h2⟩ => (s.prefixSubmitted_eq_true r).mpr fun t ht =>
      (h2 t (by omega)).resolve_left (by omega)⟩

/-- Strict-PPT transition certificate for the `.query` branch of `ReactiveRandSFEState.onInput`. -/
theorem isPPTOn_reactiveRandOnInput_query {m : ℕ} {cfg : ReactiveSFEParams}
    {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwState : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwOut : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) (i : Fin (m + 1)) :
    IsPPTOn (encProd (encProd (encReactiveRandSFEState m) encNat) (encSilentOption encBits))
      (encProd (reactiveSFEPartyPort (m + 1)).reply (encReactiveRandSFEState m))
      (fun ((s, r), _) => s.onInput cfg F i (.query r)) := by
  have hs := fst (encReactiveRandSFEState m) encNat
  have hb := encReactiveRandSFEState_base_polyTime m hs
  have hr := snd (encReactiveRandSFEState m) encNat
  have hlt := binary_lt' hr (hR.comp (encRandBaseState_secParam_polyTime m hb))
  have hLU := length_list' (encRandBaseState_inputs_polyTime m hb)
  have hLB := unary_to_binary.comp hLU
  have hrU : ComputableInPolyTime
      (fun p : ReactiveRandSFEState (m + 1) × ℕ => min p.2 p.1.base.inputs.length)
      (encRandStateRound m) encUnary :=
    binary_to_unary_bounded (((binary_le' hr hLB).ite' hr hLB).of_enc_eq fun _ =>
      congrArg encNat (by simp [Nat.min_def])) hLU fun _ => Nat.min_le_right _ _
  have hdel := contains (encRandBaseState_delivered_polyTime m hb) (hr.prod (const i))
  have hout := (optionSome (encSilentOption encBits)).comp ((optionSome encBits).comp
    ((comp_reactiveRandEvalAt hwState hwOut hF i).comp (hs.prod hrU)))
  have hqRep : ComputableInPolyTime
      (fun p : ReactiveRandSFEState (m + 1) × ℕ =>
        if decide (p.2 < cfg.maxRounds p.1.base.secParam) then
          if p.1.base.delivered.contains (p.2, i) then
            if p.1.base.prefixSubmitted p.2 then
              some (.output (reactiveRandEvalAt (cfg.wState p.1.base.secParam)
                (cfg.wOut p.1.base.secParam) (fun u => F (p.1.base.secParam, u))
                p.1.base.roundInputs (fun t => p.1.tapes.getD t []) p.2 i))
            else none
          else if p.1.base.aborted then some .aborted else none
        else none) (encRandStateRound m) (reactiveSFEPartyPort (m + 1)).reply :=
    (hlt.ite' (hdel.ite' (((comp_basePrefixSubmitted m).comp (hb.prod hr)).ite' hout (const none))
      ((encRandBaseState_aborted_polyTime m hb).ite' (const (some none)) (const none)))
      (const none)).of_enc_eq fun ⟨s, r⟩ => by
      dsimp only [Function.comp_apply]
      split_ifs with _ _ hpre <;> try rfl
      rw [Nat.min_eq_left (lt_length_inputs_of_prefix hpre).le]
      rfl
  exact (((hqRep.prod hs).comp (fst _ _)).isPPTOn).congr fun ⟨⟨s, r⟩, _⟩ => by
    dsimp only [ReactiveRandSFEState.onInput, Function.comp_apply]
    split_ifs <;> rfl

/-- Strict-PPT transition certificate for the `.input` branch of `ReactiveRandSFEState.onInput`. -/
theorem isPPTOn_reactiveRandOnInput_submit {m : ℕ} {cfg : ReactiveSFEParams}
    {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwIn : ComputableInPolyTime cfg.wIn encUnary encNat) (i : Fin (m + 1)) :
    IsPPTOn (encProd (encProd (encReactiveRandSFEState m) encNat) (encSilentOption encBits))
      (encProd (reactiveSFEPartyPort (m + 1)).reply (encReactiveRandSFEState m))
      (fun ((s, r), val) => s.onInput cfg F i (.input r (val.getD []))) := by
  let eIn := encProd (encRandStateRound m) (encSilentOption encBits)
  have hsr := fst (encRandStateRound m) (encSilentOption encBits)
  have hs := (fst (encReactiveRandSFEState m) encNat).comp hsr
  have hb := encReactiveRandSFEState_base_polyTime m hs
  have hr := (snd (encReactiveRandSFEState m) encNat).comp hsr
  have hκ := encRandBaseState_secParam_polyTime m hb
  have hv := optionGetDWithInput (snd (encRandStateRound m) (encSilentOption encBits)) (const [])
  have hkey := hr.prod (const (encOut := encFinEnum (Fin (m + 1))) i)
  have _ := encRandBaseState_inputs_polyTime m hb
  have hlook : ComputableInPolyTime (fun ((s, r), _) => s.base.inputs.lookup (r, i))
      eIn (encSilentOption encBits) := by realize_ppt [eIn]
  have hacc := bool_and'
    (bool_and' (binary_lt' hr (hR.comp hκ))
      ((unary_to_binary.comp (length_bits.comp hv)).decide_eq' (hwIn.comp hκ)))
    hlook.optionIsNone
  have hbNew := encRandBaseState_mk_polyTime m hκ
    ((cons _).comp ((hkey.prod hv).prod (encRandBaseState_inputs_polyTime m hb)))
    (encRandBaseState_delivered_polyTime m hb) (encRandBaseState_aborted_polyTime m hb)
    (encRandBaseState_canAbort_polyTime m hb)
  have hdone := (comp_roundSubmitted m).comp (hbNew.prod hr)
  have htLen := length_bits.comp (comp_tapeGetD hs hr)
  have hsetT := listSet_binary_with
    (encReactiveRandSFEState_tapes_polyTime m (hs.comp (fst eIn encBits)))
    (hr.comp (fst eIn encBits)) (snd eIn encBits)
  have hsamp := (ComputableInPolyTime.uniformBits htLen).map_with
    (f := fun ((s, r), val) t => ((none : Option (SFEOutput (List Bool))),
      ({ base := { s.base with inputs := ((r, i), val.getD []) :: s.base.inputs }
         tapes := s.tapes.set r t } : ReactiveRandSFEState (m + 1))))
    ((const (encOut := (reactiveSFEPartyPort (m + 1)).reply) none).prod
      (encReactiveRandSFEState_mk_polyTime m (hbNew.comp (fst eIn encBits)) hsetT))
  have hkeep := ((const (encOut := (reactiveSFEPartyPort (m + 1)).reply) none).prod
    (encReactiveRandSFEState_mk_polyTime m hbNew
      (encReactiveRandSFEState_tapes_polyTime m hs))).isPPTOn
  have hnoop := ((const (encOut := (reactiveSFEPartyPort (m + 1)).reply) none).prod hs).isPPTOn
  exact (IsPPTOn.cond hacc (IsPPTOn.cond hdone hsamp hkeep) hnoop).congr fun _ => rfl

private theorem comp_randRoundStatus (m : ℕ) {cfg : ReactiveSFEParams}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat) :
    ComputableInPolyTime
      (fun p : ReactiveSFEState (m + 1) × ℕ =>
        SFEBackdoorReply.status (p.1.roundStatus (cfg.maxRounds p.1.secParam) p.2))
      (encBaseRound m) (sfeBackPort (m + 1)).reply := by
  have hs := fst (encRandBaseState m) encNat
  have hr := snd (encRandBaseState m) encNat
  have hlt := binary_lt' hr (hR.comp (encRandBaseState_secParam_polyTime m hs))
  have hvec {f : ReactiveSFEState (m + 1) × ℕ → Fin (m + 1) → Bool}
      (hf : ∀ j, ComputableInPolyTime (fun p => f p j) (encBaseRound m) encBool) :
      ComputableInPolyTime
        (fun p => if decide (p.2 < cfg.maxRounds p.1.secParam) then f p else fun _ => false)
        (encBaseRound m) (encBitString (m + 1)) :=
    hlt.ite' ((listToBits.comp (ofFn hf)).of_enc_eq fun _ => rfl) (const fun _ => false)
  have hsub := hvec (f := fun p j => (p.1.inputs.lookup (p.2, j)).isSome) fun j => by
    have _ : ComputableInPolyTime (fun _ => j) (encBaseRound m) (encFinEnum (Fin (m + 1))) :=
      const j
    realize_ppt
  have hdel := hvec (f := fun p j => p.1.delivered.contains (p.2, j)) fun j => by
    have _ : ComputableInPolyTime (fun _ => j) (encBaseRound m) (encFinEnum (Fin (m + 1))) :=
      const j
    realize_ppt
  exact ((optionSome _).comp
    (hsub.prod (hdel.prod (encRandBaseState_aborted_polyTime m hs)))).of_enc_eq fun ⟨s, r⟩ => by
    rw [sfeBackPort_reply_status]
    dsimp only [ReactiveSFEState.roundStatus, Function.comp_apply]
    split_ifs <;> rfl

/-- Polynomial-time computability of `ReactiveRandSFEState.onBackdoor`. -/
theorem comp_reactiveRandOnBackdoor (m : ℕ) {cfg : ReactiveSFEParams}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat) :
    ComputableInPolyTime
      (fun (q, s) => ReactiveRandSFEState.onBackdoor (n := m + 1) cfg q s)
      (encProd (reactiveSFEBackPort (m + 1)).query (encReactiveRandSFEState m))
      (encProd (reactiveSFEBackPort (m + 1)).reply (encReactiveRandSFEState m)) := by
  let eBIn := encProd (reactiveSFEBackPort (m + 1)).query (encRandBaseState m)
  let eRO := encProd encNat (encSilentOption (encFinEnum (Fin (m + 1))))
  let eRep := (reactiveSFEBackPort (m + 1)).reply
  let eBOut := encProd eRep (encRandBaseState m)
  have hs0 := snd (reactiveSFEBackPort (m + 1)).query (encRandBaseState m)
  have hab : ComputableInPolyTime (fun p => p.2.onBackdoor cfg .abort) eBIn eBOut :=
    ((const (encOut := eRep) SFEBackdoorReply.ack).prod
      ((encRandBaseState_canAbort_polyTime m hs0).ite'
        (by realize_ppt [eBIn] :
          ComputableInPolyTime (fun p => { p.2 with aborted := true }) eBIn (encRandBaseState m))
        hs0)).of_enc_eq fun _ => by
      dsimp only [ReactiveSFEState.onBackdoor, Function.comp_apply]
      split_ifs <;> rfl
  have hsr : ComputableInPolyTime (fun ((_, s), (r, _)) => (s, r))
      (encProd eBIn eRO) (encBaseRound m) :=
    (hs0.comp (fst eBIn eRO)).prod (snd eBIn eRO).fst'
  let eD := encProd (encProd eBIn eRO) (encFinEnum (Fin (m + 1)))
  have hdelStep : ComputableInPolyTime
      (fun ((p, ro), i) => p.2.onBackdoor cfg (.deliver ro.1 i)) eD eBOut := by
    have hsr' := hsr.comp (fst _ (encFinEnum (Fin (m + 1))))
    have hs' := hsr'.fst'
    have hcond := bool_and'
      (bool_and' (binary_lt' hsr'.snd' (hR.comp (encRandBaseState_secParam_polyTime m hs')))
        (bool_not.comp (encRandBaseState_aborted_polyTime m hs')))
      ((comp_basePrefixSubmitted m).comp hsr')
    have hupd : ComputableInPolyTime
        (fun ((p, ro), i) => { p.2 with delivered := (ro.1, i) :: p.2.delivered })
        eD (encRandBaseState m) := by realize_ppt [eD, eBIn, eRO]
    exact ((const (encOut := eRep) SFEBackdoorReply.ack).prod (hcond.ite' hupd hs')).of_enc_eq
      fun _ => by dsimp only [ReactiveSFEState.onBackdoor, Function.comp_apply]
                  split_ifs <;> rfl
  have hsome := optionElimWithInput
    (body := fun ((_, s), (r, _)) i => s.onBackdoor cfg (.deliver r i))
    (snd eBIn eRO).snd' (((comp_randRoundStatus m hR).prod (fst _ _)).comp hsr) hdelStep
  have hbase : ComputableInPolyTime (fun p => p.2.onBackdoor cfg p.1) eBIn eBOut :=
    (optionElimWithInput (body := fun p ro => ro.2.elim (p.2.onBackdoor cfg (.query ro.1))
      fun i => p.2.onBackdoor cfg (.deliver ro.1 i))
      ((fst _ _).of_enc_eq (g := fun p => reactiveSFEBackdoorEquiv (m + 1) p.1) fun _ => rfl)
      hab hsome).of_enc_eq fun ⟨q, _⟩ => by cases q <;> rfl
  have hs := snd (reactiveSFEBackPort (m + 1)).query (encReactiveRandSFEState m)
  have hres := hbase.comp ((fst _ _).prod (encReactiveRandSFEState_base_polyTime m hs))
  exact (hres.fst'.prod (encReactiveRandSFEState_mk_polyTime m hres.snd'
    (encReactiveRandSFEState_tapes_polyTime m hs))).of_enc_eq fun ⟨_, _⟩ => rfl

end RandIdealCodec

private theorem length_encRandBaseState {m : ℕ} (s : ReactiveSFEState (m + 1)) :
    (encRandBaseState m s).length = 2 * (encUnary s.secParam).length +
      2 * (encList (encProd (encRandInKey m) encBits) s.inputs).length +
      2 * (encList (encRandInKey m) s.delivered).length + 2 * (encBool s.aborted).length +
      (encBool s.canAbort).length + 4 := by
  enc_len [encRandBaseState_apply, encRandBaseStateFields, encRandInKey]

private theorem length_encReactiveRandSFEState {m : ℕ} (s : ReactiveRandSFEState (m + 1)) :
    (encReactiveRandSFEState m s).length =
      2 * (encRandBaseState m s.base).length + 1 + (encList encBits s.tapes).length := by
  simp only [encReactiveRandSFEState_apply, encReactiveRandSFEStateFields, length_encProd]

private theorem length_encList_set_same_len (l : List (List Bool)) (r : ℕ) {t : List Bool}
    (ht : t.length = (l.getD r []).length) :
    (encList encBits (l.set r t)).length = (encList encBits l).length := by
  by_cases hr : r < l.length
  · have hget : l[r]? = some (l.getD r []) := by simp [List.getD_eq_getElem?_getD, hr]
    have hbal := length_encList_set_eq encBits l r (l.getD r []) t hget
    simp only [encBits_apply] at hbal
    omega
  · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hr)]

/-- Additive encoded state-growth bound for `ReactiveRandSFEState.onInput` (in-place tape overwrite
contributes zero encoded state bits). -/
theorem length_reactiveRandOnInput_le {m : ℕ} (cfg : ReactiveSFEParams)
    (F : ℕ × List Bool → List Bool) (i : Fin (m + 1)) (x : ReactiveSFEInput)
    (s : ReactiveRandSFEState (m + 1)) :
    ∀ rep s', (rep, s') ∈ (s.onInput cfg F i x).eval.support →
      (encReactiveRandSFEState m s').length ≤
        (encReactiveRandSFEState m s).length +
          32 * ((reactiveSFEPartyPort (m + 1)).query (i, x)).length + (32 * (m + 1) + 64) := by
  cases x with
  | input r val =>
    intro rep s' hres
    have hi := ((length_encFinEnum_lt i).trans_eq (Nat.card_fin (m + 1))).le
    have hq : (encNat r).length + val.length ≤
        ((reactiveSFEPartyPort (m + 1)).query (i, .input r val)).length := by
      change _ ≤ (encProd (encFinEnum (Fin (m + 1)))
        (encProd encNat (encSilentOption encBits)) (i, (r, some val))).length
      enc_len [encSilentOption_some]
    let b : ReactiveSFEState (m + 1) := { s.base with inputs := ((r, i), val) :: s.base.inputs }
    have hbase : (encRandBaseState m b).length ≤ (encRandBaseState m s.base).length +
        16 * ((reactiveSFEPartyPort (m + 1)).query (i, .input r val)).length +
        (16 * (m + 1) + 32) := by
      rw [length_encRandBaseState, length_encRandBaseState]
      dsimp only [b]
      enc_len [encList_cons]
    dsimp only [ReactiveRandSFEState.onInput] at hres
    split_ifs at hres
    · rw [ProbComp.eval_map, BitString.eval_uniformBits, PMF.mem_support_map_iff] at hres
      obtain ⟨t, ht, hEq⟩ := hres
      obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
      have htl := length_encList_set_same_len s.tapes r
        (BitString.length_of_mem_support_uniformList ht)
      simp only [length_encReactiveRandSFEState, htl]
      dsimp only [b] at hbase ⊢
      omega
    · obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hres)
      simp only [length_encReactiveRandSFEState]
      dsimp only [b] at hbase ⊢
      omega
    · obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hres)
      omega
  | query r =>
    intro rep s' hres
    dsimp only [ReactiveRandSFEState.onInput] at hres
    split_ifs at hres <;>
      obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hres) <;>
      exact Nat.le_add_right_of_le (Nat.le_add_right _ _)

/-- Additive encoded state-growth bound for `ReactiveRandSFEState.onBackdoor`. -/
theorem length_reactiveRandOnBackdoor_le {m : ℕ} (cfg : ReactiveSFEParams)
    (q : ReactiveSFEBackdoor (m + 1)) (s : ReactiveRandSFEState (m + 1)) :
    (encReactiveRandSFEState m (s.onBackdoor cfg q).2).length ≤
      (encReactiveRandSFEState m s).length +
        32 * ((reactiveSFEBackPort (m + 1)).query q).length + (32 * (m + 1) + 64) := by
  simp only [length_encReactiveRandSFEState, ReactiveRandSFEState.onBackdoor]
  cases q with
  | query _ => exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
  | deliver r i =>
    dsimp only [ReactiveSFEState.onBackdoor]
    split_ifs <;> dsimp only <;> try omega
    have hi := ((length_encFinEnum_lt i).trans_eq (Nat.card_fin (m + 1))).le
    have hq : (encNat r).length ≤ ((reactiveSFEBackPort (m + 1)).query (.deliver r i)).length := by
      change _ ≤ (encSilentOption (encProd encNat (encSilentOption (encFinEnum (Fin (m + 1)))))
        (some (r, some i))).length
      enc_len [encSilentOption_some]
    rw [length_encRandBaseState, length_encRandBaseState]
    dsimp only
    enc_len [encList_cons]
  | abort =>
    dsimp only [ReactiveSFEState.onBackdoor]
    split_ifs <;> dsimp only <;> try omega
    rw [length_encRandBaseState, length_encRandBaseState]
    dsimp only
    enc_len

end Cslib.Crypto.Protocols.UC

end
