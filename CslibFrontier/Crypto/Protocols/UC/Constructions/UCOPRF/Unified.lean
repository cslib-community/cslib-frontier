/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.IdealModel
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap

/-!
# Unified Flagged Execution Model & Ideal Coupling for Hashed-DH (`2HashDH`) UC OPRF

This module defines the shared flagged transition kernel
`OracleComp.withBadFlag (unifiedStep F outBits κ C d k isReal)` over `UnifiedState F d` for all
static corruption sets `C : Finset (Fin 2)` and couples the function-table ideal execution
`idealFnHandler` (`IdealModel.lean`) to its ideal (`isReal = false`) branch:

* `UnifiedState`, `unifiedROStep`, `unifiedStep`, `unifiedUnflagged`: unified state and flagged
  transition kernel parameterizing both real (`isReal = true`) and ideal (`isReal = false`)
  executions. In `unifiedROStep`, `stepBad` triggers exclusively on a fresh honest-server (`0 ∉ C`)
  query `H₂(x, u)` matching `k • H₁(d, x)` when either client `1` is honest (`1 ∉ C`) or all
  server tickets are exhausted (`s.allowed ≤ s.used`).
* `unifiedStep_eq_of_serverCorrupt`: whenever the server is corrupted (`0 ∈ C`), the real and
  ideal unified kernels coincide identically.
* `unified_identicalUntilBad`: for every `C`, `withBadFlag (unifiedStep ... true)` and
  `withBadFlag (unifiedStep ... false)` satisfy `ProbOracleComp.IdenticalUntilBad` up to
  `OracleComp.FlagBad`.
* `eval_idealFn_eq_unified`: for every `C`, `d`, and `k`, `idealFnHandler` has the exact same
  output distribution as `withBadFlag (unifiedStep F outBits κ C d k false)`.

The unified flagged kernel (`unifiedStep`) and ideal coupling (`eval_idealFn_eq_unified`) are
original proof-engineering constructions in the local typed pull model (adapted to the
[BonehShoup2023] Theorem 4.7 game-hopping framework, not results lifted verbatim from a paper).
The real-side coupling and downstream advantage / Gap-CDH / one-more Gap-DH reductions are split
into follow-up modules tracked in `#8377`, `#5293`, and `#6043`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.UnifiedState`,
  `Cslib.Crypto.Protocols.UC.OPRF.unifiedROStep`,
  `Cslib.Crypto.Protocols.UC.OPRF.unifiedStep`,
  `Cslib.Crypto.Protocols.UC.OPRF.unifiedUnflagged`.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.unifiedStep_eq_of_serverCorrupt`
* `Cslib.Crypto.Protocols.UC.OPRF.unified_identicalUntilBad`
* `Cslib.Crypto.Protocols.UC.OPRF.eval_idealFn_eq_unified`

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 4.7 (difference lemma, `IdenticalUntilBad`) and Section 11.6.3, pp. 454–456 (`OPRF1`).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: static-corruption UC execution.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Unified flagged state and transition kernel (`UnifiedState`, `unifiedStep`) -/

/-- Shared function-table state for real (`isReal = true`) and ideal (`isReal = false`) executions
of the Hashed-DH OPRF protocol across all four static corruption sets `C : Finset (Fin 2)`. -/
structure UnifiedState (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : Type where
  /-- Server-authorized tickets. -/
  allowed : ℕ := 0
  /-- Ideal OPRF ticket counter (tracks consumed client evaluations when `C = {1}`). -/
  used : ℕ := 0
  /-- Number of blinded requests answered by the honest server (`deliverToServer`). -/
  serverUsed : ℕ := 0
  /-- Pending honest-client session `(input, r_sim)`. -/
  pending : Option (List Bool × (ZMod (F.order d))ˣ) := none
  /-- Pending honest-server outgoing response. -/
  resp : Option (List Bool) := none
  /-- Ready honest-client digest. -/
  ready : Option ℕ := none
  /-- Trapdoor `H₁(d, x)` unit table (`H₁(d, x) = t • g`). -/
  h1 : List Bool → Option (ZMod (F.order d))ˣ := fun _ => none
  /-- Lazy `H₁(d', x)` table for `d' ≠ d`. -/
  h1Other : OPRFROQuery F → Option (List Bool) := fun _ => none
  /-- Direct adversary / corrupted-party `H₂(x, u)` cache. -/
  h2 : List Bool × List Bool → Option ℕ := fun _ => none
  /-- Lazy `foprf` random-function table `(keyTag?, x) ↦ digest`. -/
  table : Option (List Bool) × List Bool → Option ℕ := fun _ => none

open Classical in
/-- Unified random-oracle transition kernel returning `(reply, (nextState, stepBad))`.
On `isReal = true` vs `isReal = false`, both branches sample identical distributions when `C` has
corrupted server (`0 ∈ C`), and diverge only with `stepBad = true` on a fresh honest-server
(`0 ∉ C`) query `H₂(x, u)` where `u = (k * t) • g` and either `1 ∉ C` or `s.allowed ≤ s.used`. -/
@[expose] noncomputable def unifiedROStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (isReal : Bool)
    (roQ : OPRFROQuery F) (s : UnifiedState F d) :
    PMF (OPRFROValue × (UnifiedState F d × Bool)) :=
  match roQ with
  | .hashGroup d' x =>
    if d' = d then
      (stepH1Fn F d x s.h1).map fun (t, h1') =>
        (.groupElem (F.encode d (t • F.generator d)), ({ s with h1 := h1' }, false))
    else
      (stepH1OtherFn F d' x s.h1Other).map fun (w, ho') =>
        (.groupElem w, ({ s with h1Other := ho' }, false))
  | .hashOut x u => match s.h2 (x, u) with
    | some y => PMF.pure (.digest y, (s, false))
    | none =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        if F.isElem (d, u) then
          (stepH1Fn F d x s.h1).bind fun (t, h1') =>
            (stepTableFn outBits κ (some (unblindWord F d (.ofUnit t) u), x) s.table).map
              fun (y, tab') => (.digest y, ({ s with
                h1 := h1', table := tab', h2 := Function.update s.h2 (x, u) (some y) }, false))
        else
          (dyadicSample outBits κ).eval.map fun y =>
            (.digest y, ({ s with h2 := Function.update s.h2 (x, u) (some y) }, false))
      else if (0 : Fin 2) ∉ C then
        (stepH1Fn F d x s.h1).bind fun (t, h1') =>
          if u == F.encode d ((k * t) • F.generator d) then
            if (1 : Fin 2) ∈ C ∧ s.used < s.allowed then
              (stepTableFn outBits κ (none, x) s.table).map fun (y, tab') =>
                (.digest y, ({ s with
                  used := s.used + 1, h1 := h1', table := tab',
                  h2 := Function.update s.h2 (x, u) (some y) }, false))
            else if isReal then
              (stepTableFn outBits κ (none, x) s.table).map fun (y, tab') =>
                (.digest y, ({ s with
                  h1 := h1', table := tab', h2 := Function.update s.h2 (x, u) (some y) }, true))
            else
              (dyadicSample outBits κ).eval.map fun y =>
                (.digest y, ({ s with
                  h1 := h1', h2 := Function.update s.h2 (x, u) (some y) }, true))
          else
            (dyadicSample outBits κ).eval.map fun y =>
              (.digest y, ({ s with
                h1 := h1', h2 := Function.update s.h2 (x, u) (some y) }, false))
      else
        (dyadicSample outBits κ).eval.map fun y =>
          (.digest y, ({ s with h2 := Function.update s.h2 (x, u) (some y) }, false))

/-- Unified execution transition kernel for `withBadFlag` across all corruption sets `C`. -/
@[expose] noncomputable def unifiedStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (isReal : Bool) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      UnifiedState F d → PMF (OPRFExecSpec F q × (UnifiedState F d × Bool))
  | .inl (i, x), s =>
    if i ∈ C then PMF.pure (none, (s, false))
    else if i = 0 then match x with
      | .params => PMF.pure (some (.params d), (s, false))
      | .allow => PMF.pure (none, ({ s with allowed := s.allowed + 1 }, false))
      | .serverEval inp =>
        (stepH1Fn F d inp s.h1).bind fun (_, h1') =>
          (stepTableFn outBits κ (none, inp) s.table).map fun (y, tab') =>
            (some (.value y), ({ s with h1 := h1', table := tab' }, false))
      | .eval _ | .poll => PMF.pure (none, (s, false))
    else match x with
      | .params => PMF.pure (some (.params d), (s, false))
      | .eval inp => match s.pending with
        | none =>
          (stepH1Fn F d inp s.h1).bind fun (_, h1') =>
            (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun rSim =>
              (none, ({ s with h1 := h1', pending := some (inp, rSim), ready := none }, false))
        | some _ => PMF.pure (none, (s, false))
      | .poll => PMF.pure (s.ready.map .value, (s, false))
      | .serverEval _ | .allow => PMF.pure (none, (s, false))
  | .inr (.inl _), s => PMF.pure (.inl none, (s, false))
  | .inr (.inr (.inl netQ)), s => match netQ with
    | .readParams => PMF.pure (.inr (.inl (.params d)), (s, false))
    | .readBlinded =>
      PMF.pure (.inr (.inl (.msg (s.pending.map fun p => F.encode d (p.2 • F.generator d)))),
        (s, false))
    | .readResponse => PMF.pure (.inr (.inl (.msg s.resp)), (s, false))
    | .deliverToServer a =>
      let authOk : Bool :=
        if (1 : Fin 2) ∈ C then true
        else s.resp.isNone && ((s.pending.map fun p => F.encode d (p.2 • F.generator d)) == some a)
      if (0 : Fin 2) ∉ C ∧ s.serverUsed < s.allowed ∧ authOk = true ∧ F.isElem (d, a) = true then
        PMF.pure (.inr (.inl .ack), ({ s with
          resp := some (F.smul (d, k.val, a)), serverUsed := s.serverUsed + 1 }, false))
      else PMF.pure (.inr (.inl .ack), (s, false))
    | .deliverToClient b => match s.pending with
      | none => PMF.pure (.inr (.inl .ack), (s, false))
      | some (inp, rSim) =>
        let authOk : Bool := if (0 : Fin 2) ∈ C then true else s.resp == some b
        if (1 : Fin 2) ∉ C ∧ authOk = true ∧ F.isElem (d, b) = true then
          let resp' := if (0 : Fin 2) ∈ C then s.resp else none
          let tag := if (0 : Fin 2) ∈ C then some (unblindWord F d (.ofUnit rSim) b) else none
          (stepTableFn outBits κ (tag, inp) s.table).map fun (y, tab') =>
            (.inr (.inl .ack), ({ s with
              pending := none, resp := resp', ready := some y, table := tab' }, false))
        else PMF.pure (.inr (.inl .ack), (s, false))
  | .inr (.inr (.inr (.inl (i, roQ)))), s =>
    if i ∈ C then
      (unifiedROStep F outBits κ C d k isReal roQ s).map fun (v, sb) =>
        (.inr (.inr (.inl (some v))), sb)
    else PMF.pure (.inr (.inr (.inl none)), (s, false))
  | .inr (.inr (.inr (.inr roQ))), s =>
    (unifiedROStep F outBits κ C d k isReal roQ s).map fun (v, sb) => (.inr (.inr (.inr v)), sb)

/-- Flag-forgetting unflagged `StateT` view of `unifiedStep`. -/
@[expose] noncomputable def unifiedUnflagged (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (isReal : Bool) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT (UnifiedState F d) PMF (OPRFExecSpec F q) :=
  fun q s => (unifiedStep F outBits κ C d k isReal q s).map (Prod.map id Prod.fst)

/-- Whenever the server is corrupted (`0 ∈ C`), the real and ideal unified steps coincide
identically. -/
theorem unifiedStep_eq_of_serverCorrupt (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) (s : UnifiedState F d) :
    unifiedStep F outBits κ C d k true q s = unifiedStep F outBits κ C d k false q s := by
  have hro : ∀ roQ, unifiedROStep F outBits κ C d k true roQ s =
      unifiedROStep F outBits κ C d k false roQ s := fun roQ => by
    cases roQ with
    | hashGroup _ _ => rfl
    | hashOut x u =>
      simp only [unifiedROStep]; cases s.h2 (x, u) with
      | some _ => rfl
      | none => simp [h0]
  rcases q with ⟨_, _⟩ | (⟨_, _⟩ | (_ | (⟨i, roQ⟩ | roQ))) <;> try rfl
  · by_cases hi : i ∈ C <;> simp [unifiedStep, hi, hro]
  · simp [unifiedStep, hro]

/-- For every corruption set `C`, the flagged real and ideal unified handlers are identical until
`OracleComp.FlagBad`. -/
theorem unified_identicalUntilBad (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) :
    ProbOracleComp.IdenticalUntilBad
      (OracleComp.withBadFlag (unifiedStep F outBits κ C d k true))
      (OracleComp.withBadFlag (unifiedStep F outBits κ C d k false)) OracleComp.FlagBad := by
  have hro : ∀ roQ s v s',
      unifiedROStep F outBits κ C d k true roQ s (v, (s', false)) =
        unifiedROStep F outBits κ C d k false roQ s (v, (s', false)) := by
    intro roQ s v s'; cases roQ with
    | hashGroup _ _ => rfl
    | hashOut x u =>
      simp only [unifiedROStep]; cases s.h2 (x, u) with
      | some _ => rfl
      | none =>
        by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
        · simp [h01]
        · by_cases h0 : (0 : Fin 2) ∉ C
          · simp only [h0, ↓reduceIte]
            refine tsum_congr fun ⟨t, h1'⟩ => congrArg (_ * ·) ?_
            by_cases hu : (u == F.encode d ((k * t) • F.generator d)) = true
            · by_cases hc : (1 : Fin 2) ∈ C ∧ s.used < s.allowed <;> simp [hu, hc, PMF.map_apply]
            · simp [hu]
          · simp [h01, h0]
  refine ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun q s a s' => ?_
  rcases q with ⟨_, _⟩ | (⟨_, _⟩ | (_ | (⟨i, roQ⟩ | roQ))) <;> try rfl
  · by_cases hi : i ∈ C
    · simp only [unifiedStep, hi, ↓reduceIte, PMF.map_apply]
      refine tsum_congr fun ⟨v, s₁, b₁⟩ => ?_
      by_cases heq : (a, (s', false)) = (.inr (.inr (.inl (some v))), (s₁, b₁))
      · rcases Prod.mk.inj heq with ⟨rfl, hsb⟩; rcases Prod.mk.inj hsb with ⟨rfl, rfl⟩
        simp [hro roQ s v s']
      · simp [heq]
    · simp [unifiedStep, hi]
  · simp only [unifiedStep, PMF.map_apply]
    refine tsum_congr fun ⟨v, s₁, b₁⟩ => ?_
    by_cases heq : (a, (s', false)) = (.inr (.inr (.inr v)), (s₁, b₁))
    · rcases Prod.mk.inj heq with ⟨rfl, hsb⟩; rcases Prod.mk.inj hsb with ⟨rfl, rfl⟩
      simp [hro roQ s v s']
    · simp [heq]

/-! ### Lifting `idealFnHandler` to `unifiedUnflagged ... false` for all `C` -/

private structure IdealGhost (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : Type where
  st : IdealFnState F d := {}
  evalXs : List (List Bool) := []

private def idealROXs (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (isBackdoor : Bool) (roQ : OPRFROQuery F) (xs : List (List Bool)) : List (List Bool) :=
  match roQ with
  | .hashOut x _ => if isBackdoor ∧ (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C then x :: xs else xs
  | _ => xs

private noncomputable def idealGhostHandler (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT (IdealGhost F d) PMF (OPRFExecSpec F q) :=
  fun q g => (idealFnHandler F outBits κ C d k q g.st).map fun (r, st') =>
    let xs' := match q with
      | .inl (i, .serverEval inp) => if i = 0 ∧ (0 : Fin 2) ∉ C then inp :: g.evalXs else g.evalXs
      | .inl (i, .eval inp) =>
        if i = 1 ∧ (1 : Fin 2) ∉ C ∧ g.st.pending.isNone then inp :: g.evalXs else g.evalXs
      | .inr (.inr (.inr (.inr roQ))) => idealROXs F C true roQ g.evalXs
      | _ => g.evalXs
    (r, { st := st', evalXs := xs' })

private def IdealUInv (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (d : F.Desc)
    (g : IdealGhost F d) : Prop :=
  ((0 : Fin 2) ∈ C → g.st.simResp = none) ∧
  ((1 : Fin 2) ∈ C → g.st.pending = none ∧ g.st.simBlinded = none) ∧
  (((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C) →
    (g.st.simResp = none → g.st.used = g.st.serverUsed) ∧
    (∀ b, g.st.simResp = some b →
      g.st.used + 1 = g.st.serverUsed ∧ g.st.serverUsed ≤ g.st.allowed ∧
      g.st.pending.isSome = true ∧ g.st.simBlinded.isSome = true)) ∧
  (∀ sb, g.st.simBlinded = some sb → g.st.pending.isSome = true ∧
    sb.blindedMsg = F.encode d (sb.blind • F.generator d)) ∧
  (((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C) → ∀ x u y, g.st.h2 (x, u) = some y → x ∈ g.evalXs)

private noncomputable abbrev preH1 (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    List (List Bool) → (List Bool → Option (ZMod (F.order d))ˣ) →
      PMF (List Bool → Option (ZMod (F.order d))ˣ) :=
  RandomOracle.answerList fun _ => PMF.uniformOfFintype (ZMod (F.order d))ˣ

private noncomputable def idealUKernel (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (g : IdealGhost F d) : PMF (UnifiedState F d) :=
  (preH1 F d g.evalXs g.st.h1).bind fun h1' =>
    let mk (p : Option (List Bool × (ZMod (F.order d))ˣ)) : UnifiedState F d := {
      allowed := g.st.allowed, used := if (1 : Fin 2) ∈ C then g.st.used else 0,
      serverUsed := g.st.serverUsed, pending := p, resp := g.st.simResp, ready := g.st.ready,
      h1 := h1', h1Other := g.st.h1Other, h2 := g.st.h2, table := g.st.table }
    match g.st.pending with
    | none => PMF.pure (mk none)
    | some inp => match g.st.simBlinded with
      | some sb => PMF.pure (mk (some (inp, sb.blind)))
      | none => (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun rSim => mk (some (inp, rSim))

private theorem idealUKernel_sync (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (g : IdealGhost F d) :
    ((idealFnSync F C d g.st).bind fun st₁ => idealUKernel F C d { g with st := st₁ }) =
      idealUKernel F C d g := by
  unfold idealFnSync idealUKernel
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    cases hp : g.st.pending with
    | none => simp
    | some inp =>
      simp only [Option.isSome_some, ↓reduceIte]
      cases hb : g.st.simBlinded with
      | some _ => simp [hp, hb]
      | none =>
        simp only [sampleUnitElem, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
          PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
        pmf_swap

private theorem idealU_sync_inv (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (g : IdealGhost F d) (hinv : IdealUInv F C d g)
    {st₁ : IdealFnState F d} (hm : st₁ ∈ (idealFnSync F C d g.st).support) :
    IdealUInv F C d { g with st := st₁ } ∧
      (st₁.pending.isSome = true → st₁.simBlinded.isSome = true) := by
  unfold idealFnSync at hm
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, ↓reduceIte, PMF.mem_support_pure_iff] at hm; subst hm
    exact ⟨hinv, fun hp => by simp [(hinv.2.1 h1).1] at hp⟩
  · simp only [h1, ↓reduceIte] at hm
    cases hp : g.st.pending with
    | none =>
      simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        PMF.mem_support_pure_iff] at hm; subst hm
      refine ⟨⟨hinv.1, fun h => absurd h h1, fun h01 => ⟨(hinv.2.2.1 h01).1, fun b hb => by
        have := ((hinv.2.2.1 h01).2 b hb).2.2.1; simp [hp] at this⟩,
        (fun _ h => nomatch h), hinv.2.2.2.2⟩, fun h => by simp at h⟩
    | some inp =>
      simp only [hp, Option.isSome_some, ↓reduceIte] at hm
      cases hb : g.st.simBlinded with
      | some _ =>
        rw [hb, PMF.mem_support_pure_iff] at hm; subst hm
        exact ⟨hinv, fun _ => by simp [hb]⟩
      | none =>
        rw [hb, PMF.mem_support_map_iff] at hm; rcases hm with ⟨⟨r, w⟩, hrw, rfl⟩
        simp only [sampleUnitElem, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hrw
        rcases hrw with ⟨u, -, heq⟩; cases heq
        refine ⟨⟨hinv.1, fun h => absurd h h1, fun h01 => ⟨(hinv.2.2.1 h01).1, fun b hb' => by
          have := ((hinv.2.2.1 h01).2 b hb').2.2.2; simp [hb] at this⟩,
          (fun _ h => by cases h; exact ⟨by simp, rfl⟩), hinv.2.2.2.2⟩, fun _ => rfl⟩

private theorem idealUKernel_of_synced (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (g : IdealGhost F d)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    idealUKernel F C d g = (preH1 F d g.evalXs g.st.h1).map fun h1' => {
      allowed := g.st.allowed, used := if (1 : Fin 2) ∈ C then g.st.used else 0,
      serverUsed := g.st.serverUsed,
      pending := g.st.pending.bind fun inp => g.st.simBlinded.map fun sb => (inp, sb.blind),
      resp := g.st.simResp, ready := g.st.ready,
      h1 := h1', h1Other := g.st.h1Other, h2 := g.st.h2, table := g.st.table } := by
  unfold idealUKernel
  cases hp : g.st.pending with
  | none => rw [← PMF.bind_pure_comp]; rfl
  | some inp =>
    have := hsb (by simp [hp]); cases hb : g.st.simBlinded with
    | none => simp [hb] at this
    | some sb => rw [← PMF.bind_pure_comp]; rfl

private theorem bind_pure_eq_idealUKernel_map {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (g : IdealGhost F d)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (v : β) (u : ℕ) (hu : u = if (1 : Fin 2) ∈ C then g.st.used else 0) :
    (preH1 F d g.evalXs g.st.h1).bind (fun h1' => PMF.pure (v, ({
      allowed := g.st.allowed, used := u, serverUsed := g.st.serverUsed,
      pending := g.st.pending.bind fun inp => g.st.simBlinded.map fun sb => (inp, sb.blind),
      resp := g.st.simResp, ready := g.st.ready, h1 := h1', h1Other := g.st.h1Other,
      h2 := g.st.h2, table := g.st.table } : UnifiedState F d))) =
      (idealUKernel F C d g).map fun e' => (v, e') := by
  rw [idealUKernel_of_synced F C d g hsb, hu, PMF.map_comp]
  exact PMF.bind_pure_comp _ _

private theorem bind_map_eq_bind_idealUKernel {γ β : Type*} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (μ : PMF γ) (v : γ → β)
    (st : γ → IdealFnState F d) (evalXs : List (List Bool))
    (h1₀ : List Bool → Option (ZMod (F.order d))ˣ) (hh1 : ∀ z, (st z).h1 = h1₀)
    (hsb : ∀ z, (st z).pending.isSome = true → (st z).simBlinded.isSome = true)
    (u : γ → ℕ) (hu : ∀ z, u z = if (1 : Fin 2) ∈ C then (st z).used else 0) :
    (preH1 F d evalXs h1₀).bind (fun h1' => μ.map fun z => (v z, ({
      allowed := (st z).allowed, used := u z, serverUsed := (st z).serverUsed,
      pending := (st z).pending.bind fun inp => (st z).simBlinded.map fun sb => (inp, sb.blind),
      resp := (st z).simResp, ready := (st z).ready, h1 := h1', h1Other := (st z).h1Other,
      h2 := (st z).h2, table := (st z).table } : UnifiedState F d))) =
      μ.bind fun z =>
        (idealUKernel F C d { st := st z, evalXs := evalXs }).map fun e' => (v z, e') := by
  conv_rhs =>
    arg 2; ext z
    rw [idealUKernel_of_synced F C d { st := st z, evalXs := evalXs } (hsb z), hh1 z, ← hu z,
      PMF.map_comp]
  pmf_swap

private theorem idealU_step_ro_hashOut_honest (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (g : IdealGhost F d) (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (h2 : g.st.h2 (x, u) = none) (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) :
    (idealUKernel F C d g).bind
        (fun e => (unifiedROStep F outBits κ C d k false (.hashOut x u) e).map
          (Prod.map id Prod.fst)) =
      (idealFnROStep F outBits κ C d k (.hashOut x u) g.st).bind fun (v, st') =>
        (idealUKernel F C d { st := st', evalXs := x :: g.evalXs }).map fun e' => (v, e') := by
  rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
  simp only [Function.comp_def, unifiedROStep, idealFnROStep, stepH1Fn, h2, h0, h1, false_and,
    and_false, not_false_eq_true, Bool.false_eq_true, ↓reduceIte, idealFnSampleH2, PMF.map_bind,
    PMF.bind_map]
  let mkSt (h1'' : List Bool → Option (ZMod (F.order d))ˣ)
      (h2' : List Bool × List Bool → Option ℕ) : UnifiedState F d := {
    allowed := g.st.allowed, used := 0, serverUsed := g.st.serverUsed,
    pending := g.st.pending.bind fun inp => g.st.simBlinded.map fun sb => (inp, sb.blind),
    resp := g.st.simResp, ready := g.st.ready, h1 := h1'', h1Other := g.st.h1Other,
    h2 := h2', table := g.st.table }
  have hcollapse : ∀ (t : (ZMod (F.order d))ˣ) (h1'' : List Bool → Option (ZMod (F.order d))ˣ)
      (upd : ℕ → List Bool × List Bool → Option ℕ),
      ((if u == F.encode d ((k * t) • F.generator d) then
          (dyadicSample outBits κ).eval.map fun y =>
            (OPRFROValue.digest y, mkSt h1'' (upd y), true)
        else
          (dyadicSample outBits κ).eval.map fun y =>
            (OPRFROValue.digest y, mkSt h1'' (upd y), false)).map
        (Prod.map id Prod.fst)) =
      (dyadicSample outBits κ).eval.map fun y => (.digest y, mkSt h1'' (upd y)) :=
    fun t h1'' upd => by split_ifs <;> simp [PMF.map_comp, Function.comp_def]
  trans ((preH1 F d g.evalXs g.st.h1).bind fun h1' =>
      RandomOracle.answer (fun _ => PMF.uniformOfFintype (ZMod (F.order d))ˣ) x h1').bind
      fun (_, h1'') => (dyadicSample outBits κ).eval.map fun y =>
        (.digest y, mkSt h1'' (open Classical in Function.update g.st.h2 (x, u) (some y)))
  · rw [PMF.bind_bind]; congr 1; funext h1'; congr 1; funext ⟨t, h1''⟩
    exact hcollapse t h1'' _
  · rw [RandomOracle.answerList_bind_answer]
    have hker (h2') :=
      idealUKernel_of_synced F C d { st := { g.st with h2 := h2' }, evalXs := x :: g.evalXs } hsb
    simp only [hker, h1, ↓reduceIte, RandomOracle.answerList_cons, pmf_norm]
    pmf_swap

private theorem idealU_step_ro_hashOut_c0 (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (isBackdoor : Bool) (g : IdealGhost F d)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (h2 : g.st.h2 (x, u) = none) (h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C) :
    (idealUKernel F C d g).bind
        (fun e => (unifiedROStep F outBits κ C d k false (.hashOut x u) e).map
          (Prod.map id Prod.fst)) =
      (idealFnROStep F outBits κ C d k (.hashOut x u) g.st).bind fun (v, st') =>
        (idealUKernel F C d
          { st := st', evalXs := idealROXs F C isBackdoor (.hashOut x u) g.evalXs }).map
          fun e' => (v, e') := by
  rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
  simp only [Function.comp_def, unifiedROStep, idealFnROStep, stepH1Fn, h2, idealROXs, h01.1,
    h01.2, not_true_eq_false, not_false_eq_true, false_and, and_false, and_self, ↓reduceIte,
    idealFnSampleH2]
  by_cases he : F.isElem (d, u) = true
  · simp only [he, ↓reduceIte, pmf_norm]
    rw [← PMF.bind_bind, RandomOracle.answerList_bind_answer, PMF.bind_bind]
    congr 1; funext ⟨t, h1₁⟩; rw [PMF.bind_map]; simp only [Function.comp_def]
    exact bind_map_eq_bind_idealUKernel F C d _ (fun p : ℕ × _ => OPRFROValue.digest p.1)
      (fun p => { g.st with
        h1 := h1₁, table := p.2,
        h2 := open Classical in Function.update g.st.h2 (x, u) (some p.1) })
      g.evalXs h1₁ (fun _ => rfl) (fun _ => hsb) _ (fun _ => by simp [h01.2])
  · simp only [he, Bool.false_eq_true, ↓reduceIte, PMF.map_comp, PMF.bind_map,
      Function.comp_def]
    exact bind_map_eq_bind_idealUKernel F C d _ (fun y => OPRFROValue.digest y)
      (fun y => { g.st with h2 := open Classical in Function.update g.st.h2 (x, u) (some y) })
      g.evalXs g.st.h1 (fun _ => rfl) (fun _ => hsb) _ (fun _ => by simp [h01.2])

private theorem idealU_step_ro_hashOut_c1 (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (isBackdoor : Bool) (g : IdealGhost F d)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (h2 : g.st.h2 (x, u) = none) (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) :
    (idealUKernel F C d g).bind
        (fun e => (unifiedROStep F outBits κ C d k false (.hashOut x u) e).map
          (Prod.map id Prod.fst)) =
      (idealFnROStep F outBits κ C d k (.hashOut x u) g.st).bind fun (v, st') =>
        (idealUKernel F C d
          { st := st', evalXs := idealROXs F C isBackdoor (.hashOut x u) g.evalXs }).map
          fun e' => (v, e') := by
  rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
  simp only [Function.comp_def, unifiedROStep, idealFnROStep, stepH1Fn, h2, idealROXs, h0, h1,
    not_true_eq_false, not_false_eq_true, and_false, true_and,
    Bool.false_eq_true, ↓reduceIte, idealFnSampleH2, PMF.map_bind, PMF.bind_bind]
  rw [← PMF.bind_bind, RandomOracle.answerList_bind_answer, PMF.bind_bind]
  congr 1; funext ⟨t, h1₁⟩; rw [PMF.bind_map]; simp only [Function.comp_def]
  by_cases hcond : (u == F.encode d ((k * t) • F.generator d)) = true ∧ g.st.used < g.st.allowed
  · simp only [hcond.1, hcond.2, ↓reduceIte, PMF.map_comp, PMF.bind_map, Function.comp_def]
    exact bind_map_eq_bind_idealUKernel F C d _ (fun p : ℕ × _ => OPRFROValue.digest p.1)
      (fun p => { g.st with
        used := g.st.used + 1, h1 := h1₁, table := p.2,
        h2 := open Classical in Function.update g.st.h2 (x, u) (some p.1) })
      g.evalXs h1₁ (fun _ => rfl) (fun _ => hsb) _ (fun _ => by simp [h1])
  · (by_cases hu : (u == F.encode d ((k * t) • F.generator d)) = true <;>
      first
      | simp only [hu, eq_false (fun h => hcond ⟨hu, h⟩), ↓reduceIte]
      | simp only [hu, Bool.false_eq_true, ↓reduceIte]) <;>
    ( simp only [PMF.map_comp, PMF.bind_map, Function.comp_def]
      exact bind_map_eq_bind_idealUKernel F C d _ (fun y => OPRFROValue.digest y)
        (fun y => { g.st with
          h1 := h1₁, h2 := open Classical in Function.update g.st.h2 (x, u) (some y) })
        g.evalXs h1₁ (fun _ => rfl) (fun _ => hsb) _ (fun _ => by simp [h1]))

private theorem idealU_step_ro_hashOut (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (isBackdoor : Bool) (g : IdealGhost F d) (hinv : IdealUInv F C d g)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (hbd : isBackdoor = false → ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C) → False) :
    (idealUKernel F C d g).bind
        (fun e => (unifiedROStep F outBits κ C d k false (.hashOut x u) e).map
          (Prod.map id Prod.fst)) =
      (idealFnROStep F outBits κ C d k (.hashOut x u) g.st).bind fun (v, st') =>
        (idealUKernel F C d
          { st := st', evalXs := idealROXs F C isBackdoor (.hashOut x u) g.evalXs }).map
          fun e' => (v, e') := by
  cases h2 : g.st.h2 (x, u) with
  | some y =>
    rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
    simp only [Function.comp_def, unifiedROStep, idealFnROStep, h2, idealROXs, PMF.pure_map,
      PMF.pure_bind]
    by_cases hc : isBackdoor = true ∧ (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C
    · have hmem := hinv.2.2.2.2 ⟨hc.2.1, hc.2.2⟩ x u y h2
      simp only [hc.1, hc.2.1, hc.2.2, not_false_eq_true, and_self, ↓reduceIte]
      rw [idealUKernel_of_synced F C d { g with evalXs := x :: g.evalXs } hsb]
      simp only [hc.2.2, ↓reduceIte, PMF.map_comp, Function.comp_def, Prod.map, id_eq]
      dsimp only [preH1]
      rw [RandomOracle.answerList_of_mem _ hmem g.st.h1]
      exact PMF.bind_pure_comp _ _
    · simp only [hc, ↓reduceIte]
      exact bind_pure_eq_idealUKernel_map F C d g hsb _ _ rfl
  | none =>
    by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
    · exact idealU_step_ro_hashOut_c0 F outBits κ C d k x u isBackdoor g hsb h2 h01
    · by_cases h0 : (0 : Fin 2) ∉ C
      · by_cases h1 : (1 : Fin 2) ∈ C
        · exact idealU_step_ro_hashOut_c1 F outBits κ C d k x u isBackdoor g hsb h2 h0 h1
        · have hbd' : isBackdoor = true := by
            cases hb : isBackdoor with | true => rfl | false => exact absurd ⟨h0, h1⟩ (hbd hb)
          simpa only [idealROXs, hbd', h0, h1, not_false_eq_true, and_self, ↓reduceIte] using
            idealU_step_ro_hashOut_honest F outBits κ C d k x u g hsb h2 h0 h1
      · rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
        simp only [Function.comp_def, unifiedROStep, idealFnROStep, h2, idealROXs, h01, h0,
          false_and, and_false, ↓reduceIte, idealFnSampleH2, PMF.map_comp, PMF.bind_map]
        exact bind_map_eq_bind_idealUKernel F C d _ (fun y => OPRFROValue.digest y)
          (fun y => { g.st with h2 := open Classical in Function.update g.st.h2 (x, u) (some y) })
          g.evalXs g.st.h1 (fun _ => rfl) (fun _ => hsb) _ (fun _ => rfl)

private theorem idealU_step_ro (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (roQ : OPRFROQuery F)
    (isBackdoor : Bool) (g : IdealGhost F d) (hinv : IdealUInv F C d g)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (hbd : isBackdoor = false → ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C) → False) :
    (idealUKernel F C d g).bind (fun e => (unifiedROStep F outBits κ C d k false roQ e).map
        (Prod.map id Prod.fst)) =
      (idealFnROStep F outBits κ C d k roQ g.st).bind fun (v, st') =>
        (idealUKernel F C d { st := st', evalXs := idealROXs F C isBackdoor roQ g.evalXs }).map
          fun e' => (v, e') := by
  cases roQ with
  | hashOut x u => exact idealU_step_ro_hashOut F outBits κ C d k x u isBackdoor g hinv hsb hbd
  | hashGroup d' x =>
    rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
    by_cases hdd : d' = d
    · subst hdd
      simp only [Function.comp_def, unifiedROStep, stepH1Fn, ↓reduceIte, idealFnROStep,
        beq_self_eq_true, idealROXs, PMF.map_comp, PMF.bind_map]
      trans ((preH1 F d' g.evalXs g.st.h1).bind fun h1' =>
          RandomOracle.answer (fun _ => PMF.uniformOfFintype (ZMod (F.order d'))ˣ) x h1').map
          fun r =>
            (OPRFROValue.groupElem (F.encode d' (r.1 • F.generator d')),
              ({ allowed := g.st.allowed, used := if (1 : Fin 2) ∈ C then g.st.used else 0,
                 serverUsed := g.st.serverUsed,
                 pending := g.st.pending.bind fun inp =>
                   g.st.simBlinded.map fun sb => (inp, sb.blind),
                 resp := g.st.simResp, ready := g.st.ready, h1 := r.2, h1Other := g.st.h1Other,
                 h2 := g.st.h2, table := g.st.table } : UnifiedState F d'))
      · rw [PMF.map_bind]; rfl
      · rw [RandomOracle.answerList_bind_answer, PMF.map_bind]; congr 1; funext ⟨t, h1₁⟩
        rw [idealUKernel_of_synced F C d' { st := { g.st with h1 := h1₁ }, evalXs := g.evalXs } hsb]
        simp only [PMF.map_comp, Function.comp_def]
    · have hneq : (F.encDesc d' == F.encDesc d) = false :=
        Bool.eq_false_iff.mpr fun h => hdd (F.encDesc.injective (beq_iff_eq.mp h))
      simp only [Function.comp_def, unifiedROStep, hdd, ↓reduceIte, idealFnROStep, hneq,
        Bool.false_eq_true, idealROXs, PMF.map_comp, PMF.bind_map]
      exact bind_map_eq_bind_idealUKernel F C d _
        (fun p : List Bool × _ => OPRFROValue.groupElem p.1)
        (fun p => { g.st with h1Other := p.2 })
        g.evalXs g.st.h1 (fun _ => rfl) (fun _ => hsb) _ (fun _ => rfl)

private theorem idealU_step_net_deliverClient (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (b : List Bool)
    (g : IdealGhost F d) (hinv : IdealUInv F C d g)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (hsbNone : g.st.pending = none → g.st.simBlinded = none) :
    (idealUKernel F C d g).bind (fun e => unifiedUnflagged F outBits κ C d k false
        (.inr (.inr (.inl (.deliverToClient b)))) e) =
      (idealFnNetStep F outBits κ C d k (.deliverToClient b) g.st).bind fun (r, st') =>
        (idealUKernel F C d { g with st := st' }).map fun e' => (.inr (.inl r), e') := by
  rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
  cases hp : g.st.pending with
  | none =>
    simp only [Function.comp_def, unifiedUnflagged, unifiedStep, idealFnNetStep, hp, hsbNone hp,
      Option.bind_none, PMF.pure_map, PMF.pure_bind, idealUKernel_of_synced F C d g hsb,
      PMF.map_comp]
    exact (PMF.bind_pure_comp _ _).symm
  | some inp =>
    have := hsb (by simp [hp]); cases hb : g.st.simBlinded with
    | none => simp [hb] at this
    | some sb =>
      simp only [Function.comp_def, unifiedUnflagged, unifiedStep, idealFnNetStep,
        allowDeliverToClient, hp, hb, Option.bind_some, Option.map_some,
        Bool.and_eq_true, decide_eq_true_eq, and_assoc]
      by_cases hcond : (1 : Fin 2) ∉ C ∧
          (if (0 : Fin 2) ∈ C then true else g.st.simResp == some b) = true ∧
          F.isElem (d, b) = true
      · by_cases h0 : (0 : Fin 2) ∈ C
        · simp only [hcond.1, hcond.2.2, h0, not_false_eq_true, and_self, ↓reduceIte,
            PMF.map_comp, PMF.bind_map, idealUKernel, Function.comp_def, Prod.map, id_eq]
          pmf_swap
        · have hresp' : (g.st.simResp == some b) = true := by simpa [h0] using hcond.2.1
          have hresp : g.st.simResp = some b := beq_iff_eq.mp hresp'
          have hlt : g.st.used < g.st.allowed := by
            obtain ⟨h1, h2, -⟩ := (hinv.2.2.1 ⟨h0, hcond.1⟩).2 b hresp; omega
          simp only [hcond.1, hresp', hcond.2.2, h0, hlt, not_false_eq_true, and_self,
            ↓reduceIte, PMF.map_comp, PMF.bind_map, idealUKernel, Function.comp_def,
            Prod.map, id_eq]
          pmf_swap
      · simp only [hcond, ↓reduceIte, PMF.pure_map, PMF.pure_bind]
        rw [idealUKernel_of_synced]
        · simp only [hp, hb, Option.bind_some, Option.map_some, PMF.map_comp, Function.comp_def,
            Prod.map, id_eq]
          exact PMF.bind_pure_comp _ _
        · exact hsb

private theorem idealU_step_net (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (netQ : OPRFNetQ)
    (g : IdealGhost F d) (hinv : IdealUInv F C d g)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    (idealUKernel F C d g).bind (fun e => unifiedUnflagged F outBits κ C d k false
        (.inr (.inr (.inl netQ))) e) =
      (idealFnNetStep F outBits κ C d k netQ g.st).bind fun (r, st') =>
        (idealUKernel F C d { g with st := st' }).map fun e' => (.inr (.inl r), e') := by
  have hsbNone : g.st.pending = none → g.st.simBlinded = none := fun hp => by
    cases hb : g.st.simBlinded with
    | none => rfl
    | some sb => have := (hinv.2.2.2.1 sb hb).1; simp [hp] at this
  have hmap : Option.map
      (fun p : List Bool × (ZMod (F.order d))ˣ => F.encode d (p.2 • F.generator d))
      (g.st.pending.bind fun inp => g.st.simBlinded.map fun sb => (inp, sb.blind)) =
      Option.map (·.blindedMsg) g.st.simBlinded := by
    cases hp : g.st.pending with
    | none => simp [hsbNone hp]
    | some inp =>
      have := hsb (by simp [hp]); cases hb : g.st.simBlinded with
      | none => simp [hb] at this
      | some sb => simp [(hinv.2.2.2.1 sb hb).2]
  cases netQ with
  | deliverToClient b =>
    exact idealU_step_net_deliverClient F outBits κ C d k b g hinv hsb hsbNone
  | readParams | readResponse =>
    rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
    simp only [Function.comp_def, unifiedUnflagged, unifiedStep, idealFnNetStep, PMF.pure_map,
      PMF.pure_bind]
    exact bind_pure_eq_idealUKernel_map F C d g hsb _ _ rfl
  | readBlinded =>
    rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
    simp only [Function.comp_def, unifiedUnflagged, unifiedStep, idealFnNetStep, hmap,
      PMF.pure_map, PMF.pure_bind]
    exact bind_pure_eq_idealUKernel_map F C d g hsb _ _ rfl
  | deliverToServer a =>
    rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
    simp only [Function.comp_def, unifiedUnflagged, unifiedStep, idealFnNetStep,
      allowDeliverToServer, hmap, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    by_cases h1 : (1 : Fin 2) ∈ C <;> (
      simp only [h1, ↓reduceIte]
      split_ifs <;> (
        simp only [PMF.pure_map, PMF.pure_bind, Prod.map, id_eq]
        rw [idealUKernel_of_synced]
        · simp only [h1, ↓reduceIte, PMF.map_comp, Function.comp_def]
          exact PMF.bind_pure_comp _ _
        · exact hsb))

private theorem idealU_step_serverEval_synced (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (inp : List Bool)
    (g : IdealGhost F d) (hi : (0 : Fin 2) ∉ C)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    (idealUKernel F C d g).bind
        (fun e => unifiedUnflagged F outBits κ C d k false (.inl (0, .serverEval inp)) e) =
      (idealGhostHandler F outBits κ C d k (.inl (0, .serverEval inp)) g).bind fun y =>
        (idealUKernel F C d y.2).map fun e' => (y.1, e') := by
  rw [idealUKernel_of_synced F C d g hsb, PMF.bind_map]
  simp only [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, stepH1Fn,
    hi, ↓reduceIte, not_false_eq_true, true_and, pmf_norm]
  rw [← PMF.bind_bind, RandomOracle.answerList_bind_answer]
  have hker (tab') := idealUKernel_of_synced F C d
    { st := { g.st with table := tab' }, evalXs := inp :: g.evalXs } hsb
  simp only [hker, RandomOracle.answerList_cons, pmf_norm]
  pmf_swap

private theorem idealU_step_inl_serverEval (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (inp : List Bool)
    (g : IdealGhost F d) (hi : (0 : Fin 2) ∉ C) :
    (idealUKernel F C d g).bind
        (fun e => unifiedUnflagged F outBits κ C d k false (.inl (0, .serverEval inp)) e) =
      (idealGhostHandler F outBits κ C d k (.inl (0, .serverEval inp)) g).bind fun y =>
        (idealUKernel F C d y.2).map fun e' => (y.1, e') := by
  cases hp : g.st.pending with
  | none =>
    exact idealU_step_serverEval_synced F outBits κ C d k inp g hi (fun h => by simp [hp] at h)
  | some inp₀ => cases hb : g.st.simBlinded with
    | some sb =>
      exact idealU_step_serverEval_synced F outBits κ C d k inp g hi (fun _ => by simp [hb])
    | none =>
      simp only [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, stepH1Fn, hi,
        ↓reduceIte, not_false_eq_true, true_and, idealUKernel, hp, hb, pmf_norm]
      conv_lhs => arg 2; ext h1'; rw [PMF.bind_comm]
      rw [← PMF.bind_bind, RandomOracle.answerList_bind_answer]
      simp only [RandomOracle.answerList_cons, pmf_norm]
      pmf_swap

private theorem idealU_step_inl_client (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x : OPRFInput)
    (g : IdealGhost F d) (hinv : IdealUInv F C d g) (hi : (1 : Fin 2) ∉ C) :
    (idealUKernel F C d g).bind
        (fun e => unifiedUnflagged F outBits κ C d k false (.inl (1, x)) e) =
      (idealGhostHandler F outBits κ C d k (.inl (1, x)) g).bind fun y =>
        (idealUKernel F C d y.2).map fun e' => (y.1, e') := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  cases x with
  | params | serverEval _ | allow =>
    simp [unifiedUnflagged, unifiedStep, h10, idealGhostHandler, idealFnHandler, hi,
      ← PMF.bind_pure_comp, Function.comp_def]
  | poll =>
    simp only [unifiedUnflagged, unifiedStep, h10, idealGhostHandler, idealFnHandler, hi,
      ↓reduceIte, PMF.pure_map, PMF.pure_bind, idealUKernel, PMF.bind_bind, PMF.map_bind]
    congr 1; funext h1'; cases g.st.pending with
    | none => simp
    | some _ => cases g.st.simBlinded <;> simp [Function.comp_def, ← PMF.bind_pure_comp]
  | eval inp =>
    cases hp : g.st.pending with
    | some _ =>
      simp only [unifiedUnflagged, unifiedStep, h10, hp, idealGhostHandler, idealFnHandler, hi,
        Option.isNone_some, ↓reduceIte, PMF.pure_map, PMF.pure_bind, idealUKernel,
        PMF.bind_bind, PMF.map_bind]
      congr 1; funext h1'
      cases g.st.simBlinded <;> simp [Function.comp_def, ← PMF.bind_pure_comp]
    | none =>
      have hsb : g.st.simBlinded = none := by
        cases hb : g.st.simBlinded with
        | none => rfl
        | some sb => have := (hinv.2.2.2.1 sb hb).1; simp [hp] at this
      simp only [unifiedUnflagged, unifiedStep, h10, hp, hsb, idealGhostHandler, idealFnHandler,
        stepH1Fn, hi, Option.isNone_none, not_false_eq_true, and_self, ↓reduceIte,
        PMF.pure_map, PMF.pure_bind, idealUKernel, PMF.bind_bind, PMF.map_bind,
        RandomOracle.answerList_cons]
      rw [← PMF.bind_bind, RandomOracle.answerList_bind_answer, PMF.bind_bind]
      congr 1; funext ⟨_, h1₁⟩
      simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]; rfl

private theorem idealU_step_inl (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (i : Fin 2) (x : OPRFInput)
    (g : IdealGhost F d) (hinv : IdealUInv F C d g) :
    (idealUKernel F C d g).bind
        (fun e => unifiedUnflagged F outBits κ C d k false (.inl (i, x)) e) =
      (idealGhostHandler F outBits κ C d k (.inl (i, x)) g).bind fun y =>
        (idealUKernel F C d y.2).map fun e' => (y.1, e') := by
  by_cases hi : i ∈ C
  · by_cases h0 : i = 0
    · subst h0; cases x <;>
        simp [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, hi,
          ← PMF.bind_pure_comp, Function.comp_def]
    · have h1 : i = 1 := by omega
      subst h1; cases x <;>
        simp [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, hi,
          ← PMF.bind_pure_comp, Function.comp_def]
  · by_cases h0 : i = 0
    · subst h0; cases x with
      | params | eval _ | poll =>
        simp [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, hi,
          ← PMF.bind_pure_comp, Function.comp_def]
      | allow =>
        simp only [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, hi, ↓reduceIte,
          PMF.pure_map, PMF.pure_bind, idealUKernel, PMF.bind_bind, PMF.map_bind]
        congr 1; funext h1'; cases g.st.pending with
        | none => simp
        | some _ =>
          cases g.st.simBlinded <;> simp [Function.comp_def, ← PMF.bind_pure_comp]
      | serverEval inp => exact idealU_step_inl_serverEval F outBits κ C d k inp g hi
    · have h1 : i = 1 := by omega
      subst h1; exact idealU_step_inl_client F outBits κ C d k x g hinv hi

private theorem idealU_step (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (g : IdealGhost F d) (hinv : IdealUInv F C d g) :
    (idealUKernel F C d g).bind (fun e => unifiedUnflagged F outBits κ C d k false q e) =
      (idealGhostHandler F outBits κ C d k q g).bind fun y =>
        (idealUKernel F C d y.2).map fun e' => (y.1, e') := by
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact idealU_step_inl F outBits κ C d k i x g hinv
  · simp [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, ← PMF.bind_pure_comp,
      Function.comp_def]
  · rw [← idealUKernel_sync F C d g, PMF.bind_bind]
    simp only [idealGhostHandler, idealFnHandler, PMF.map_bind, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun st₁ hm₁ => ?_
    obtain ⟨hinv₁, hsb₁⟩ := idealU_sync_inv F C d g hinv hm₁
    simpa only [PMF.map_bind, PMF.bind_map, Function.comp_def] using
      idealU_step_net F outBits κ C d k netQ { g with st := st₁ } hinv₁ hsb₁
  · by_cases hi : i ∈ C
    · rw [← idealUKernel_sync F C d g, PMF.bind_bind]
      simp only [idealGhostHandler, idealFnHandler, hi, ↓reduceIte, unifiedUnflagged, unifiedStep,
        PMF.map_bind, PMF.bind_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun st₁ hm₁ => ?_
      obtain ⟨hinv₁, hsb₁⟩ := idealU_sync_inv F C d g hinv hm₁
      have hbd : ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C) → False := fun ⟨h0, h1⟩ => by
        fin_cases i <;> [exact h0 hi; exact h1 hi]
      have hro := idealU_step_ro F outBits κ C d k roQ false { g with st := st₁ } hinv₁ hsb₁
        (fun _ => hbd)
      have hxs : idealROXs F C false roQ g.evalXs = g.evalXs := by cases roQ <;> simp [idealROXs]
      simp only [hxs] at hro
      have hwrap := congrArg (PMF.map (Prod.map (fun v => (.inr (.inr (.inl (some v))) :
        RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))) id)) hro
      simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def] at hwrap ⊢
      exact hwrap
    · simp [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, hi,
        ← PMF.bind_pure_comp, Function.comp_def]
  · rw [← idealUKernel_sync F C d g, PMF.bind_bind]
    simp only [idealGhostHandler, idealFnHandler, unifiedUnflagged, unifiedStep, PMF.map_bind,
      PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun st₁ hm₁ => ?_
    obtain ⟨hinv₁, hsb₁⟩ := idealU_sync_inv F C d g hinv hm₁
    have hro := idealU_step_ro F outBits κ C d k roQ true { g with st := st₁ } hinv₁ hsb₁
      (fun h => by cases h)
    have hwrap := congrArg (PMF.map (Prod.map (fun v => (.inr (.inr (.inr v)) :
      RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))) id)) hro
    simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def] at hwrap ⊢
    exact hwrap

private theorem idealU_keep_ro_hashOut (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (isBackdoor : Bool) (g : IdealGhost F d) (hinv : IdealUInv F C d g)
    {v : OPRFROValue} {st' : IdealFnState F d}
    (hro : (v, st') ∈ (idealFnROStep F outBits κ C d k (.hashOut x u) g.st).support)
    (hbd : isBackdoor = false → ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C) → False) :
    IdealUInv F C d { st := st', evalXs := idealROXs F C isBackdoor (.hashOut x u) g.evalXs } := by
  dsimp only [idealFnROStep] at hro; cases h2 : g.st.h2 (x, u) with
  | some _ =>
    rw [h2, PMF.mem_support_pure_iff] at hro; cases hro
    refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, fun h01 x' u' y' h => ?_⟩
    dsimp only [idealROXs]
    split_ifs <;> [exact List.mem_cons_of_mem _ (hinv.2.2.2.2 h01 x' u' y' h);
      exact hinv.2.2.2.2 h01 x' u' y' h]
  | none =>
    rw [h2] at hro; dsimp only at hro
    by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
    · simp only [h01.1, h01.2, not_false_eq_true, and_self, ↓reduceIte] at hro
      by_cases he : F.isElem (d, u) = true
      · simp only [he, ↓reduceIte, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hro
        rcases hro with ⟨_, -, _, -, heq⟩; cases heq
        exact ⟨hinv.1, hinv.2.1, fun h => absurd h01.1 h.1, hinv.2.2.2.1,
          fun h => absurd h01.1 h.1⟩
      · simp only [he, Bool.false_eq_true, ↓reduceIte, idealFnSampleH2,
          PMF.mem_support_map_iff] at hro
        rcases hro with ⟨_, -, heq⟩; cases heq
        exact ⟨hinv.1, hinv.2.1, fun h => absurd h01.1 h.1, hinv.2.2.2.1,
          fun h => absurd h01.1 h.1⟩
    · simp only [h01, ↓reduceIte] at hro
      by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
      · simp only [h10.1, h10.2, not_false_eq_true, and_self, ↓reduceIte,
          PMF.mem_support_bind_iff] at hro
        rcases hro with ⟨_, -, hm⟩
        split_ifs at hm
        · rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, -, heq⟩; cases heq
          exact ⟨hinv.1, hinv.2.1, fun h => absurd h10.2 h.2, hinv.2.2.2.1,
            fun h => absurd h10.2 h.2⟩
        all_goals (
          unfold idealFnSampleH2 at hm; rw [PMF.mem_support_map_iff] at hm
          rcases hm with ⟨_, -, heq⟩; cases heq
          exact ⟨hinv.1, hinv.2.1, fun h => absurd h10.2 h.2, hinv.2.2.2.1,
            fun h => absurd h10.2 h.2⟩)
      · simp only [h10, ↓reduceIte, idealFnSampleH2, PMF.mem_support_map_iff] at hro
        rcases hro with ⟨_, -, heq⟩; cases heq
        refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, fun h01' x' u' y' h => ?_⟩
        have hbd' : isBackdoor = true := by
          cases hb : isBackdoor with | true => rfl | false => exact absurd h01' (hbd hb)
        simp only [idealROXs, hbd', h01'.1, h01'.2]
        dsimp only at h; by_cases hp : (x', u') = (x, u)
        · cases hp; exact List.mem_cons_self
        · rw [Function.update_of_ne hp] at h
          exact List.mem_cons_of_mem _ (hinv.2.2.2.2 h01' x' u' y' h)

private theorem idealU_keep_ro (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (roQ : OPRFROQuery F)
    (isBackdoor : Bool) (g : IdealGhost F d) (hinv : IdealUInv F C d g)
    {v : OPRFROValue} {st' : IdealFnState F d}
    (hro : (v, st') ∈ (idealFnROStep F outBits κ C d k roQ g.st).support)
    (hbd : isBackdoor = false → ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C) → False) :
    IdealUInv F C d { st := st', evalXs := idealROXs F C isBackdoor roQ g.evalXs } := by
  cases roQ with
  | hashGroup d' x =>
    dsimp only [idealFnROStep] at hro; split_ifs at hro <;>
      (rw [PMF.mem_support_map_iff] at hro; rcases hro with ⟨_, -, heq⟩; cases heq; exact hinv)
  | hashOut x u =>
    exact idealU_keep_ro_hashOut F outBits κ C d k x u isBackdoor g hinv hro hbd

private theorem idealU_keep_net_deliverClient (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (b : List Bool)
    (g : IdealGhost F d) (hinv : IdealUInv F C d g)
    {r : OPRFNetR F.Desc} {st' : IdealFnState F d}
    (hnet : (r, st') ∈ (idealFnNetStep F outBits κ C d k (.deliverToClient b) g.st).support) :
    IdealUInv F C d { g with st := st' } := by
  dsimp only [idealFnNetStep] at hnet
  cases hb : g.st.simBlinded with
  | none => rw [hb, PMF.mem_support_pure_iff] at hnet; cases hnet; exact hinv
  | some sb =>
    rw [hb] at hnet; dsimp only [allowDeliverToClient, Bool.and_eq_true, decide_eq_true_eq,
      and_assoc] at hnet
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte] at hnet; split_ifs at hnet with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        cases hp : g.st.pending with
        | none => have := (hinv.2.2.2.1 sb hb).1; simp [hp] at this
        | some inp =>
          simp only [hp, PMF.mem_support_map_iff] at hnet
          rcases hnet with ⟨_, -, heq⟩; cases heq
          exact ⟨hinv.1, fun h => absurd h hcond.1.1, fun h => absurd h0 h.1,
            (fun _ h => nomatch h), fun h => absurd h0 h.1⟩
      · rw [PMF.mem_support_pure_iff] at hnet; cases hnet; exact hinv
    · simp only [h0, ↓reduceIte] at hnet; split_ifs at hnet with hcond hlt
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        cases hp : g.st.pending with
        | none => have := (hinv.2.2.2.1 sb hb).1; simp [hp] at this
        | some inp =>
          obtain ⟨h1, -, -⟩ := (hinv.2.2.1 ⟨h0, hcond.1.1⟩).2 b hcond.1.2
          simp only [hp, PMF.mem_support_map_iff] at hnet
          rcases hnet with ⟨_, -, heq⟩; cases heq
          exact ⟨fun h => absurd h h0, fun h => absurd h hcond.1.1,
            fun _ => ⟨fun _ => h1, (fun _ h => nomatch h)⟩, (fun _ h => nomatch h), hinv.2.2.2.2⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        obtain ⟨h1, h2, -⟩ := (hinv.2.2.1 ⟨h0, hcond.1.1⟩).2 b hcond.1.2
        omega
      · rw [PMF.mem_support_pure_iff] at hnet; cases hnet; exact hinv

private theorem idealU_keep_net (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (netQ : OPRFNetQ)
    (g : IdealGhost F d) (hinv : IdealUInv F C d g)
    {r : OPRFNetR F.Desc} {st' : IdealFnState F d}
    (hnet : (r, st') ∈ (idealFnNetStep F outBits κ C d k netQ g.st).support) :
    IdealUInv F C d { g with st := st' } := by
  cases netQ with
  | readParams | readBlinded | readResponse =>
    rw [idealFnNetStep, PMF.mem_support_pure_iff] at hnet; cases hnet; exact hinv
  | deliverToServer a =>
    dsimp only [idealFnNetStep, allowDeliverToServer, Bool.and_eq_true, decide_eq_true_eq,
      and_assoc] at hnet
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte] at hnet; split_ifs at hnet with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hcond
        rw [PMF.mem_support_pure_iff] at hnet; cases hnet
        exact ⟨fun h0 => absurd h0 hcond.1, hinv.2.1, fun h => absurd h1 h.2,
          hinv.2.2.2.1, hinv.2.2.2.2⟩
      · rw [PMF.mem_support_pure_iff] at hnet; cases hnet; exact hinv
    · simp only [h1, ↓reduceIte] at hnet; split_ifs at hnet with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
          beq_iff_eq, and_assoc] at hcond
        rcases hcond with ⟨h0', hlt', hnone, hmap, -⟩
        rw [PMF.mem_support_pure_iff] at hnet; cases hnet
        refine ⟨fun h0 => absurd h0 h0', hinv.2.1, fun h01 => ?_, hinv.2.2.2.1, hinv.2.2.2.2⟩
        cases hb : g.st.simBlinded with
        | none => simp [hb] at hmap
        | some sb =>
          refine ⟨(fun h => nomatch h), fun b hb' => ?_⟩
          cases hb'
          exact ⟨by rw [(hinv.2.2.1 h01).1 hnone], hlt',
            (hinv.2.2.2.1 sb hb).1, by simp⟩
      · rw [PMF.mem_support_pure_iff] at hnet; cases hnet; exact hinv
  | deliverToClient b =>
    exact idealU_keep_net_deliverClient F outBits κ C d k b g hinv hnet

private theorem idealU_keep_inl (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (i : Fin 2) (x : OPRFInput)
    (g : IdealGhost F d) (hinv : IdealUInv F C d g) {r : Option (OPRFOutput F.Desc)}
    {st' : IdealFnState F d}
    (hm : (r, st') ∈ (idealFnHandler F outBits κ C d k (.inl (i, x)) g.st).support) :
    IdealUInv F C d { st := st', evalXs := match x with
      | .serverEval inp => if i = 0 ∧ (0 : Fin 2) ∉ C then inp :: g.evalXs else g.evalXs
      | .eval inp =>
        if i = 1 ∧ (1 : Fin 2) ∉ C ∧ g.st.pending.isNone then inp :: g.evalXs else g.evalXs
      | _ => g.evalXs } := by
  by_cases hi : i ∈ C
  · simp only [idealFnHandler, hi, ↓reduceIte, PMF.mem_support_pure_iff] at hm; cases hm
    by_cases h0 : i = 0
    · subst h0; cases x <;> simpa [hi] using hinv
    · have h1 : i = 1 := by omega
      subst h1; cases x <;> simpa [hi] using hinv
  · by_cases h0 : i = 0
    · subst h0; cases x with
      | params | eval _ | poll =>
        simp only [idealFnHandler, hi, ↓reduceIte, PMF.mem_support_pure_iff] at hm
        cases hm; simpa using hinv
      | allow =>
        simp only [idealFnHandler, hi, ↓reduceIte, PMF.mem_support_pure_iff] at hm; cases hm
        refine ⟨hinv.1, hinv.2.1, fun h01 => ⟨(hinv.2.2.1 h01).1, fun b hb => ?_⟩,
          hinv.2.2.2.1, hinv.2.2.2.2⟩
        obtain ⟨h1, h2, rest⟩ := (hinv.2.2.1 h01).2 b hb; exact ⟨h1, Nat.le_succ_of_le h2, rest⟩
      | serverEval inp =>
        simp only [idealFnHandler, hi, ↓reduceIte, PMF.mem_support_map_iff] at hm
        rcases hm with ⟨_, -, heq⟩; cases heq
        simp only [hi, not_false_eq_true, and_self, ↓reduceIte]
        exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1,
          fun h01 x u y h => List.mem_cons_of_mem _ (hinv.2.2.2.2 h01 x u y h)⟩
    · have h1 : i = 1 := by omega
      subst h1; cases x with
      | params | poll | serverEval _ | allow =>
        simp only [idealFnHandler, hi, h0, ↓reduceIte, PMF.mem_support_pure_iff] at hm
        cases hm; simpa [h0] using hinv
      | eval inp =>
        cases hp : g.st.pending with
        | some _ =>
          simp only [idealFnHandler, hi, h0, hp, ↓reduceIte, PMF.mem_support_pure_iff] at hm
          cases hm
          simpa only [Fin.isValue, Option.isNone_some, Bool.false_eq_true, and_false,
            ↓reduceIte] using hinv
        | none =>
          simp only [idealFnHandler, hi, h0, hp, ↓reduceIte, PMF.mem_support_pure_iff] at hm
          cases hm; simp only [hi, Option.isNone_none, not_false_eq_true, and_self, ↓reduceIte]
          refine ⟨hinv.1, fun h => absurd h hi, fun h01 => ⟨(hinv.2.2.1 h01).1, fun b hb => ?_⟩,
            fun sb hb => ?_,
            fun h01 x u y h => List.mem_cons_of_mem _ (hinv.2.2.2.2 h01 x u y h)⟩
          · have := ((hinv.2.2.1 h01).2 b hb).2.2.1; simp [hp] at this
          · have := (hinv.2.2.2.1 sb hb).1; simp [hp] at this

private theorem idealU_keep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (g : IdealGhost F d) (hinv : IdealUInv F C d g)
    (y : OPRFExecSpec F q × IdealGhost F d)
    (hy : y ∈ (idealGhostHandler F outBits κ C d k q g).support) :
    IdealUInv F C d y.2 := by
  rw [idealGhostHandler, PMF.mem_support_map_iff] at hy; rcases hy with ⟨⟨_, st'⟩, hm, rfl⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · cases x <;> exact idealU_keep_inl F outBits κ C d k i _ g hinv hm
  · rw [idealFnHandler, PMF.mem_support_pure_iff] at hm; cases hm; exact hinv
  · simp only [idealFnHandler, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hm
    rcases hm with ⟨st₁, hst₁, ⟨_, st₂⟩, hnet, heq⟩; cases heq
    exact idealU_keep_net F outBits κ C d k netQ _ (idealU_sync_inv F C d g hinv hst₁).1 hnet
  · by_cases hi : i ∈ C
    · simp only [idealFnHandler, hi, ↓reduceIte, PMF.mem_support_bind_iff,
        PMF.mem_support_map_iff] at hm
      rcases hm with ⟨st₁, hst₁, ⟨_, st₂⟩, hro, heq⟩; cases heq
      have hbd : ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C) → False := fun ⟨h0, h1⟩ => by
        fin_cases i <;> [exact h0 hi; exact h1 hi]
      have hres := idealU_keep_ro F outBits κ C d k roQ false _
        (idealU_sync_inv F C d g hinv hst₁).1 hro (fun _ => hbd)
      have hxs : idealROXs F C false roQ g.evalXs = g.evalXs := by cases roQ <;> simp [idealROXs]
      simpa only [hxs] using hres
    · simp only [idealFnHandler, hi, ↓reduceIte, PMF.mem_support_pure_iff] at hm
      cases hm; exact hinv
  · simp only [idealFnHandler, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hm
    rcases hm with ⟨st₁, hst₁, ⟨_, st₂⟩, hro, heq⟩; cases heq
    exact idealU_keep_ro F outBits κ C d k roQ true _
      (idealU_sync_inv F C d g hinv hst₁).1 hro (fun h => by cases h)

/-- **Universal flagged ideal execution:** for every `C`, `d`, and `k`, `idealFnHandler` has the
exact same output law as `withBadFlag (unifiedStep F outBits κ C d k false)`. -/
theorem eval_idealFn_eq_unified (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) {α : Type}
    (P : ProbOracleComp (OPRFExecSpec F) α) :
    (ProbOracleComp.runWith (idealFnHandler F outBits κ C d k) P {}).map Prod.fst =
      (ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ C d k false))
        P ({}, false)).map Prod.fst := by
  have hdrop : (ProbOracleComp.runWith (idealGhostHandler F outBits κ C d k) P {}).map Prod.fst =
      (ProbOracleComp.runWith (idealFnHandler F outBits κ C d k) P {}).map Prod.fst :=
    ProbOracleComp.runWith_map_fst_of_invariant _ _ (fun g : IdealGhost F d => g.st)
      (fun _ => True) (fun _ _ _ _ _ _ => trivial)
      (fun q g _ => by
        simp only [idealGhostHandler, PMF.map_comp]
        have hid : (fun p : OPRFExecSpec F q × IdealFnState F d => (p.1, p.2)) = id := by
          funext ⟨_, _⟩; rfl
        exact (congrArg (PMF.map · _) hid).trans (PMF.map_id _)) P {} trivial
  have hker := congrArg (PMF.map Prod.fst)
    (ProbOracleComp.runWith_simulation_of_invariant
      (idealGhostHandler F outBits κ C d k) (unifiedUnflagged F outBits κ C d k false)
      (idealUKernel F C d) (IdealUInv F C d)
      (fun q g hg _ _ hy => idealU_keep F outBits κ C d k q g hg _ hy)
      (fun q g hg => (idealU_step F outBits κ C d k q g hg).symm)
      P {} ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨fun _ => rfl, (fun _ h => nomatch h)⟩,
        (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩)
  have hconst : ∀ y : α × IdealGhost F d,
      ((idealUKernel F C d y.2).map fun s₁ => (y.1, s₁)).map Prod.fst = PMF.pure y.1 := fun y => by
    rw [PMF.map_comp, ← PMF.bind_pure_comp]; dsimp only [Function.comp_def]
    exact PMF.bind_const _ _
  simp only [PMF.map_bind, hconst] at hker
  have hinit : idealUKernel F C d {} = PMF.pure {} := by
    simp only [idealUKernel, preH1, RandomOracle.answerList, PMF.pure_bind, ite_self]
  have hker' : (ProbOracleComp.runWith (idealGhostHandler F outBits κ C d k) P {}).map Prod.fst =
      (ProbOracleComp.runWith (unifiedUnflagged F outBits κ C d k false) P {}).map Prod.fst := by
    change ((ProbOracleComp.runWith (idealGhostHandler F outBits κ C d k) P {}).bind
      fun a => PMF.pure a.1) = _
    rw [hker, hinit, PMF.pure_bind]
  have hflag := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_withBadFlag_map_fst
    (unifiedStep F outBits κ C d k false) (unifiedUnflagged F outBits κ C d k false)
    (fun _ _ => rfl) P {} false)
  rw [PMF.map_comp] at hflag
  rw [← hdrop, hker', ← hflag]; rfl

end Cslib.Crypto.Protocols.UC.OPRF
