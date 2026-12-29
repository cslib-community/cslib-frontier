/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.OfDolevStrong
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Randomized Circuit-Family SFE over Threshold Dolev–Strong Tests

Covers all exported declarations of `RandSFE.OfDolevStrong`:
* positive concrete/asymptotic/`Profile.execCut` realizations, port round-trips, slot expansions,
  `n = 0` / `n = 1` / `∅` / `Finset.univ` boundaries, non-downward-closed `{1}` at `n = 3, t = 1`,
  and non-steady above-threshold `ExecCap` + closed `IsPPT` output laws for both
  `randSFEProtocolOfDolevStrong` and commitment-free `randSFEProtocolOfDolevStrongBitOT`;
* negative/sharpness witnesses: threshold rejection, `#10521` echo-doubling `Profile.execCut`
  separation for both hybrids, premature-output refutation for both hybrids, `n = 1`
  hidden-randomness sharpness witnesses (`advantage ≥ 1/2` for premature and delivery-gated
  deterministic protocols vs advantage `0`), and 3-party single-share / `coinFlip3` witnesses.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCRandSFEDolevStrong

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.DolevStrong Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Growing `n`-party randomized circuit family and hidden-randomness witness -/

private abbrev rotWidth (κ : ℕ) : ℕ := κ + 1
private abbrev rotOut (κ : ℕ) : ℕ := 2 * (κ + 1)

private def randRotWire (n w u : ℕ) : ℕ :=
  let i := u / (2 * w)
  let j := u % (2 * w)
  if j < w then n * w + j else (i + 1) % n * w + (j - w)

private def randRotFamily (n : ℕ) [NeZero n] (κ : ℕ) :
    Circuit Boolean.signature (n * rotWidth κ + rotWidth κ) (n * rotOut κ) :=
  Circuit.wiring _ fun u => ⟨randRotWire n (κ + 1) u.val, by
    have hn : 0 < n := NeZero.pos n
    dsimp only [randRotWire, rotWidth]
    split_ifs with h
    · exact Nat.add_lt_add_left h _
    · have hmod : (u.val / (2 * (κ + 1)) + 1) % n < n := Nat.mod_lt _ hn
      have hj : u.val % (2 * (κ + 1)) < 2 * (κ + 1) := Nat.mod_lt _ (by omega)
      have hmul : ((u.val / (2 * (κ + 1)) + 1) % n + 1) * (κ + 1) ≤ n * (κ + 1) :=
        Nat.mul_le_mul_right _ hmod
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega⟩

private theorem computable_rotWidth : ComputableInPolyTime rotWidth encUnary encUnary := by
  unfold rotWidth
  realize_ppt

private theorem computable_randRotFamily_code (n : ℕ) [NeZero n] :
    ComputableInPolyTime (fun κ => (randRotFamily n κ).code) encUnary Boolean.encCode := by
  have h : ComputableInPolyTime (fun κ : ℕ => (([] : List (Boolean.Op × List ℕ)),
      (List.range (n * (2 * (κ + 1)))).map (randRotWire n (κ + 1)))) encUnary Boolean.encCode := by
    unfold randRotWire
    realize_ppt
  exact h.of_enc_eq fun κ => congrArg Boolean.encCode (Circuit.code_wiring_eq_map fun _ => rfl)

private theorem polynomiallyBounded_rotCap3 :
    PolynomiallyBounded (gmwCircuitFamilyCap 3 (fun κ => rotWidth κ + rotWidth κ) rotOut
      (xorRandCircuit 3 rotWidth rotWidth rotOut (randRotFamily 3))) := by
  have hw : ComputableInPolyTime (fun κ => rotWidth κ + rotWidth κ) encUnary encUnary := by
    have := computable_rotWidth
    realize_ppt
  exact polynomiallyBounded_gmwCircuitFamilyCap 3 hw
    (computableInPolyTime_xorRandCircuit 3 computable_rotWidth computable_rotWidth
      (computable_randRotFamily_code 3))

-- Hidden-randomness non-determinism witness: flipping bit `0` of the random tape flips bit `0`
-- of party `0`'s output on `randRotFamily 3 κ` (while party inputs stay fixed).
private example (κ : ℕ) (x : Fin 3 → List Bool) (hx : ∀ j, (x j).length = κ + 1) (r : List Bool) :
    randCircuitEval 3 (rotWidth κ) (rotWidth κ) (rotOut κ) (randRotFamily 3 κ) (false :: r) x 0 ≠
      randCircuitEval 3 (rotWidth κ) (rotWidth κ) (rotOut κ) (randRotFamily 3 κ) (true :: r) x
        0 := by
  intro heq
  have h0 := congrArg (fun l => l.getD 0 false) heq
  have hflat : (List.ofFn x).flatten.length = 3 * (κ + 1) := by
    simp [List.ofFn_succ, hx]
    omega
  have hcode : (randRotFamily 3 κ).code =
      ([], (List.range (3 * (2 * (κ + 1)))).map (randRotWire 3 (κ + 1))) :=
    Circuit.code_wiring_eq_map fun _ => rfl
  have heval (outs : List ℕ) (inp : List Bool) :
      Cslib.Complexity.evalCircuitOutputs ([], outs) inp = outs.map fun u => inp.getD u false := rfl
  have hw0 : randRotWire 3 (κ + 1) 0 = 3 * (κ + 1) := by
    simp [randRotWire]
  have hget (b : Bool) : (randCircuitEval 3 (rotWidth κ) (rotWidth κ) (rotOut κ)
      (randRotFamily 3 κ) (b :: r) x 0).getD 0 false = b := by
    have hpos : 0 < rotOut κ := by
      dsimp only [rotOut]
      omega
    rw [randCircuitEval, hcode, heval, BitString.listBlock]
    simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hpos, List.getElem?_map,
      List.getElem?_range (by omega : 0 < 3 * (2 * (κ + 1))), Option.map_some, hw0, ← hflat,
      List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  rw [hget false, hget true] at h0
  exact Bool.false_ne_true h0

/-! ### Shared polymorphic test gadgets (reused across both Dolev–Strong hybrids) -/

private abbrev bitsPort : WordPort (List Bool) (List Bool) :=
  WordPort.ofDecoder Decoder.bits Decoder.bits

private abbrev DSRealQ3 := RoutedNetQ 3 (SFEInput (List Bool)) (RandSFEOfDolevStrongNetQ 3)
private abbrev DSRealR3 := RoutedNetR (SFEOutput (List Bool)) (RandSFEOfDolevStrongNetR 3)
private abbrev DSOTRealQ3 := RoutedNetQ 3 (SFEInput (List Bool)) (RandSFEOfDolevStrongBitOTNetQ 3)
private abbrev DSOTRealR3 := RoutedNetR (SFEOutput (List Bool)) (RandSFEOfDolevStrongBitOTNetR 3)

private def unaryDraw : Computational.Sampler := fun κ => pure (encUnary κ)

private theorem unaryDraw_isPPT : IsPPTOn encUnary encBits unaryDraw :=
  (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn

private def randTestEnv (n : ℕ) [NeZero n] {Q R : Type} (mkQ : ℕ → List Bool → Q) :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R := fun κ z => do
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R)
    (.inl ((0 : Fin n), .input (List.replicate (κ + 1) true)))
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R)
    (.inl (⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩, .input (List.replicate κ true ++ z)))
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inr (mkQ κ z))
  let o ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inl ((0 : Fin n), .query))
  pure o.isSome

private theorem computable_sfeInput_query (n : ℕ) [NeZero n] {γ : Type} {encIn : γ ↪ List Bool}
    (i : Fin n) {v : γ → List Bool} (hv : ComputableInPolyTime v encIn encBits) :
    ComputableInPolyTime (fun x => (sfeFamilyPartyPort n).query (i, .input (v x)))
      encIn encBits :=
  ((ComputableInPolyTime.const i).prod
    (((ComputableInPolyTime.optionSome encBits).comp hv).of_enc_eq fun _ => rfl)).encoding_comp

private theorem randTestEnv_isPPT (n : ℕ) [NeZero n] {Q R : Type} (ctl : WordPort Q R)
    (mkQ : ℕ → List Bool → Q)
    (hmkQ : ComputableInPolyTime (fun p : ℕ × List Bool => ctl.query (mkQ p.1 p.2))
      (encProd encUnary encBits) encBits) :
    (randTestEnv n (R := R) mkQ).IsPPT (sfeFamilyPartyPort n) ctl := by
  let iE := WordInterface.exec (sfeFamilyPartyPort n) ctl
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hv₀ : ComputableInPolyTime (fun e : EnvParam => List.replicate (e.secParam + 1) true)
      encEnvParam encBits := by realize_ppt
  have hv₁ : ComputableInPolyTime (fun e : EnvParam => List.replicate e.secParam true ++ e.aux)
      encEnvParam encBits := by realize_ppt
  have hpair : ComputableInPolyTime (fun e : EnvParam => (e.secParam, e.aux))
      encEnvParam (encProd encUnary encBits) := by realize_ppt
  have hq₀ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_sfeInput_query n 0 hv₀) hlim
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_sfeInput_query n ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ hv₁) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) (hmkQ.comp hpair) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfeFamilyPartyPort n).query (0, .query))) hlim
  have hdec : ComputableInPolyTime (fun w : List Bool =>
      ((sfeFamilyPartyPort n).replyDecoder.decode w).isSome) encBits encBool := by
    have := (sfeFamilyPartyPort n).replyDecoder.computableInPolyTime
    realize_ppt
  exact (hq₀.seq (hq₁.seq (hq₂.seq (hq₃.map hdec)))).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      simp only [randTestEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        map_eq_bind_pure_comp, iE, WordInterface.exec, WordInterface.sum,
        WordInterface.net, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
      rfl)

private theorem randTestEnv_cost (n : ℕ) [NeZero n] {Q R : Type} (ctl : WordPort Q R)
    (mkQ : ℕ → List Bool → Q)
    (hmkQ : ComputableInPolyTime (fun p : ℕ × List Bool => ctl.query (mkQ p.1 p.2))
      (encProd encUnary encBits) encBits) :
    HasPolyRequestCost (sfeFamilyPartyPort n) ctl (randTestEnv n (R := R) mkQ) := by
  have hv₀ : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate (p.1 + 1) true)
      (encProd encUnary encBits) encBits := by realize_ppt
  have hv₁ : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 true ++ p.2)
      (encProd encUnary encBits) encBits := by realize_ppt
  have _ := computable_sfeInput_query n 0 hv₀
  have _ := computable_sfeInput_query n ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ hv₁
  let port := sfeFamilyPartyPort n
  exact ⟨fun p =>
      ((port.query (0, .input (List.replicate (p.1 + 1) true))).length + 1) +
      (((port.query (⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩,
        .input (List.replicate p.1 true ++ p.2))).length + 1) +
      (((ctl.query (mkQ p.1 p.2)).length + 1) +
      (((port.query (0, .query)).length + 1) + 0))),
    by realize_ppt, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

private theorem isExtQueryBounded_randTestEnv (n : ℕ) [NeZero n] {Q R : Type}
    (mkQ : ℕ → List Bool → Q) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (randTestEnv n (R := R) mkQ κ z) 4 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

private def stashAdv (n : ℕ) {Q R : Type} (net : WordPort Q R) (q : Q) :
    Adversary n (List Bool) (List Bool) Q R := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => (fun r => (s, net.reply r)) <$> queryNet q }

private theorem stashAdv_isPPT (n : ℕ) {Q R : Type} (net : WordPort Q R) (q : Q) :
    (stashAdv n net q).IsPPT net bitsPort := by
  let iN := WordInterface.net net
  let EArg := encHandlerCall (encPPTParam n) (encFinite (WordInterface.net bitsPort).Channel)
    encBits
  obtain ⟨bound, hbound, hle⟩ := iN.exists_polyBounded_reply_take (n := n)
  have hq := iN.isOraclePPTOn_lowerWith_query (input := EArg) (query := fun _ => q)
    (limit := fun x => x.1.replyBound) (.const _) (.const _) (by
      unfold EArg encHandlerCall
      fun_prop)
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
            handle := (hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt)).of_eq fun _ => ?_
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly := hbound.comp
              (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
            preserve := fun p _ _ _ hy => ?_ }⟩
  · dsimp only [wordHandle, stashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
    rfl
  · dsimp only [wordHandle, stashAdv, StateT.run] at hy
    rw [ProbOracleComp.lowerWith_map, Functor.map_map] at hy
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q hr
    have hb := hle p q u
    rw [List.take_of_length_le hu] at hb
    exact hb.trans (Nat.le_add_left _ _)

private theorem stashAdv_cost (n : ℕ) {Q R : Type} (net : WordPort Q R) (q : Q) :
    AdversaryRequestCostBounded net bitsPort (stashAdv n net q) :=
  ⟨fun _ _ => (net.query q).length + 1, .const _, fun _ _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩

private theorem not_steady_stashAdv (n : ℕ) {Q R : Type} (net : WordPort Q R) (q : Q)
    {r : ℕ → R} (hr : Function.Injective r) :
    ¬ SteadyAdversaryAdmissible net bitsPort (stashAdv n net q) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let s₀ : (stashAdv n net q 0 ∅).State := ([] : List Bool)
  let st (k : ℕ) : (stashAdv n net q 0 ∅).State := net.reply (r k)
  let req : (WordInterface.net bitsPort).Channel × List Bool := ((), [])
  refine Set.infinite_of_injective_forall_mem (f := fun k => (cert.codec 0 ∅).enc (st k))
    (fun _ _ h => hr (net.reply.injective ((cert.codec 0 ∅).enc.injective h))) (fun k => ?_)
    (List.finite_length_le Bool (((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []))
  let lim := (net.reply (r k)).length
  have hmem : (encBits [], (cert.codec 0 ∅).enc (st k)) ∈ OracleComp.support
      (wordHandle (stashAdv n net q) (WordInterface.net net) (WordInterface.net bitsPort)
        cert.codec ⟨0, lim, ∅⟩ req ((cert.codec 0 ∅).enc s₀)) := by
    rw [wordHandle, WordCodec.decode_enc]
    dsimp only [stashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨r k,
      (WordInterface.net net).mem_support_lowerWith_query q (r k) lim le_rfl, rfl⟩
  exact (cert.preserve ⟨0, lim, ∅⟩ req s₀ _ hmem).trans
    (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ lim []) _)

private def doublingAdv (n : ℕ) (Q R : Type) : Adversary n (List Bool) (List Bool) Q R :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle w _ := pure (w ++ w, PUnit.unit) }

private theorem doublingAdv_isPPT (n : ℕ) {Q R : Type} (net : WordPort Q R) :
    (doublingAdv n Q R).IsPPT net bitsPort := by
  let EArg := encHandlerCall (encPPTParam n) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam n × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (((hreq.bitsAppend hreq).prod
      (ComputableInPolyTime.const ([] : List Bool))).isOraclePPTOn).congr
        fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem doublingAdv_steady (n : ℕ) {Q R : Type} (net : WordPort Q R) :
    SteadyAdversaryAdmissible net bitsPort (doublingAdv n Q R) := by
  obtain ⟨cert⟩ := doublingAdv_isPPT n net
  exact ⟨cert.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit),
    ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩⟩

private def feedbackEnv (n : ℕ) (In Out : Type) : Environment n In Out (List Bool) (List Bool) :=
  fun κ _ => do
    let _ ← OracleComp.iterate (κ + 1)
      (fun w => ProbOracleComp.query (spec := execSpec n In Out (List Bool) (List Bool)) (.inr w))
      [true]
    pure true

private theorem feedbackEnv_isPPT (n : ℕ) {In Out : Type}
    (party : WordPort (Fin n × In) (Option Out)) :
    (feedbackEnv n In Out).IsPPT party bitsPort := by
  let iE := WordInterface.exec party bitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits)
      (hlim.comp (.fst encEnvParam encBits))
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1)
    (by fun_prop) (ComputableInPolyTime.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ _ hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [feedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem feedbackEnv_isExtQueryBounded (n : ℕ) (In Out : Type) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (feedbackEnv n In Out κ z) (κ + 1) := by
  have hiter : ∀ k w, ProbOracleComp.IsQueryBounded (OracleComp.iterate k
      (fun u => ProbOracleComp.query (spec := execSpec n In Out (List Bool) (List Bool)) (.inr u))
      w) k := by
    intro k
    induction k with
    | zero =>
      intro w
      exact .pure _ 0
    | succ k ih =>
      intro w
      rw [OracleComp.iterate_succ_bind]
      exact ((ProbOracleComp.IsQueryBounded.query
        (spec := execSpec n In Out (List Bool) (List Bool)) (.inr w)).bind
          fun u => ih u).mono (by omega)
  exact (hiter (κ + 1) [true]).bind fun _ => .pure _ 0

private theorem two_pow_mul_le_of_repliesFitOn {n : ℕ} {In Out ιI : Type} {I : ιI → Type}
    {iI : WordInterface I} (party : WordPort (Fin n × In) (Option Out))
    {M : Machine I (execSpec n In Out (List Bool) (List Bool))}
    (hM : ∀ w s, (M.handle (.inr w)).run s = pure (w ++ w, s)) {L : ℕ}
    (cont : List Bool → ProbOracleComp (execSpec n In Out (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec party bitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec n In Out (List Bool) (List Bool)) (.inr u)) w >>= cont) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := execSpec n In Out
      (List Bool) (List Bool)) (.inr w) >>= _) = prog at hfit
    cases hfit with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      have hmem : ((w ++ w, s), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hM w s]
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa [two_mul] using hlen
      · have h := ih hk (w ++ w) (next _ hmem)
        rwa [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h

private theorem not_adversaryCap_feedbackEnv {n : ℕ} {In Out NQ NR : Type}
    (party : WordPort (Fin n × In) (Option Out)) {net : WordPort NQ NR}
    {S : Adversary n (List Bool) (List Bool) NQ NR} (Cset : Finset (Fin n))
    (hS : ∀ κ w s, ((S κ Cset).handle w).run s = pure (w ++ w, s)) :
    ¬ Computational.AdversaryCap party net bitsPort S Cset (feedbackEnv n In Out) := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀⟩ := (S κ Cset).init.eval.support_nonempty
  have h := two_pow_mul_le_of_repliesFitOn party (M := liftAdversary (S κ Cset)) (fun w s => by
      have hs := hS κ w s
      dsimp only [liftAdversary, Machine.liftRight, StateT.run] at hs ⊢
      rw [hs, Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

private def earlyPoll (n : ℕ) [NeZero n] {Q R : Type} :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R := fun _ _ => do
  let o ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inl (0, .query))
  pure o.isSome

private theorem earlyPoll_isPPT_and_cost (n : ℕ) [NeZero n] {Q R : Type} (ctl : WordPort Q R) :
    (earlyPoll n (Q := Q) (R := R)).IsPPT (sfeFamilyPartyPort n) ctl ∧
      HasPolyRequestCost (sfeFamilyPartyPort n) ctl (earlyPoll n (Q := Q) (R := R)) := by
  let iE := WordInterface.exec (sfeFamilyPartyPort n) ctl
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hq := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfeFamilyPartyPort n).query (0, .query))) hlim
  have hdec : ComputableInPolyTime (fun w : List Bool =>
      ((sfeFamilyPartyPort n).replyDecoder.decode w).isSome) encBits encBool := by
    have := (sfeFamilyPartyPort n).replyDecoder.computableInPolyTime
    realize_ppt
  refine ⟨(hq.map hdec).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      simp only [earlyPoll, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        map_eq_bind_pure_comp, iE, WordInterface.exec, WordInterface.sum,
        WordInterface.net, Sum.map_inl, Sum.elim_inl]
      rfl),
    ⟨fun _ => ((sfeFamilyPartyPort n).query (0, .query)).length + 1 + 0, .const _, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩⟩

private def eagerProto (n : ℕ) {NQ NR : Type} (d : NR) :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle := fun
      | .inl _ => fun s => pure (some (.output [true]), s)
      | .inr _ => fun s => pure (d, s) }

private theorem not_close_eager_earlyPoll {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {NQ NR Q R : Type} (d : NR)
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR Q R)
    (S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) Q R) :
    ¬ Computational.Close (exec (eagerProto n d) A ∅ (earlyPoll n))
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol S ∅ (earlyPoll n)) := by
  intro hclose
  have hreal (κ : ℕ) (z : List Bool) :
      (exec (eagerProto n d) A ∅ (earlyPoll n) κ z).eval = PMF.pure true := by
    rw [exec, Machine.eval_run_eq_bind_closeEval]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_).trans (PMF.bind_const _ _)
    rw [earlyPoll, Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
      execMachine_handle_inl_of_notMem _ _ _ _ (by simp : (0 : Fin n) ∉ (∅ : Finset (Fin n)))]
    simp only [eagerProto, StateT.run, Machine.closeEval_map, Machine.closeEval_pure,
      Machine.runFrom_pure, PMF.pure_map, PMF.pure_bind, Option.isSome_some]
  have hideal (κ : ℕ) (z : List Bool) :
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol S ∅ (earlyPoll n) κ z).eval =
        PMF.pure false := by
    rw [exec, Machine.eval_run_eq_bind_closeEval]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_).trans (PMF.bind_const _ _)
    have hs₂ : s.2 = ⟨{ secParam := κ }, List.replicate (wRand κ) false⟩ :=
      (PMF.mem_support_pure_iff _ _).mp (mem_support_execMachine_init hs).2
    rw [earlyPoll, Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
      execMachine_handle_inl_of_notMem _ _ _ _ (by simp : (0 : Fin n) ∉ (∅ : Finset (Fin n))), hs₂]
    dsimp only [fsfeRandCircuitFamily, IdealFunctionality.toProtocol, StateT.run,
      RandSFEFamilyState.input, SFEState.partyOutput]
    simp only [ProbComp.eval_pure, Machine.closeEval_map, Machine.closeEval_sample,
      Machine.closeEval_pure, Machine.runFrom_pure, PMF.pure_map, PMF.pure_bind,
      Bool.false_eq_true, ↓reduceIte, Option.isSome_none]
  have hlim := hclose unaryDraw unaryDraw_isPPT 0
  simp [Computational.sampled, hreal, hideal, Game.succProbability] at hlim

/-! ### Part 1 tests: `randSFEProtocolOfDolevStrong` -/

private abbrev dsProto31 :=
  randSFEProtocolOfDolevStrong 3 1 rotWidth rotWidth rotOut (randRotFamily 3)

private abbrev dsSim31 :=
  randSFESimOfDolevStrong 3 1 rotWidth rotWidth rotOut (randRotFamily 3)

private example := (dsProto31, dsSim31)

-- Computability, port round-trips, `IsPPT`, concrete/asymptotic/`Profile.execCut` emulation,
-- non-downward-closed `{1}` carry + close + `isPPT_ideal_exec`, and concrete advantage `< 1`.
private example {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) (z : List Bool) :
    let net := randSFEOfDolevStrongNetPort 3
    let rport := randSFEOfDolevStrongRealNetPort 3
    let q0 : RandSFEOfDolevStrongNetQ 3 := .inl ()
    let r0 : RandSFEOfDolevStrongNetR 3 := .inl ()
    let D := dummyAdversary 3 DSRealQ3 DSRealR3
    let F := (fsfeRandCircuitFamily 3 rotWidth rotWidth rotOut (randRotFamily 3)).toProtocol
    let Z := randTestEnv 3 (R := DSRealR3) fun _ _ => (.inr (.inl ()) : DSRealQ3)
    net.queryDecoder.decode (net.query q0) = q0 ∧
      net.replyDecoder.decode (net.reply r0) = r0 ∧
      rport.queryDecoder.decode (rport.query (.inr q0)) = .inr q0 ∧
      dsProto31.IsPPT (sfeFamilyPartyPort 3) net ∧
      dsSim31.IsPPT (sfeFamilyIdealNetPort 3) rport ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 3) ctl
        (randSFEOfDolevStrongThresholdSource 3 1 ctl)
        (maliciousGMWCircuitFamilyTarget 3 AdvQ AdvR) dsProto31 F ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 3) ctl
        (randSFEOfDolevStrongExecCutThresholdSource 3 1 ctl)
        (randSFEExecCutTarget 3 rotWidth rotWidth rotOut (randRotFamily 3) ctl) dsProto31 F ∧
      (randSFEExecCutTarget 3 rotWidth rotWidth rotOut (randRotFamily 3) rport).Tests
        (sfeFamilyPartyPort 3) rport (compSim dsSim31 D) {1} Z ∧
      IsPPT encBool (fun κ u => exec F (compSim dsSim31 D) {1} Z κ u) ∧
      advantage dsProto31 F D (compSim dsSim31 D) {1} Z 25 z < 1 := by
  intro net rport q0 r0 D F Z
  have hw := computable_rotWidth
  have hc := computable_randRotFamily_code 3
  have hd := randSFEOfDolevStrongThresholdSource_eligible_dummy 3 1
  have hZ : Z.IsPPT (sfeFamilyPartyPort 3) rport :=
    randTestEnv_isPPT 3 rport (fun _ _ => (.inr (.inl ()) : DSRealQ3)) (.const _)
  have hZc : HasPolyRequestCost (sfeFamilyPartyPort 3) rport Z :=
    randTestEnv_cost 3 rport (fun _ _ => (.inr (.inl ()) : DSRealQ3)) (.const _)
  have wc := randSFEOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
    (t := 1) (randRotFamily 3) hw hw hc hd
  have w := wc.toWitness_runtime (.const 0) fun _ _ =>
    negligible_authGMWWordErr 3 polynomiallyBounded_rotCap3
  have htest : (randSFEOfDolevStrongExecCutThresholdSource 3 1 rport).Tests (sfeFamilyPartyPort 3)
      rport D {1} Z := ⟨hZ, .inl (by decide), hZc⟩
  have hadv := advantage_randSFEOfDolevStrong_compSim_le 3 1 rotWidth rotWidth rotOut
    (randRotFamily 3) D (.inl (by decide) : ({1} : Finset (Fin 3)).card ≤ 1 ∨ _) Z 25 z
  refine ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    randSFEProtocolOfDolevStrong_isPPT (t := 1) (randRotFamily 3) hw hw hc,
    randSFESimOfDolevStrong_isPPT (t := 1) (randRotFamily 3) hw hw hc,
    randSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le (t := 1) (randRotFamily 3) hw hw hc,
    randSFEOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le
      (t := 1) (randRotFamily 3) hw hw hc,
    w.carry {1} Z htest,
    w.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex sfeFamilyInputPort)
      (fsfeRandCircuitFamily_isPPT 3 (randRotFamily 3)
        (ComputableInPolyTime.unary_to_binary.comp hw) hw hc).toProtocol htest,
    hadv.trans_lt ?_⟩
  rw [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, size_xorRandCircuit]
  have hsize : (randRotFamily 3 25).size = 0 := rfl
  rw [hsize]
  norm_num

-- Boundaries for `randSFEProtocolOfDolevStrong`: `n = 0`, `n = 1`, `Cset = ∅`, `Cset = univ` at
-- `t = 0`, full-coverage `t = 2` at `n = 3`, and slot-0 `fMultiSyncSigWord` expansion above
-- threshold.
private example (t κ : ℕ) (z : List Bool)
    (Z0 : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 0 (SFEInput (List Bool)) (RandSFEOfDolevStrongNetQ 0))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfDolevStrongNetR 0)))
    (Z1 : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 1 (SFEInput (List Bool)) (RandSFEOfDolevStrongNetQ 1))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfDolevStrongNetR 1)))
    (D1 : Finset (Fin 1)) (Cset3 : Finset (Fin 3))
    (Z3 : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) DSRealQ3 DSRealR3) :
    let C0 : (κ : ℕ) → Circuit Boolean.signature (0 * 0 + 1) (0 * 0) :=
      fun _ => Circuit.wiring _ Fin.elim0
    let wAug : ℕ → ℕ := fun κ => rotWidth κ + rotWidth κ
    let C' := xorRandCircuit 3 rotWidth rotWidth rotOut (randRotFamily 3)
    let cap := gmwCircuitFamilyCap 3 wAug rotOut C'
    (exec (randSFEProtocolOfDolevStrong 0 t (fun _ => 0) (fun _ => 1) (fun _ => 0) C0)
        (dummyAdversary 0 _ _) ∅ Z0 κ z).eval =
      (exec (fsfeRandCircuitFamily 0 (fun _ => 0) (fun _ => 1) (fun _ => 0) C0).toProtocol
        (compSim (randSFESimOfDolevStrong 0 t (fun _ => 0) (fun _ => 1) (fun _ => 0) C0)
          (dummyAdversary 0 _ _)) ∅ Z0 κ z).eval ∧
    (exec (randSFEProtocolOfDolevStrong 1 0 rotWidth rotWidth rotOut (randRotFamily 1))
        (dummyAdversary 1 _ _) D1 Z1 κ z).eval =
      (exec (fsfeRandCircuitFamily 1 rotWidth rotWidth rotOut (randRotFamily 1)).toProtocol
        (compSim (randSFESimOfDolevStrong 1 0 rotWidth rotWidth rotOut (randRotFamily 1))
          (dummyAdversary 1 _ _)) D1 Z1 κ z).eval ∧
    (exec (randSFEProtocolOfDolevStrong 3 0 rotWidth rotWidth rotOut (randRotFamily 3))
        (dummyAdversary 3 _ _) ∅ Z3 κ z).eval =
      (exec (fsfeRandCircuitFamily 3 rotWidth rotWidth rotOut (randRotFamily 3)).toProtocol
        (compSim (randSFESimOfDolevStrong 3 0 rotWidth rotWidth rotOut (randRotFamily 3))
          (dummyAdversary 3 _ _)) ∅ Z3 κ z).eval ∧
    (exec (randSFEProtocolOfDolevStrong 3 0 rotWidth rotWidth rotOut (randRotFamily 3))
        (dummyAdversary 3 _ _) Finset.univ Z3 κ z).eval =
      (exec (fsfeRandCircuitFamily 3 rotWidth rotWidth rotOut (randRotFamily 3)).toProtocol
        (compSim (randSFESimOfDolevStrong 3 0 rotWidth rotWidth rotOut (randRotFamily 3))
          (dummyAdversary 3 _ _)) Finset.univ Z3 κ z).eval ∧
    (exec (randSFEProtocolOfDolevStrong 3 0 rotWidth rotWidth rotOut (randRotFamily 3))
        (dummyAdversary 3 _ _) Cset3 Z3 κ z).eval =
      (exec (compose (randSFEHybrid 3 rotWidth)
        (compose (maliciousGMWCircuitFamilyHybrid 3 wAug rotOut C')
          (composeHetFamily (authGMWHybridWordOfBC 3 cap)
            (singleSlotProto (SubIn := AuthGMWBCSubIn 3) (SubOut := AuthGMWBCSubOut 3)
              (compose (multiDSHybrid 3 0 (authGMWBCCap 3 cap) multiBCBitMsgCap)
                (fMultiSyncSigWord 3 1 (authGMWBCCap 3 cap) multiBCBitMsgCap).toProtocol)
              (authGMWSubFamilyWord 3 cap))))) (dummyAdversary 3 _ _) Cset3 Z3 κ z).eval ∧
    (Cset3.card ≤ 2 ∨ Cset3 = Finset.univ) :=
  ⟨eval_exec_randSFEOfDolevStrong_eq_of_le_one (by decide) t _ _ _ _ _ ∅ Z0 κ z,
    eval_exec_randSFEOfDolevStrong_eq_of_le_one le_rfl 0 _ _ _ _ _ D1 Z1 κ z,
    eval_exec_randSFEOfDolevStrong_eq_of_empty_or_univ 3 0 _ _ _ _ _ (.inl rfl) Z3 κ z,
    eval_exec_randSFEOfDolevStrong_eq_of_empty_or_univ 3 0 _ _ _ _ _ (.inr rfl) Z3 κ z,
    eval_exec_randSFEProtocolOfDolevStrong_eq_compose 3 0 _ _ _ _ _ Cset3 Z3 κ z,
    card_le_pred_or_eq_univ Cset3⟩

-- Threshold rejection (`{1}` at `t = 0`, `{0, 1}` at `t = 1`, while `Finset.univ` is accepted) and
-- non-steady `stashAdv` accepted by `ExecCap` and closed output laws even above threshold.
private example :
    let rport := randSFEOfDolevStrongRealNetPort 3
    let A := stashAdv 3 rport (.inl (0, .query))
    let mkB : ℕ → List Bool → List Bool := fun κ z => List.replicate κ true ++ z
    let Z := randTestEnv 3 (R := List Bool) mkB
    let Zd := randTestEnv 3 (R := DSRealR3) fun _ _ => (.inr (.inl ()) : DSRealQ3)
    let F := (fsfeRandCircuitFamily 3 rotWidth rotWidth rotOut (randRotFamily 3)).toProtocol
    ¬ (randSFEOfDolevStrongThresholdSource 3 0 rport).Tests (sfeFamilyPartyPort 3) rport
        (dummyAdversary 3 _ _) {1} Zd ∧
      ¬ (randSFEOfDolevStrongExecCutThresholdSource 3 1 rport).Tests (sfeFamilyPartyPort 3) rport
        (dummyAdversary 3 _ _) {0, 1} Zd ∧
      (randSFEOfDolevStrongExecCutThresholdSource 3 0 rport).Tests (sfeFamilyPartyPort 3) rport
        (dummyAdversary 3 _ _) Finset.univ Zd ∧
      ¬ (randSFEOfDolevStrongThresholdSource 3 1 bitsPort).Eligible bitsPort A ∧
      Computational.ExecCap (sfeFamilyPartyPort 3) (randSFEOfDolevStrongNetPort 3) bitsPort
        dsProto31 A {0, 1} Z ∧
      IsPPT encBool (fun κ z => exec dsProto31 A {0, 1} Z κ z) ∧
      IsPPT encBool (fun κ z => exec F (compSim dsSim31 A) {0, 1} Z κ z) := by
  intro rport A mkB Z Zd F
  have hw := computable_rotWidth
  have hc := computable_randRotFamily_code 3
  have hA := stashAdv_isPPT 3 rport (.inl (0, .query))
  have hAc := stashAdv_cost 3 rport (.inl (0, .query))
  have hmk : ComputableInPolyTime (fun p : ℕ × List Bool => bitsPort.query (mkB p.1 p.2))
      (encProd encUnary encBits) encBits := by
    dsimp only [mkB]
    realize_ppt
  have hZ := randTestEnv_isPPT 3 bitsPort mkB hmk
  have hZc := randTestEnv_cost 3 bitsPort mkB hmk
  have hZd := randTestEnv_isPPT 3 rport (fun _ _ => (.inr (.inl ()) : DSRealQ3)) (.const _)
  have hZdc := randTestEnv_cost 3 rport (fun _ _ => (.inr (.inl ()) : DSRealQ3)) (.const _)
  have hinj : Function.Injective (fun k : ℕ => (.inl (some (.output (encUnary k))) : DSRealR3)) :=
    fun _ _ h => encUnary.injective (SFEOutput.output.inj (Option.some.inj (Sum.inl.inj h)))
  refine ⟨fun h => (by decide : ¬ (({1} : Finset (Fin 3)).card ≤ 0 ∨
        ({1} : Finset (Fin 3)) = Finset.univ)) h.2,
    fun h => (by decide : ¬ (({0, 1} : Finset (Fin 3)).card ≤ 1 ∨
        ({0, 1} : Finset (Fin 3)) = Finset.univ)) h.2.1,
    ⟨hZd, .inr rfl, hZdc⟩,
    fun h => not_steady_stashAdv 3 rport _ hinj h.2,
    execCap_randSFEProtocolOfDolevStrong_of_cost (t := 1) (randRotFamily 3) hw hw hc hA hAc
      {0, 1} hZc,
    isPPT_real_exec_randSFEOfDolevStrong_of_cost (t := 1) (randRotFamily 3) hw hw hc hA hAc
      {0, 1} hZ hZc,
    isPPT_ideal_exec_randSFEOfDolevStrong_of_cost (t := 1) (randRotFamily 3) hw hw hc hA hAc
      {0, 1} hZ hZc⟩

/-! ### Part 2 tests: commitment-free `randSFEProtocolOfDolevStrongBitOT` -/

private abbrev dsOTProto31 :=
  randSFEProtocolOfDolevStrongBitOT 3 1 rotWidth rotWidth rotOut (randRotFamily 3)

private abbrev dsOTSim31 :=
  randSFESimOfDolevStrongBitOT 3 1 rotWidth rotWidth rotOut (randRotFamily 3)

private abbrev dsOTCallSrc31 :=
  randSFEOfDolevStrongBitOTThresholdCallSource 3 1 bitsPort

private example := (dsOTProto31, dsOTSim31, dsOTCallSrc31)

private abbrev dsSlot1 : Fin (pairCount 3 + 2) := (0 : Fin (pairCount 3 + 1)).succ
private abbrev dsSlot2 : Fin (pairCount 3 + 2) := (⟨0, by decide⟩ : Fin (pairCount 3)).succ.succ

private abbrev dsOTOuterQ : RandSFEOfDolevStrongBitOTNetQ 3 :=
  .inr (.inr (.inr (.inr (.sub 0 (.inr (.inr (.inr (⟨0, (0 : Fin 3)⟩, .advanceRound))))))))

private abbrev dsOTInnerQ : RandSFEOfDolevStrongBitOTNetQ 3 :=
  .inr (.inr (.inr (.inr (.sub dsSlot1
    (.inr (.sub 0 (.inr (.inr (.inr (⟨0, (0 : Fin 3)⟩, .advanceRound))))))))))

private abbrev dsOTBitQ : RandSFEOfDolevStrongBitOTNetQ 3 :=
  .inr (.inr (.inr (.inr (.sub dsSlot2
    (.inr (.sub 1 (.inr (.sub ⟨⟨0, 1, 2, 3⟩, 0, 0⟩
      (.inr (.sub 0 (.inl (1, .choose true))))))))))))

-- Computability, port round-trips, distinct encodings for outer DS / inner DS / bit-OT leaves,
-- `IsPPT`, concrete/asymptotic/`Profile.execCut` emulation, and carry/close/`isPPT_ideal_exec` at
-- non-downward-closed `{1}` with `randTestEnv`.
private example {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    let net := randSFEOfDolevStrongBitOTNetPort 3
    let rport := randSFEOfDolevStrongBitOTRealNetPort 3
    let r0 : RandSFEOfDolevStrongBitOTNetR 3 := .inl ()
    let D := dummyAdversary 3 DSOTRealQ3 DSOTRealR3
    let F := (fsfeRandCircuitFamily 3 rotWidth rotWidth rotOut (randRotFamily 3)).toProtocol
    let Z := randTestEnv 3 (R := DSOTRealR3) fun _ _ => (.inr (.inl ()) : DSOTRealQ3)
    net.queryDecoder.decode (net.query dsOTOuterQ) = dsOTOuterQ ∧
      net.queryDecoder.decode (net.query dsOTInnerQ) = dsOTInnerQ ∧
      net.queryDecoder.decode (net.query dsOTBitQ) = dsOTBitQ ∧
      net.replyDecoder.decode (net.reply r0) = r0 ∧
      rport.query (.inr dsOTOuterQ) ≠ rport.query (.inr dsOTInnerQ) ∧
      dsOTCallSrc31.adversary =
        (randSFEOfDolevStrongBitOTThresholdSource 3 1 bitsPort).Eligible bitsPort ∧
      dsOTProto31.IsPPT (sfeFamilyPartyPort 3) net ∧
      dsOTSim31.IsPPT (sfeFamilyIdealNetPort 3) rport ∧
      Computational.ConcreteEmulates
        (randSFEOfDolevStrongBitOTThresholdCallSource 3 1 ctl)
        (maliciousGMWCircuitFamilyCallTarget 3 ctl) dsOTProto31 F (fun _ q => q)
        (randSFEOfDolevStrongBitOTErr 3 rotWidth rotWidth rotOut (randRotFamily 3)) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 3) ctl
        (randSFEOfDolevStrongBitOTThresholdSource 3 1 ctl)
        (maliciousGMWCircuitFamilyTarget 3 AdvQ AdvR) dsOTProto31 F ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 3) ctl
        (randSFEOfDolevStrongBitOTExecCutThresholdSource 3 1 ctl)
        (randSFEExecCutTarget 3 rotWidth rotWidth rotOut (randRotFamily 3) ctl) dsOTProto31 F ∧
      (randSFEExecCutTarget 3 rotWidth rotWidth rotOut (randRotFamily 3) rport).Tests
        (sfeFamilyPartyPort 3) rport (compSim dsOTSim31 D) {1} Z ∧
      IsPPT encBool (fun κ u => exec F (compSim dsOTSim31 D) {1} Z κ u) ∧
      advantage dsOTProto31 F D (compSim dsOTSim31 D) {1} Z κ z ≤
        randSFEOfDolevStrongBitOTErr 3 rotWidth rotWidth rotOut (randRotFamily 3) κ 4 ∧
      advantage dsOTProto31 F D (compSim dsOTSim31 D) {0} Z κ z ≤
        authGMWOfBitOTBaseErr 3 (gmwCircuitFamilyCap 3 (fun k => rotWidth k + rotWidth k) rotOut
          (xorRandCircuit 3 rotWidth rotWidth rotOut (randRotFamily 3))) κ ∧
      advantage dsOTProto31 F D (compSim dsOTSim31 D) ∅ Z κ z ≤
        (pairCount 3 : ℝ≥0) * ((mulExtCap (authGMWPairCap (gmwCircuitFamilyCap 3
          (fun k => rotWidth k + rotWidth k) rotOut
          (xorRandCircuit 3 rotWidth rotWidth rotOut (randRotFamily 3)))) κ : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ κ) := by
  intro net rport r0 D F Z
  have hw := computable_rotWidth
  have hc := computable_randRotFamily_code 3
  have hd := randSFEOfDolevStrongBitOTThresholdSource_eligible_dummy 3 1
  have hZ : Z.IsPPT (sfeFamilyPartyPort 3) rport :=
    randTestEnv_isPPT 3 rport (fun _ _ => (.inr (.inl ()) : DSOTRealQ3)) (.const _)
  have hZc : HasPolyRequestCost (sfeFamilyPartyPort 3) rport Z :=
    randTestEnv_cost 3 rport (fun _ _ => (.inr (.inl ()) : DSOTRealQ3)) (.const _)
  have w := randSFEOfDolevStrongBitOT_execCut_witness_of_syncBarrier_of_card_le
    (t := 1) (randRotFamily 3) hw hw hc hd
  have htest : (randSFEOfDolevStrongBitOTExecCutThresholdSource 3 1 rport).Tests
      (sfeFamilyPartyPort 3) rport D {1} Z := ⟨hZ, hZc, .inl (by decide)⟩
  have hq : ProbOracleComp.IsQueryBounded (absorbAdversary ({1} : Finset (Fin 3)) D Z κ z) 4 := by
    rw [absorbAdversary_dummy]
    exact isExtQueryBounded_randTestEnv 3 _ κ z
  refine ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    Decoder.decode_enc _ _, fun h => ?_, rfl,
    randSFEProtocolOfDolevStrongBitOT_isPPT (t := 1) (randRotFamily 3) hw hw hc,
    randSFESimOfDolevStrongBitOT_isPPT (t := 1) (randRotFamily 3) hw hw hc,
    fun _ hA => ⟨_, randSFEOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le
      (t := 1) (randRotFamily 3) hw hw hc hA⟩,
    randSFEOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le
      (t := 1) (randRotFamily 3) hw hw hc,
    randSFEOfDolevStrongBitOT_emulatesOn_execCut_of_syncBarrier_of_card_le
      (t := 1) (randRotFamily 3) hw hw hc,
    w.carry {1} Z htest,
    w.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex sfeFamilyInputPort)
      (fsfeRandCircuitFamily_isPPT 3 (randRotFamily 3)
        (ComputableInPolyTime.unary_to_binary.comp hw) hw hc).toProtocol htest,
    advantage_randSFEOfDolevStrongBitOT_compSim_le 3 1 rotWidth rotWidth rotOut
      (randRotFamily 3) D (.inl (by decide)) Z κ 4 z hq,
    advantage_randSFEOfDolevStrongBitOT_compSim_le_of_exact 3 1 rotWidth rotWidth rotOut
      (randRotFamily 3) D (.inl (by decide)) (by decide) Z κ z,
    advantage_randSFEOfDolevStrongBitOT_compSim_le_of_empty 3 1 rotWidth rotWidth rotOut
      (randRotFamily 3) D Z κ z⟩
  have heq := (randSFEOfDolevStrongBitOTRealNetPort 3).query.injective h
  simp only [dsOTOuterQ, dsOTInnerQ, dsSlot1, Sum.inr.injEq] at heq
  cases heq

-- Boundaries for `randSFEProtocolOfDolevStrongBitOT`: `n = 0` and `n = 1` exactness, `Finset.univ`
-- exactness at `n = 3, t = 0` (even for `n ≥ 2`), dual-slot `fMultiSyncSigWord` + `fot Bool`
-- expansion above threshold, and non-uniform `negligible_randSFEOfDolevStrongBitOTErr` at `n = 0`
-- and on an arbitrary selector family.
private example (t κ : ℕ) (z : List Bool) (sel : ℕ → Bool)
    (Z0 : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 0 (SFEInput (List Bool)) (RandSFEOfDolevStrongBitOTNetQ 0))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfDolevStrongBitOTNetR 0)))
    (Z1 : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 1 (SFEInput (List Bool)) (RandSFEOfDolevStrongBitOTNetQ 1))
      (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfDolevStrongBitOTNetR 1)))
    (D1 : Finset (Fin 1)) (Cset3 : Finset (Fin 3))
    (Z3 : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) DSOTRealQ3 DSOTRealR3) :
    let C0 : (κ : ℕ) → Circuit Boolean.signature (0 * 0 + 1) (0 * 0) :=
      fun _ => Circuit.wiring _ Fin.elim0
    let Csel : (κ : ℕ) → Circuit Boolean.signature (2 * 0 + 2) (2 * 1) :=
      fun κ => Circuit.wiring _ fun _ => if sel κ then 0 else 1
    let wAug : ℕ → ℕ := fun κ => rotWidth κ + rotWidth κ
    let C' := xorRandCircuit 3 rotWidth rotWidth rotOut (randRotFamily 3)
    let cap := gmwCircuitFamilyCap 3 wAug rotOut C'
    (exec (randSFEProtocolOfDolevStrongBitOT 0 t (fun _ => 0) (fun _ => 1) (fun _ => 0) C0)
        (dummyAdversary 0 _ _) ∅ Z0 κ z).eval =
      (exec (fsfeRandCircuitFamily 0 (fun _ => 0) (fun _ => 1) (fun _ => 0) C0).toProtocol
        (compSim (randSFESimOfDolevStrongBitOT 0 t (fun _ => 0) (fun _ => 1) (fun _ => 0) C0)
          (dummyAdversary 0 _ _)) ∅ Z0 κ z).eval ∧
    (exec (randSFEProtocolOfDolevStrongBitOT 1 0 rotWidth rotWidth rotOut (randRotFamily 1))
        (dummyAdversary 1 _ _) D1 Z1 κ z).eval =
      (exec (fsfeRandCircuitFamily 1 rotWidth rotWidth rotOut (randRotFamily 1)).toProtocol
        (compSim (randSFESimOfDolevStrongBitOT 1 0 rotWidth rotWidth rotOut (randRotFamily 1))
          (dummyAdversary 1 _ _)) D1 Z1 κ z).eval ∧
    (exec (randSFEProtocolOfDolevStrongBitOT 3 0 rotWidth rotWidth rotOut (randRotFamily 3))
        (dummyAdversary 3 _ _) Finset.univ Z3 κ z).eval =
      (exec (fsfeRandCircuitFamily 3 rotWidth rotWidth rotOut (randRotFamily 3)).toProtocol
        (compSim (randSFESimOfDolevStrongBitOT 3 0 rotWidth rotWidth rotOut (randRotFamily 3))
          (dummyAdversary 3 _ _)) Finset.univ Z3 κ z).eval ∧
    (exec (randSFEProtocolOfDolevStrongBitOT 3 0 rotWidth rotWidth rotOut (randRotFamily 3))
        (dummyAdversary 3 _ _) Cset3 Z3 κ z).eval =
      (exec (compose (randSFEHybrid 3 rotWidth)
        (compose (maliciousGMWCircuitFamilyHybrid 3 wAug rotOut C')
          (composeHetFamily (authGMWHybridWordOfBC 3 cap)
            (singleSlotProto (SubIn := AuthGMWBCSubIn 3) (SubOut := AuthGMWBCSubOut 3)
              (compose (multiDSHybrid 3 0 (authGMWBCCap 3 cap) multiBCBitMsgCap)
                (fMultiSyncSigWord 3 1 (authGMWBCCap 3 cap) multiBCBitMsgCap).toProtocol)
              (singleSlotProto (SubIn := AuthGMWSubIn 3) (SubOut := AuthGMWSubOut 3)
                (composeHetFamily (multiHComHybridWordOfBC 3 (authGMWMultiCap 3 cap))
                  (singleSlotProto (SubIn := MultiHComBCSubIn 3) (SubOut := MultiHComBCSubOut 3)
                    (compose (multiDSHybrid 3 0 (multiHComBCCap 3 (authGMWMultiCap 3 cap))
                        multiHComBCMsgCap)
                      (fMultiSyncSigWord 3 1 (multiHComBCCap 3 (authGMWMultiCap 3 cap))
                        multiHComBCMsgCap).toProtocol)
                    (multiHComPairSubsOfBitOT 3 (authGMWMultiCap 3 cap))))
                fun e => (hComMulWordProtocolOfBitOT (authGMWPairCap cap)).embedPair
                  (pair0 e) (pair1 e) (pair0_ne_pair1 e))))))
        (dummyAdversary 3 _ _) Cset3 Z3 κ z).eval ∧
    Negligible (fun κ =>
      randSFEOfDolevStrongBitOTErr 0 (fun _ => 0) (fun _ => 1) (fun _ => 0) C0 κ κ) ∧
    Negligible (fun κ =>
      randSFEOfDolevStrongBitOTErr 2 (fun _ => 0) (fun _ => 2) (fun _ => 1) Csel κ (κ + 1)) := by
  intro C0 Csel wAug C' cap
  refine ⟨eval_exec_randSFEOfDolevStrongBitOT_eq_of_le_one (by decide) t _ _ _ _ _ ∅ Z0 κ z,
    eval_exec_randSFEOfDolevStrongBitOT_eq_of_le_one le_rfl 0 _ _ _ _ _ D1 Z1 κ z,
    eval_exec_randSFEOfDolevStrongBitOT_eq_of_univ 3 0 _ _ _ _ _ Z3 κ z,
    eval_exec_randSFEProtocolOfDolevStrongBitOT_eq_compose 3 0 _ _ _ _ _ Cset3 Z3 κ z,
    negligible_randSFEOfDolevStrongBitOTErr C0 ?_ (by fun_prop),
    negligible_randSFEOfDolevStrongBitOTErr Csel ?_ (by fun_prop)⟩
  · refine (PolynomiallyBounded.const 5).mono_of_le fun k => ?_
    rw [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, size_xorRandCircuit]
    exact le_rfl
  · refine (PolynomiallyBounded.const 63).mono_of_le fun k => ?_
    rw [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, size_xorRandCircuit]
    exact le_rfl

-- Threshold rejection and non-steady `stashAdv` accepted by `ExecCap` and closed output laws for
-- `randSFEProtocolOfDolevStrongBitOT` even above threshold `{0, 1}`.
private example :
    let rport := randSFEOfDolevStrongBitOTRealNetPort 3
    let A := stashAdv 3 rport (.inl (0, .query))
    let mkB : ℕ → List Bool → List Bool := fun κ z => List.replicate κ true ++ z
    let Z := randTestEnv 3 (R := List Bool) mkB
    let Zd := randTestEnv 3 (R := DSOTRealR3) fun _ _ => (.inr (.inl ()) : DSOTRealQ3)
    let F := (fsfeRandCircuitFamily 3 rotWidth rotWidth rotOut (randRotFamily 3)).toProtocol
    ¬ (randSFEOfDolevStrongBitOTThresholdSource 3 0 rport).Tests (sfeFamilyPartyPort 3) rport
        (dummyAdversary 3 _ _) {1} Zd ∧
      ¬ (randSFEOfDolevStrongBitOTExecCutThresholdSource 3 1 rport).Tests (sfeFamilyPartyPort 3)
        rport (dummyAdversary 3 _ _) {0, 1} Zd ∧
      (randSFEOfDolevStrongBitOTExecCutThresholdSource 3 0 rport).Tests (sfeFamilyPartyPort 3) rport
        (dummyAdversary 3 _ _) Finset.univ Zd ∧
      ¬ (randSFEOfDolevStrongBitOTThresholdSource 3 1 bitsPort).Eligible bitsPort A ∧
      Computational.ExecCap (sfeFamilyPartyPort 3) (randSFEOfDolevStrongBitOTNetPort 3) bitsPort
        dsOTProto31 A {0, 1} Z ∧
      IsPPT encBool (fun κ z => exec dsOTProto31 A {0, 1} Z κ z) ∧
      IsPPT encBool (fun κ z => exec F (compSim dsOTSim31 A) {0, 1} Z κ z) := by
  intro rport A mkB Z Zd F
  have hw := computable_rotWidth
  have hc := computable_randRotFamily_code 3
  have hA := stashAdv_isPPT 3 rport (.inl (0, .query))
  have hAc := stashAdv_cost 3 rport (.inl (0, .query))
  have hmk : ComputableInPolyTime (fun p : ℕ × List Bool => bitsPort.query (mkB p.1 p.2))
      (encProd encUnary encBits) encBits := by
    dsimp only [mkB]
    realize_ppt
  have hZ := randTestEnv_isPPT 3 bitsPort mkB hmk
  have hZc := randTestEnv_cost 3 bitsPort mkB hmk
  have hZd := randTestEnv_isPPT 3 rport (fun _ _ => (.inr (.inl ()) : DSOTRealQ3)) (.const _)
  have hZdc := randTestEnv_cost 3 rport (fun _ _ => (.inr (.inl ()) : DSOTRealQ3)) (.const _)
  have hinj : Function.Injective (fun k : ℕ => (.inl (some (.output (encUnary k))) : DSOTRealR3)) :=
    fun _ _ h => encUnary.injective (SFEOutput.output.inj (Option.some.inj (Sum.inl.inj h)))
  refine ⟨fun h => (by decide : ¬ (({1} : Finset (Fin 3)).card ≤ 0 ∨
        ({1} : Finset (Fin 3)) = Finset.univ)) h.2.1,
    fun h => (by decide : ¬ (({0, 1} : Finset (Fin 3)).card ≤ 1 ∨
        ({0, 1} : Finset (Fin 3)) = Finset.univ)) h.2.2,
    ⟨hZd, hZdc, .inr rfl⟩,
    fun h => not_steady_stashAdv 3 rport _ hinj h.2,
    execCap_randSFEProtocolOfDolevStrongBitOT_of_cost (t := 1) (randRotFamily 3) hw hw hc hA hAc
      {0, 1} hZc,
    isPPT_real_exec_randSFEOfDolevStrongBitOT_of_cost (t := 1) (randRotFamily 3) hw hw hc hA hAc
      {0, 1} hZ hZc,
    isPPT_ideal_exec_randSFEOfDolevStrongBitOT_of_cost (t := 1) (randRotFamily 3) hw hw hc hA hAc
      {0, 1} hZ hZc⟩

/-! ### Negative & sharpness witnesses: `#10521` echo-doubling and premature-output refutation -/

private theorem compSim_doublingAdv_handle {n : ℕ} {In Out NQ NR BQ BR : Type}
    (sim : ExecAdversary n In Out BQ BR (RoutedNetQ n In NQ) (RoutedNetR Out NR))
    (Cset : Finset (Fin n)) (κ : ℕ) (w : List Bool)
    (s : (compSim sim (doublingAdv n (RoutedNetQ n In NQ) (RoutedNetR Out NR)) κ Cset).State) :
    ((compSim sim (doublingAdv n (RoutedNetQ n In NQ) (RoutedNetR Out NR)) κ Cset).handle w).run
      s = pure (w ++ w, s) := by
  rcases s with ⟨s₁, s₂⟩
  simp only [compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
  rfl

-- `#10521` echo-doubling `Profile.execCut` separation for `randSFEProtocolOfDolevStrong`:
-- `doublingAdv` + `feedbackEnv` is admitted by the uncapped threshold source (with `Close`),
-- rejected by both `ExecCutThresholdSource` and `randSFEExecCutTarget`, and admits no witness
-- bridging the uncapped source into `randSFEExecCutTarget`.
private example :
    let echo := doublingAdv 3 DSRealQ3 DSRealR3
    let S := compSim dsSim31 echo
    let Z := feedbackEnv 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
    let F := (fsfeRandCircuitFamily 3 rotWidth rotWidth rotOut (randRotFamily 3)).toProtocol
    let src := randSFEOfDolevStrongThresholdSource 3 1 bitsPort
    let csrc := randSFEOfDolevStrongExecCutThresholdSource 3 1 bitsPort
    let ctgt := randSFEExecCutTarget 3 rotWidth rotWidth rotOut (randRotFamily 3) bitsPort
    src.Eligible bitsPort echo ∧ src.Tests (sfeFamilyPartyPort 3) bitsPort echo {1} Z ∧
      Computational.Close (exec dsProto31 echo {1} Z) (exec F S {1} Z) ∧
      ¬ ctgt.Tests (sfeFamilyPartyPort 3) bitsPort S {1} Z ∧
      ¬ csrc.Tests (sfeFamilyPartyPort 3) bitsPort echo {1} Z ∧
      ¬ Nonempty (Computational.Witness (sfeFamilyPartyPort 3) bitsPort src ctgt dsProto31 F
        echo S) := by
  intro echo S Z F src csrc ctgt
  have hw := computable_rotWidth
  have hc := computable_randRotFamily_code 3
  let rport := randSFEOfDolevStrongRealNetPort 3
  have hE : src.Eligible bitsPort echo := ⟨doublingAdv_isPPT 3 rport, doublingAdv_steady 3 rport⟩
  have hZ : Z.IsPPT (sfeFamilyPartyPort 3) bitsPort := feedbackEnv_isPPT 3 (sfeFamilyPartyPort 3)
  have hfb : src.Tests (sfeFamilyPartyPort 3) bitsPort echo {1} Z := ⟨hZ, .inl (by decide)⟩
  have w := (randSFEOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le
    (t := 1) (randRotFamily 3) hw hw hc hE).toWitness_runtime (.const 0) fun _ _ =>
      negligible_authGMWWordErr 3 polynomiallyBounded_rotCap3
  have wc := (randSFEOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
    (t := 1) (randRotFamily 3) hw hw hc hE).toWitness_runtime (.const 0) fun _ _ =>
      negligible_authGMWWordErr 3 polynomiallyBounded_rotCap3
  have hrej : ¬ ctgt.Tests (sfeFamilyPartyPort 3) bitsPort S {1} Z := fun h =>
    not_adversaryCap_feedbackEnv (sfeFamilyPartyPort 3) {1}
      (compSim_doublingAdv_handle dsSim31 {1}) h.2.1
  exact ⟨hE, hfb, w.close {1} Z hfb, hrej, fun h => hrej (wc.carry {1} Z h),
    fun ⟨wit⟩ => hrej (wit.carry {1} Z hfb)⟩

-- `#10521` echo-doubling `Profile.execCut` separation for commitment-free
-- `randSFEProtocolOfDolevStrongBitOT` at non-downward-closed `{1}` (using the `κ + 1` external-call
-- bound of `feedbackEnv`).
private theorem hlink_echo_bitOT (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (absorbAdversary ({1} : Finset (Fin 3))
      (doublingAdv 3 DSOTRealQ3 DSOTRealR3)
      (feedbackEnv 3 (SFEInput (List Bool)) (SFEOutput (List Bool))) κ z) (κ + 1) := by
  have hAb : (doublingAdv 3 DSOTRealQ3 DSOTRealR3 κ ({1} : Finset (Fin 3))).IsExtQueryBounded 0 :=
    fun _ _ => .pure _ 0
  have hl := Machine.isExtQueryBounded_link
    (Machine.isExtQueryBounded_liftRight (partySpec 3 (SFEInput (List Bool))
      (SFEOutput (List Bool))) hAb)
    (feedbackEnv_isExtQueryBounded 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) κ z)
  change ProbOracleComp.IsQueryBounded
    ((Machine.liftRight (partySpec 3 (SFEInput (List Bool)) (SFEOutput (List Bool)))
      (doublingAdv 3 DSOTRealQ3 DSOTRealR3 κ ({1} : Finset (Fin 3)))).link
        (feedbackEnv 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) κ z)) (κ + 1)
  simpa only [Nat.max_eq_right (Nat.zero_le 1), Nat.one_mul] using hl

private example :
    (randSFEOfDolevStrongBitOTThresholdSource 3 1 bitsPort).Eligible bitsPort
        (doublingAdv 3 DSOTRealQ3 DSOTRealR3) ∧
      (randSFEOfDolevStrongBitOTThresholdSource 3 1 bitsPort).Tests (sfeFamilyPartyPort 3) bitsPort
        (doublingAdv 3 DSOTRealQ3 DSOTRealR3) {1}
        (feedbackEnv 3 (SFEInput (List Bool)) (SFEOutput (List Bool))) ∧
      Computational.Close
        (exec (randSFEProtocolOfDolevStrongBitOT 3 1 rotWidth rotWidth rotOut (randRotFamily 3))
          (doublingAdv 3 DSOTRealQ3 DSOTRealR3) {1}
          (feedbackEnv 3 (SFEInput (List Bool)) (SFEOutput (List Bool))))
        (exec (fsfeRandCircuitFamily 3 rotWidth rotWidth rotOut (randRotFamily 3)).toProtocol
          (compSim (randSFESimOfDolevStrongBitOT 3 1 rotWidth rotWidth rotOut (randRotFamily 3))
            (doublingAdv 3 DSOTRealQ3 DSOTRealR3)) {1}
          (feedbackEnv 3 (SFEInput (List Bool)) (SFEOutput (List Bool)))) := by
  have hw := computable_rotWidth
  have hc := computable_randRotFamily_code 3
  let rport := randSFEOfDolevStrongBitOTRealNetPort 3
  have hE : (randSFEOfDolevStrongBitOTThresholdSource 3 1 bitsPort).Eligible bitsPort
      (doublingAdv 3 DSOTRealQ3 DSOTRealR3) :=
    ⟨doublingAdv_isPPT 3 rport, doublingAdv_steady 3 rport⟩
  have hZ : (feedbackEnv 3 (SFEInput (List Bool)) (SFEOutput (List Bool))).IsPPT
      (sfeFamilyPartyPort 3) bitsPort := feedbackEnv_isPPT 3 (sfeFamilyPartyPort 3)
  have hfb : (randSFEOfDolevStrongBitOTThresholdSource 3 1 bitsPort).Tests (sfeFamilyPartyPort 3)
      bitsPort (doublingAdv 3 DSOTRealQ3 DSOTRealR3) {1}
      (feedbackEnv 3 (SFEInput (List Bool)) (SFEOutput (List Bool))) :=
    ⟨hZ, .inl (by decide), .inr ⟨Polynomial.X + 1, fun κ z => by
      simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using
        hlink_echo_bitOT κ z⟩⟩
  have wU := randSFEOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le
    (t := 1) (randRotFamily 3) hw hw hc hE
  refine ⟨hE, hfb, fun draw _ => ?_⟩
  refine negligible_of_le (negligible_randSFEOfDolevStrongBitOTErr (q := fun κ => κ + 1)
    (randRotFamily 3) polynomiallyBounded_rotCap3 (by fun_prop)) fun κ => ?_
  exact wU.bound κ (κ + 1) {1} _ draw ⟨.inl (by decide), .inr fun z _ => hlink_echo_bitOT κ z⟩

private example :
    let echo := doublingAdv 3 DSOTRealQ3 DSOTRealR3
    let S := compSim dsOTSim31 echo
    let Z := feedbackEnv 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
    let F := (fsfeRandCircuitFamily 3 rotWidth rotWidth rotOut (randRotFamily 3)).toProtocol
    let src := randSFEOfDolevStrongBitOTThresholdSource 3 1 bitsPort
    let csrc := randSFEOfDolevStrongBitOTExecCutThresholdSource 3 1 bitsPort
    let ctgt := randSFEExecCutTarget 3 rotWidth rotWidth rotOut (randRotFamily 3) bitsPort
    ¬ ctgt.Tests (sfeFamilyPartyPort 3) bitsPort S {1} Z ∧
      ¬ csrc.Tests (sfeFamilyPartyPort 3) bitsPort echo {1} Z ∧
      ¬ Nonempty (Computational.Witness (sfeFamilyPartyPort 3) bitsPort src ctgt dsOTProto31 F
        echo S) := by
  intro echo S Z F src csrc ctgt
  have hw := computable_rotWidth
  have hc := computable_randRotFamily_code 3
  let rport := randSFEOfDolevStrongBitOTRealNetPort 3
  have hE : src.Eligible bitsPort echo := ⟨doublingAdv_isPPT 3 rport, doublingAdv_steady 3 rport⟩
  have hZ : Z.IsPPT (sfeFamilyPartyPort 3) bitsPort := feedbackEnv_isPPT 3 (sfeFamilyPartyPort 3)
  have hfb : src.Tests (sfeFamilyPartyPort 3) bitsPort echo {1} Z :=
    ⟨hZ, .inl (by decide), .inr ⟨Polynomial.X + 1, fun κ z => by
      simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using
        hlink_echo_bitOT κ z⟩⟩
  have wC := randSFEOfDolevStrongBitOT_execCut_witness_of_syncBarrier_of_card_le
    (t := 1) (randRotFamily 3) hw hw hc hE
  have hrej : ¬ ctgt.Tests (sfeFamilyPartyPort 3) bitsPort S {1} Z := fun h =>
    not_adversaryCap_feedbackEnv (sfeFamilyPartyPort 3) {1}
      (compSim_doublingAdv_handle dsOTSim31 {1}) h.2.1
  exact ⟨hrej, fun h => hrej (wC.carry {1} Z h), fun ⟨wit⟩ => hrej (wit.carry {1} Z hfb)⟩

-- Premature-output `eagerProto` refutes uncapped and `Profile.execCut` `EmulatesOn` for
-- `OfDolevStrong` at every threshold `t` (including `t = 0`).
private example (t : ℕ) :
    let F := (fsfeRandCircuitFamily 3 rotWidth rotWidth rotOut (randRotFamily 3)).toProtocol
    let dDS : RandSFEOfDolevStrongNetR 3 := .inl ()
    let eDS : Protocol 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongNetQ 3) (RandSFEOfDolevStrongNetR 3) := eagerProto 3 dDS
    ¬ Computational.EmulatesOn (sfeFamilyPartyPort 3) bitsPort
        (randSFEOfDolevStrongThresholdSource 3 t bitsPort)
        (maliciousGMWCircuitFamilyTarget 3 (List Bool) (List Bool)) eDS F ∧
      ¬ Computational.EmulatesOn (sfeFamilyPartyPort 3) bitsPort
        (randSFEOfDolevStrongExecCutThresholdSource 3 t bitsPort)
        (randSFEExecCutTarget 3 rotWidth rotWidth rotOut (randRotFamily 3) bitsPort) eDS F := by
  intro F dDS eDS
  let aDS := doublingAdv 3 DSRealQ3 DSRealR3
  let rDS := randSFEOfDolevStrongRealNetPort 3
  have hDS : (randSFEOfDolevStrongThresholdSource 3 t bitsPort).Eligible bitsPort aDS :=
    ⟨doublingAdv_isPPT 3 rDS, doublingAdv_steady 3 rDS⟩
  obtain ⟨hp, hc⟩ := earlyPoll_isPPT_and_cost 3 bitsPort
  have h0 : (∅ : Finset (Fin 3)).card ≤ t ∨ (∅ : Finset (Fin 3)) = Finset.univ := .inl (by simp)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, w⟩ := h aDS hDS
    exact not_close_eager_earlyPoll (randRotFamily 3) dDS aDS S
      (w.close ∅ (earlyPoll 3) ⟨hp, h0⟩)
  · obtain ⟨S, w⟩ := h aDS hDS
    exact not_close_eager_earlyPoll (randRotFamily 3) dDS aDS S
      (w.close ∅ (earlyPoll 3) ⟨hp, h0, hc⟩)

-- Premature-output `eagerProto` refutes uncapped and `Profile.execCut` `EmulatesOn` for
-- commitment-free `OfDolevStrongBitOT` at every threshold `t` (including `t = 0`).
private example (t : ℕ) :
    let F := (fsfeRandCircuitFamily 3 rotWidth rotWidth rotOut (randRotFamily 3)).toProtocol
    let dOT : RandSFEOfDolevStrongBitOTNetR 3 := .inl ()
    let eOT : Protocol 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfDolevStrongBitOTNetQ 3) (RandSFEOfDolevStrongBitOTNetR 3) := eagerProto 3 dOT
    ¬ Computational.EmulatesOn (sfeFamilyPartyPort 3) bitsPort
        (randSFEOfDolevStrongBitOTThresholdSource 3 t bitsPort)
        (maliciousGMWCircuitFamilyTarget 3 (List Bool) (List Bool)) eOT F ∧
      ¬ Computational.EmulatesOn (sfeFamilyPartyPort 3) bitsPort
        (randSFEOfDolevStrongBitOTExecCutThresholdSource 3 t bitsPort)
        (randSFEExecCutTarget 3 rotWidth rotWidth rotOut (randRotFamily 3) bitsPort) eOT F := by
  intro F dOT eOT
  let aOT := doublingAdv 3 DSOTRealQ3 DSOTRealR3
  let rOT := randSFEOfDolevStrongBitOTRealNetPort 3
  have hOT : (randSFEOfDolevStrongBitOTThresholdSource 3 t bitsPort).Eligible bitsPort aOT :=
    ⟨doublingAdv_isPPT 3 rOT, doublingAdv_steady 3 rOT⟩
  obtain ⟨hp, hc⟩ := earlyPoll_isPPT_and_cost 3 bitsPort
  have h0 : (∅ : Finset (Fin 3)).card ≤ t ∨ (∅ : Finset (Fin 3)) = Finset.univ := .inl (by simp)
  have hdown : ∀ i j : Fin 3, i < j → j ∈ (∅ : Finset (Fin 3)) → i ∈ (∅ : Finset (Fin 3)) := by
    decide
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, w⟩ := h aOT hOT
    exact not_close_eager_earlyPoll (randRotFamily 3) dOT aOT S
      (w.close ∅ (earlyPoll 3) ⟨hp, h0, .inl hdown⟩)
  · obtain ⟨S, w⟩ := h aOT hOT
    exact not_close_eager_earlyPoll (randRotFamily 3) dOT aOT S
      (w.close ∅ (earlyPoll 3) ⟨hp, hc, h0⟩)

/-! ### Hidden-randomness & single-share sharpness witnesses (`n = 3, t = 1`) -/

private def coinFlip3 (_ : ℕ) : Circuit Boolean.signature (3 * 0 + 1) (3 * 1) :=
  Circuit.wiring _ fun _ => 0

private def firstShare3 (_ : ℕ) : Circuit Boolean.signature (3 * (0 + 1)) (3 * 1) :=
  Circuit.wiring _ fun _ => 0

private abbrev flipProt3 :=
  (fsfeRandCircuitFamily 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlip3).toProtocol

private def firstShareProto3 : Protocol 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ RoutedNetQ 3 (SFEInput (List Bool)) (SFEBackdoor 3))
    (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 3)) :=
  compose (randSFEHybrid 3 fun _ => 1)
    (fsfeCircuitFamily 3 (fun _ => 0 + 1) (fun _ => 1) firstShare3).toProtocol

private def isOutputBit (b : Bool) : Option (SFEOutput (List Bool)) → Bool
  | some (.output [x]) => x == b
  | _ => false

private def coinFlip1 (_ : ℕ) : Circuit Boolean.signature (1 * 0 + 1) (1 * 1) :=
  Circuit.wiring _ fun _ => 0

private abbrev flipProt1 :=
  (fsfeRandCircuitFamily 1 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlip1).toProtocol

private def hiddenRandEnv1 {Q R : Type} (q : Q) :
    Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R := fun _ _ =>
  ProbOracleComp.query (spec := execSpec 1 _ _ Q R) (.inl (0, .input [])) >>= fun _ =>
    ProbOracleComp.query (spec := execSpec 1 _ _ Q R) (.inr q) >>= fun _ =>
      ProbOracleComp.query (spec := execSpec 1 _ _ Q R) (.inl (0, .query)) >>= fun o =>
        pure (isOutputBit true o)

private def flipState1 (κ : ℕ) (r : List Bool) (s : (corruptRouter ∅ (flipProt1 κ ∅)).State) :
    (corruptRouter ∅ (flipProt1 κ ∅)).State :=
  ⟨{ s.base with sfe := { s.base.sfe with inputs := fun _ => some [] } }, r⟩

private def mkExec1 {Q R : Type} {S : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (SFEBackdoor 1) (SFEBackdoorReply 1) Q R} {κ : ℕ} (s₁ : (S κ ∅).State)
    (s₂ : (corruptRouter ∅ (flipProt1 κ ∅)).State) : (execMachine flipProt1 S κ ∅).State := (s₁, s₂)

private theorem runFrom_liftNet_flipProt1_empty (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (netSpec (RoutedNetQ 1 (SFEInput (List Bool)) (SFEBackdoor 1))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 1))) α)
    (s : (corruptRouter ∅ (flipProt1 κ ∅)).State) (hs : s.base.sfe.inputs = fun _ => some [])
    (r : List Bool) :
    Machine.closeEval ((corruptRouter ∅ (flipProt1 κ ∅)).runFrom (liftNet prog)
      (flipState1 κ r s)) = (Machine.closeEval ((corruptRouter ∅ (flipProt1 κ ∅)).runFrom
        (liftNet prog) s)).map fun p => (p.1, flipState1 κ r p.2) := by
  have h := Machine.runFrom_interpret_intertwine (corruptRouter ∅ (flipProt1 κ ∅))
    (corruptRouter ∅ (flipProt1 κ ∅))
    (fun q => ProbOracleComp.query (spec := protocolSpec 1 _ _ _ _) (.inr q))
    (fun q => ProbOracleComp.query (spec := protocolSpec 1 _ _ _ _) (.inr q))
    (fun _ => True) (fun s₁ s₂ => s₁ = flipState1 κ r s₂ ∧ s₂.base.sfe.inputs = fun _ => some [])
    prog (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    (flipState1 κ r s) s ⟨rfl, hs⟩ pure (fun p => pure (p.1, flipState1 κ r p.2))
    (fun _ _ _ hR => by rw [hR.1]) fun q s₁' s₂' k₁ k₂ _ hR hk => by
      rcases hR with ⟨rfl, hin⟩
      rcases q with ⟨i, x⟩ | bq
      · rw [Machine.runFrom_query, Machine.runFrom_query,
          corruptRouter_handle_inr_inl_of_notMem ∅ (flipProt1 κ ∅) (by simp)]
        simpa only [StateT.run_pure, pure_bind] using hk (.inl none) _ _ ⟨rfl, hin⟩
      · refine (congrArg (· >>= k₁) ((Machine.runFrom_query _ _ _).trans
          (ProbOracleComp.sample_pure _))).trans ((pure_bind _ k₁).trans ?_)
        refine Eq.trans ?_ ((congrArg (· >>= k₂) ((Machine.runFrom_query _ _ _).trans
          (ProbOracleComp.sample_pure _))).trans (pure_bind _ k₂)).symm
        rcases s₂' with ⟨⟨sp, ⟨ins, del, ab⟩⟩, tp⟩
        dsimp only at hin
        subst hin
        cases bq <;> simp only [flipState1, SFEFamilyState.backdoor, SFEState.backdoor] <;>
          (try split_ifs with hc <;> simp only [hc, ↓reduceIte]) <;> apply hk <;> exact ⟨rfl, rfl⟩
  rw [bind_pure] at h
  simpa only [liftNet, Machine.liftRightProgram, Machine.closeEval_bind, Machine.closeEval_pure,
    PMF.map, Function.comp_def] using congrArg Machine.closeEval h

private theorem eval_ideal_hiddenRandEnv1_le {Q R : Type} (q : Q)
    (S : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 1) (SFEBackdoorReply 1) Q R) (κ : ℕ) (z : List Bool) :
    (exec flipProt1 S ∅ (hiddenRandEnv1 q) κ z).eval true ≤ 2⁻¹ := by
  let b₁ : (corruptRouter ∅ (flipProt1 κ ∅)).State :=
    ⟨{ secParam := κ, sfe := { inputs := fun _ => some [] } }, []⟩
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  refine Probability.PMF.bind_apply_le_on_support _ fun s hs => ?_
  have hs₂ : s.2 = ⟨{ secParam := κ }, [false]⟩ :=
    (PMF.mem_support_pure_iff _ _).mp (mem_support_execMachine_init hs).2
  let s₁ : (S κ ∅).State := s.1
  have hstep1 : Machine.closeEval (((execMachine flipProt1 S κ ∅).handle
      (.inl (0, .input []))).run s) = (BitString.uniformList 1).map fun r =>
        (none, mkExec1 (S := S) s₁ (flipState1 κ r b₁)) := by
    have hup : Function.update (fun _ : Fin 1 => (none : Option (List Bool))) 0 (some []) =
        fun _ => some [] := funext fun j => by rw [Fin.eq_zero j, Function.update_self]
    refine (congrArg Machine.closeEval (execMachine_handle_inl_of_notMem _ _ _ _ (by simp)
      _ s)).trans ((Machine.closeEval_map _ _).trans ?_)
    simp [hs₂, flipProt1, fsfeRandCircuitFamily, IdealFunctionality.toProtocol, StateT.run,
      RandSFEFamilyState.input, SFEFamilyState.submit, SFEState.input, SFEState.allSubmitted,
      hup, BitString.eval_uniformBits, PMF.map_comp, b₁, flipState1, mkExec1]
    rfl
  rw [hiddenRandEnv1, Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
    hstep1, PMF.map_bind, PMF.bind_map]
  simp only [Function.comp_def, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeEval_bind, PMF.map_bind]
  rw [Probability.PMF.bind_congr_on_support _ _ _ fun r _ => by
      rw [execMachine_handle_inr flipProt1 S κ ∅ q (mkExec1 (S := S) s₁ (flipState1 κ r b₁)),
        Machine.closeEval_map, show (mkExec1 (S := S) s₁ (flipState1 κ r b₁)).1 = s₁ from rfl,
        show (mkExec1 (S := S) s₁ (flipState1 κ r b₁)).2 = flipState1 κ r b₁ from rfl,
        runFrom_liftNet_flipProt1_empty κ _ b₁ rfl r, PMF.map_comp, PMF.bind_map], PMF.bind_comm]
  refine Probability.PMF.bind_apply_le_on_support _ fun y _ => ?_
  rw [PMF.bind_apply]
  refine (tsum_le_tsum (g := fun r => if r = [true] then (BitString.uniformList 1) r else 0)
    fun r => ?_).trans (by simp [BitString.uniformList_apply])
  rcases r with _ | ⟨_ | _, _ | _⟩
  · simp [BitString.uniformList_apply]
  · have hq0 : ((Machine.closeEval (((execMachine flipProt1 S κ ∅).handle (.inl (0, .query))).run
        (mkExec1 (S := S) y.1.2 (flipState1 κ [false] y.2)))).bind fun b =>
          PMF.map Prod.fst (Machine.closeEval ((execMachine flipProt1 S κ ∅).runFrom
            (pure (isOutputBit true b.1)) b.2))) true = 0 := by
      have hst : Machine.closeEval (((execMachine flipProt1 S κ ∅).handle (.inl (0, .query))).run
          (mkExec1 (S := S) y.1.2 (flipState1 κ [false] y.2))) = PMF.pure ((flipState1 κ [false]
            y.2).base.sfe.partyOutput (randCircuitEval 1 0 1 1 (coinFlip1 y.2.base.secParam)
              [false]) 0, mkExec1 (S := S) y.1.2 (flipState1 κ [false] y.2)) :=
        (congrArg Machine.closeEval (execMachine_handle_inl_of_notMem _ _ _ _ (by simp) _ _)).trans
          (by simp [flipProt1, fsfeRandCircuitFamily, IdealFunctionality.toProtocol, StateT.run,
            RandSFEFamilyState.input, flipState1, mkExec1])
      rw [hst, PMF.pure_bind]
      cases hdel : y.2.base.sfe.delivered 0 <;> cases hab : y.2.base.sfe.aborted <;>
        simp [Machine.runFrom_pure, SFEState.partyOutput, SFEState.eval?, flipState1,
          isOutputBit, hdel, hab] <;> rfl
    simpa only [Function.comp_def, mkExec1, List.cons.injEq, Bool.false_eq_true, false_and,
      ↓reduceIte] using (mul_eq_zero_of_right ((BitString.uniformList 1) [false]) hq0).le
  · simp [BitString.uniformList_apply]
  · simp only [↓reduceIte]
    exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
  · simp [BitString.uniformList_apply]

-- Hidden-randomness sharpness witnesses (`Cset = ∅`): (1) premature `eagerProto 1 d` fails to
-- emulate `flipProt1` with advantage `≥ 1/2` against EVERY `(A, S)`; (2) even delivery-gated
-- deterministic `fsfe (fun _ _ => [true])` (which passes `earlyPoll`) fails with advantage `≥ 1/2`
-- against EVERY simulator `S`; (3) both `randSFEProtocolOfDolevStrong` and
-- `randSFEProtocolOfDolevStrongBitOT` achieve advantage `0` on `hiddenRandEnv1` at `n = 1`.
private example {NQ NR Q R : Type} (d : NR) (q : Q) (κ : ℕ) (z : List Bool)
    (A : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR Q R)
    (S : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 1) (SFEBackdoorReply 1) Q R) :
    2⁻¹ ≤ advantage (eagerProto 1 d) flipProt1 A S ∅ (hiddenRandEnv1 q) κ z := by
  have hreal : (exec (eagerProto 1 d) A ∅ (hiddenRandEnv1 q) κ z).eval = PMF.pure true := by
    rw [exec, Machine.eval_run_eq_bind_closeEval]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_).trans (PMF.bind_const _ _)
    rw [hiddenRandEnv1]
    simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
      execMachine_handle_inl_of_notMem _ _ _ _ (by simp : (0 : Fin 1) ∉ (∅ : Finset (Fin 1))),
      Machine.closeEval_map, Machine.runFrom_pure, Machine.closeEval_pure, PMF.map_bind]
    simp only [eagerProto, StateT.run, Machine.closeEval_pure, PMF.pure_map, PMF.pure_bind,
      isOutputBit, beq_self_eq_true, PMF.bind_const]
  have hid := ENNReal.toReal_mono (by simp) (eval_ideal_hiddenRandEnv1_le q S κ z)
  rw [advantage, hreal, ← NNReal.coe_le_coe, Game.coe_advantage_pure_true_left]
  norm_num at hid ⊢
  linarith

private example (κ : ℕ) (z : List Bool)
    (S : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 1) (SFEBackdoorReply 1)
      (RoutedNetQ 1 (SFEInput (List Bool)) (SFEBackdoor 1))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 1))) :
    let Fdet := (fsfe (fun (_ : Fin 1 → List Bool) (_ : Fin 1) => [true])).toProtocol
    (exec Fdet (dummyAdversary 1 _ _) ∅ (earlyPoll 1) κ z).eval = PMF.pure false ∧
      2⁻¹ ≤ advantage Fdet flipProt1 (dummyAdversary 1 _ _) S ∅
        (hiddenRandEnv1 (.inr (.deliver 0))) κ z := by
  intro Fdet
  let s₀ : (corruptRouter ∅ (Fdet κ ∅)).State := {}
  have hearly : (exec Fdet (dummyAdversary 1 _ _) ∅ (earlyPoll 1) κ z).eval = PMF.pure false := by
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval,
      show (corruptRouter ∅ (Fdet κ ∅)).init.eval = PMF.pure s₀ from rfl, PMF.pure_bind]
    exact PMF.pure_map (Prod.fst : Bool × SFEState 1 (List Bool) → Bool) (false, _)
  have hdet : (exec Fdet (dummyAdversary 1 _ _) ∅
      (hiddenRandEnv1 (.inr (.deliver 0))) κ z).eval = PMF.pure true := by
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval,
      show (corruptRouter ∅ (Fdet κ ∅)).init.eval = PMF.pure s₀ from rfl, PMF.pure_bind]
    exact PMF.pure_map (Prod.fst : Bool × SFEState 1 (List Bool) → Bool) (true, _)
  have hid := ENNReal.toReal_mono (by simp)
    (eval_ideal_hiddenRandEnv1_le (.inr (.deliver 0)) S κ z)
  refine ⟨hearly, ?_⟩
  rw [advantage, hdet, ← NNReal.coe_le_coe, Game.coe_advantage_pure_true_left]
  norm_num at hid ⊢
  linarith

private example (κ : ℕ) (z : List Bool) :
    advantage (randSFEProtocolOfDolevStrong 1 0 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlip1)
        flipProt1 (dummyAdversary 1 _ _)
        (compSim (randSFESimOfDolevStrong 1 0 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlip1)
          (dummyAdversary 1 _ _))
        ∅ (hiddenRandEnv1 (.inr (.inl ()))) κ z = 0 ∧
      advantage (randSFEProtocolOfDolevStrongBitOT 1 0 (fun _ => 0) (fun _ => 1) (fun _ => 1)
          coinFlip1) flipProt1 (dummyAdversary 1 _ _)
        (compSim (randSFESimOfDolevStrongBitOT 1 0 (fun _ => 0) (fun _ => 1) (fun _ => 1)
          coinFlip1) (dummyAdversary 1 _ _))
        ∅ (hiddenRandEnv1 (.inr (.inl ()))) κ z = 0 := by
  refine ⟨?_, ?_⟩
  · rw [advantage, eval_exec_randSFEOfDolevStrong_eq_of_le_one le_rfl 0 _ _ _ _ _ ∅ _ κ z]
    exact Game.advantage_self _
  · rw [advantage, eval_exec_randSFEOfDolevStrongBitOT_eq_of_le_one le_rfl 0 _ _ _ _ _ ∅ _ κ z]
    exact Game.advantage_self _

-- Single-share sharpness witness (`n = 3, Cset = {0}`): omitting honest shares (`firstShareProto3`)
-- lets corrupted party `0` force `[false]` with probability `1`, whereas `xorRandCircuit` depends
-- strictly on every party's share `i : Fin 3`.
private example (κ : ℕ) (z : List Bool) :
    let zeroShareEnv3 : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFERealQ 3) (RandSFERealR 3) := fun _ _ => do
        let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ (RandSFERealQ 3) (RandSFERealR 3))
          (.inl (1, .input []))
        let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ (RandSFERealQ 3) (RandSFERealR 3))
          (.inl (2, .input []))
        let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ (RandSFERealQ 3) (RandSFERealR 3))
          (.inr (.inr (.inr (.inl (0, .input [false])))))
        let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ (RandSFERealQ 3) (RandSFERealR 3))
          (.inr (.inr (.inr (.inr (.deliver 1)))))
        let o ← ProbOracleComp.query (spec := execSpec 3 _ _ (RandSFERealQ 3) (RandSFERealR 3))
          (.inl (1, .query))
        pure (isOutputBit false o)
    (exec firstShareProto3 (dummyAdversary 3 _ _) {0} zeroShareEnv3 κ z).eval = PMF.pure true ∧
      (∀ i : Fin 3,
        circuitFamilyEval 3 1 1
          (xorRandCircuit 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlip3 κ)
          (fun _ => [false]) 1 ≠
        circuitFamilyEval 3 1 1
          (xorRandCircuit 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlip3 κ)
          (Function.update (fun _ => [false]) i [true]) 1) := by
  intro zeroShareEnv3
  refine ⟨?_, fun i => ?_⟩
  · let M := corruptRouter {0} (firstShareProto3 κ {0})
    let s₀ : M.State := (PUnit.unit, { secParam := κ })
    let st₁ r₁ := SFEFamilyState.input (fun _ => 0 + 1) (fun _ => 1) firstShare3 1
      (.input ([] ++ r₁)) { secParam := κ }
    let s₁ r₁ : M.State := (PUnit.unit, (st₁ r₁).2)
    let st₂ r₁ r₂ := SFEFamilyState.input (fun _ => 0 + 1) (fun _ => 1) firstShare3 2
      (.input ([] ++ r₂)) (st₁ r₁).2
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval,
      show M.init.eval = PMF.pure s₀ from rfl, PMF.pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
      show (M.handle (.inl (1, .input []))).run s₀ =
        ProbOracleComp.sample (BitString.uniformBits 1) >>= fun r₁ =>
          pure ((st₁ r₁).1, s₁ r₁) from rfl]
    simp only [Machine.closeEval_bind, Machine.closeEval_sample, BitString.eval_uniformBits,
      Machine.closeEval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun r₁ hr₁ => ?_).trans (PMF.bind_const _ _)
    obtain ⟨b₁, rfl⟩ := List.length_eq_one_iff.mp (BitString.length_of_mem_support_uniformList hr₁)
    rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
      show (M.handle (.inl (2, .input []))).run (s₁ [b₁]) =
        ProbOracleComp.sample (BitString.uniformBits 1) >>= fun r₂ =>
          pure (((st₂ [b₁] r₂).1, (PUnit.unit, (st₂ [b₁] r₂).2)) : _ × M.State) from rfl]
    simp only [Machine.closeEval_bind, Machine.closeEval_sample, BitString.eval_uniformBits,
      Machine.closeEval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun r₂ hr₂ => ?_).trans (PMF.bind_const _ _)
    obtain ⟨b₂, rfl⟩ := List.length_eq_one_iff.mp (BitString.length_of_mem_support_uniformList hr₂)
    cases b₁ <;> cases b₂ <;>
      exact PMF.pure_map (Prod.fst : Bool × (PUnit × SFEFamilyState 3) → Bool) (true, _)
  · have hx : ∀ j : Fin 3, ([] : List Bool).length = 0 := fun _ => rfl
    have hr0 : ∀ j : Fin 3, ([false] : List Bool).length = 1 := fun _ => rfl
    have hr1 : ∀ j : Fin 3, (Function.update (fun _ : Fin 3 => [false]) i [true] j).length = 1 :=
      fun j => by by_cases hji : j = i <;> simp [hji]
    have hcf : coinFlip3 κ = coinFlip3 0 := rfl
    simpa only [List.nil_append] using (by
      rw [circuitFamilyEval_xorRandCircuit 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlip3 κ hx
          hr0 1,
        circuitFamilyEval_xorRandCircuit 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlip3 κ hx
          hr1 1, hcf]
      fin_cases i <;> decide :
        circuitFamilyEval 3 1 1
          (xorRandCircuit 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlip3 κ)
          (fun _ => [] ++ [false]) 1 ≠
        circuitFamilyEval 3 1 1
          (xorRandCircuit 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlip3 κ)
          (fun j => [] ++ Function.update (fun _ => [false]) i [true] j) 1)

-- Positive 3-party `coinFlip3` realization (`t = 1 < 3, Cset = {0}`): both
-- `randSFEProtocolOfDolevStrong` and `randSFEProtocolOfDolevStrongBitOT` realize `flipProt3` into
-- `Profile.execCut` with concrete advantage `< 1/2` at `κ = 35`.
private example {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) (z : List Bool)
    (ZDS : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) DSRealQ3 DSRealR3)
    (ZOT : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) DSOTRealQ3 DSOTRealR3) :
    Computational.EmulatesOn (sfeFamilyPartyPort 3) ctl
        (randSFEOfDolevStrongExecCutThresholdSource 3 1 ctl)
        (randSFEExecCutTarget 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlip3 ctl)
        (randSFEProtocolOfDolevStrong 3 1 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlip3)
        flipProt3 ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 3) ctl
        (randSFEOfDolevStrongBitOTExecCutThresholdSource 3 1 ctl)
        (randSFEExecCutTarget 3 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlip3 ctl)
        (randSFEProtocolOfDolevStrongBitOT 3 1 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlip3)
        flipProt3 ∧
      advantage (randSFEProtocolOfDolevStrong 3 1 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlip3)
        flipProt3 (dummyAdversary 3 _ _)
        (compSim (randSFESimOfDolevStrong 3 1 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlip3)
          (dummyAdversary 3 _ _)) {0} ZDS 35 z < 2⁻¹ ∧
      advantage
        (randSFEProtocolOfDolevStrongBitOT 3 1 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlip3)
        flipProt3 (dummyAdversary 3 _ _)
        (compSim
          (randSFESimOfDolevStrongBitOT 3 1 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlip3)
          (dummyAdversary 3 _ _)) {0} ZOT 35 z < 2⁻¹ := by
  have hcode : ComputableInPolyTime (fun κ => (coinFlip3 κ).code) encUnary Boolean.encCode :=
    .const (encOut := Boolean.encCode) (coinFlip3 0).code
  have hds := advantage_randSFEOfDolevStrong_compSim_le 3 1 (fun _ => 0) (fun _ => 1) (fun _ => 1)
    coinFlip3 (dummyAdversary 3 _ _) (.inl (by decide) : ({0} : Finset (Fin 3)).card ≤ 1 ∨ _)
    ZDS 35 z
  have hot := advantage_randSFEOfDolevStrongBitOT_compSim_le_of_exact 3 1 (fun _ => 0) (fun _ => 1)
    (fun _ => 1) coinFlip3 (dummyAdversary 3 _ _) (Cset := ({0} : Finset (Fin 3)))
    (.inl (by decide)) (by decide) ZOT 35 z
  refine ⟨randSFEOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le
      (t := 1) coinFlip3 (.const 0) (.const 1) hcode,
    randSFEOfDolevStrongBitOT_emulatesOn_execCut_of_syncBarrier_of_card_le
      (t := 1) coinFlip3 (.const 0) (.const 1) hcode,
    hds.trans_lt ?_, hot.trans_lt ?_⟩
  · rw [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, size_xorRandCircuit]
    have hs : (coinFlip3 35).size = 0 := rfl
    rw [hs]
    norm_num
  · simp only [authGMWOfBitOTBaseErr, authGMWBitOTComErr, authGMWOfHCom2OTBaseErr,
      hComMulOfHCom2Err, authGMWWordErr, authGMWMultiCap, authGMWPairCap, mpGMWMultiStride,
      mpGMWPairStride, mulExtCap, mulSlotStride, mulCheckReps, mulOTLen, pairCount,
      gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, size_xorRandCircuit]
    have hs : (coinFlip3 35).size = 0 := rfl
    have hp : (pairList 3).length = 3 := by decide
    rw [hs, hp]
    norm_num

end CslibFrontierTests.Crypto.UCRandSFEDolevStrong
