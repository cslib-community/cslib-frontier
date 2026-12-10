/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.UniformNat

/-!
# Concrete computational UC bounds and endpoint transfers

Concrete `Game.IndistinguishableWithin` security bounds, auxiliary-input resource predicates,
endpoint transfers, concrete-to-asymptotic lifts, and strict `< 1` sharpness witnesses for the
uniform strict-PPT sampled UC execution model (`UC.Computational`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.Computational.WithinAuxLen`: concrete sampler support-length
  budget bounding every emitted auxiliary word `z` at parameter `k` by `len`.
* `Cslib.Crypto.Protocols.UC.Computational.WithinSamplerTime`: concrete halting-step budget on a
  `Sampler` matching `ComputesInTimeOn encUnary encBits` (see the `#5285` description-size
  caveat below).

## Main results

* `Cslib.Crypto.Protocols.UC.Computational.withinAuxLen_of_withinSamplerTime`,
  `Cslib.Crypto.Protocols.UC.Computational.withinAuxLen_of_isPPTOn`: extract auxiliary word-length
  budgets from concrete step bounds and `IsPPTOn encUnary encBits`.
* `Cslib.Crypto.Protocols.UC.Computational.sampled_eq_of_isQueryBounded_zero`,
  `Cslib.Crypto.Protocols.UC.Computational.sampled_eq_eval_empty_of_withinAuxLen_zero`:
  collapse `sampled` to single-word evaluation under `0`-coin or `0`-length samplers.
* `Cslib.Crypto.Protocols.UC.Computational.indistinguishableWithin_sampled_of_closeTo`,
  `Cslib.Crypto.Protocols.UC.Computational.indistinguishableWithin_sampled_auxLen_of_closeTo`,
  `Cslib.Crypto.Protocols.UC.Computational.closeTo_sampled_of_closeTo`: quantitative `CloseTo`
  and `Game.IndistinguishableWithin` transfer laws for `sampled`.
* `Cslib.Crypto.Protocols.UC.Computational.Close.of_indistinguishableWithin_auxLen`,
  `Cslib.Crypto.Protocols.UC.Computational.Close.of_indistinguishableWithin_time`,
  `Cslib.Crypto.Protocols.UC.Computational.Witness.of_indistinguishableWithin_auxLen`,
  `Cslib.Crypto.Protocols.UC.Computational.EmulatesOn.of_indistinguishableWithin_auxLen`:
  concrete-to-asymptotic bridges collapsing negligible polynomial-schedule bounds back to
  `UC.Computational.Close`, `Witness`, and `EmulatesOn`.
* `Cslib.Crypto.Protocols.UC.Computational.indistinguishableWithin_sampled_of_dummy`,
  `Cslib.Crypto.Protocols.UC.Computational.indistinguishableWithin_sampled_oneChild`: concrete
  `Game.IndistinguishableWithin` transfers through `absorbAdversary`/`compSim` and
  `innerTester`/`compose`.
* `Cslib.Crypto.Protocols.UC.Computational.Witness.isPPTOn_ideal_sampled`: under `ExecCap`, the
  sampled untruncated ideal experiment `fun k => draw k >>= fun z => exec F S C Z k z` is uniform
  strict PPT (`IsPPTOn encUnary encBool`) for every strict-PPT `Sampler`.
* `Cslib.Crypto.Protocols.UC.Computational.exists_sampled_exec_sharpness`: parameterized `< 1`
  concrete sharpness witness separating `WithinAuxLen k 0` (`0` error) from `WithinAuxLen k 1`
  (`num / 2 ^ b < 1` advantage attained by a uniform strict-PPT `0`-coin `Sampler`, refuting any
  tighter concrete bound and asymptotic `Close`).

## Model and scope

This module extends the typed, static-corruption, pull-based strict-PPT UC framework of
`UC.Computational` (`#6043`, `#11047`); it makes no claim about ITM UC (`[Canetti2020]`). As in
`Game.WithinTime` (`#5285`), `WithinSamplerTime` bounds halting step counts via
`ComputesInTimeOn` without bounding encoded machine description size, so computational lower
bounds under `WithinSamplerTime` require explicit description-size discipline whereas statistical
bounds under `WithinAuxLen` and concrete-to-asymptotic collapses back to `IsPPTOn` do not.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Computational

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Concrete auxiliary-input budgets and zero-coin / empty collapse -/

/-- Every auxiliary word emitted by `draw k` with positive probability has length at most `len`.
This is a pure distributional length predicate (immune to `#5285` description-size issues). -/
@[expose] def WithinAuxLen (k len : ℕ) (draw : Sampler) : Prop :=
  ∀ z ∈ (draw k).eval.support, z.length ≤ len

/-- At parameter `k`, `draw` is realized by a uniform halting fair-coin machine in `encUnary`
taking at most `t` steps on `(k, ·)`. Following `Game.WithinTime` (`#5285`), `ComputesInTimeOn`
leaves encoded machine description size unbounded. -/
@[expose] def WithinSamplerTime (k t : ℕ) (draw : Sampler) : Prop :=
  ∃ T : ℕ → ℕ, T k ≤ t ∧ ComputesInTimeOn encUnary encBits T draw

/-- A halting-step bound `t` on `draw k` bounds every supported auxiliary word length by `t`. -/
theorem withinAuxLen_of_withinSamplerTime {k t : ℕ} {draw : Sampler}
    (h : WithinSamplerTime k t draw) : WithinAuxLen k t draw := by
  obtain ⟨T, hle, hcomp⟩ := h
  intro z hz
  exact (hcomp.length_le k hz).trans hle

/-- Every uniform strict-PPT auxiliary-input sampler admits a polynomially bounded `WithinAuxLen`
schedule across all security parameters. -/
theorem withinAuxLen_of_isPPTOn {draw : Sampler} (hdraw : IsPPTOn encUnary encBits draw) :
    ∃ L : ℕ → ℕ, PolynomiallyBounded L ∧ ∀ k, WithinAuxLen k (L k) draw := by
  obtain ⟨c, d, hlen⟩ := hdraw.length_le
  refine ⟨fun k => c * (k + 1) ^ d, PolynomiallyBounded.of_forall_le c d fun _ => le_rfl, ?_⟩
  intro k z hz
  simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hlen k z hz

/-- A `0`-coin-query sampler `(draw k).IsQueryBounded 0` collapses `sampled` at parameter `k` to
evaluation at a single deterministic auxiliary word. -/
theorem sampled_eq_of_isQueryBounded_zero (run : Run) (draw : Sampler) (k : ℕ)
    (h0 : (draw k).IsQueryBounded 0) :
    ∃ z : List Bool, sampled run draw k = (run k z).eval := by
  cases hdraw : draw k with
  | pure z =>
    exact ⟨z, by rw [sampled, hdraw]; exact PMF.pure_bind _ _⟩
  | liftBind q cont =>
    rw [hdraw] at h0
    exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp h0).1 (by omega)

/-- A sampler supported only on `[]` (`WithinAuxLen k 0`) collapses `sampled` at `k` to
evaluating `run` at `[]`. -/
theorem sampled_eq_eval_empty_of_withinAuxLen_zero (run : Run) {draw : Sampler} {k : ℕ}
    (h0 : WithinAuxLen k 0 draw) :
    sampled run draw k = (run k []).eval := by
  have heval : (draw k).eval = PMF.pure [] := by
    ext z
    by_cases hz : z = []
    · subst hz
      rw [PMF.pure_apply, ← (draw k).eval.tsum_coe, tsum_eq_single []]
      · simp only [↓reduceIte]
      · intro w hw
        by_contra hne
        exact hw (List.eq_nil_of_length_eq_zero
          (Nat.eq_zero_of_le_zero (h0 w (((draw k).eval.mem_support_iff w).mpr hne))))
    · simp only [PMF.pure_apply, hz, ↓reduceIte]
      by_contra hne
      exact hz (List.eq_nil_of_length_eq_zero
        (Nat.eq_zero_of_le_zero (h0 z (((draw k).eval.mem_support_iff z).mpr hne))))
  simp only [sampled, heval, PMF.pure_bind]

/-! ### Quantitative `CloseTo` and `Game.IndistinguishableWithin` laws for `sampled` -/

/-- Support-restricted pointwise `CloseTo` on runs yields `Game.IndistinguishableWithin` for
`sampled` under an arbitrary sampler resource predicate `Within`. -/
theorem indistinguishableWithin_sampled_of_closeTo {Resource : Type*}
    {Within : ℕ → Resource → Sampler → Prop} {x y : Run} {ε : ℕ → Resource → ℝ≥0}
    (h : ∀ k r draw, Within k r draw →
      ∀ z ∈ (draw k).eval.support, CloseTo (x k z).eval (y k z).eval (ε k r)) :
    Game.IndistinguishableWithin (sampled x) (sampled y) Within ε :=
  fun k r draw hw => Game.advantage_bind_le_of_support (draw k).eval _ _ fun z hz =>
    Game.closeTo_iff_advantage_le.mp (h k r draw hw z hz)

/-- Length-monotone pointwise `CloseTo` on runs gives concrete `WithinAuxLen` security for
`sampled`. -/
theorem indistinguishableWithin_sampled_auxLen_of_closeTo {x y : Run} {ε : ℕ → ℕ → ℝ≥0}
    (hmono : ∀ k, Monotone (ε k)) (h : ∀ k z, CloseTo (x k z).eval (y k z).eval (ε k z.length)) :
    Game.IndistinguishableWithin (sampled x) (sampled y) WithinAuxLen ε :=
  indistinguishableWithin_sampled_of_closeTo fun k _ _draw hw z hz =>
    (h k z).mono (ENNReal.coe_le_coe.mpr (hmono k (hw z hz)))

/-- Changing both the auxiliary-input sampler (`δ`) and the UC execution on its support (`ε`) adds
their statistical distances under `sampled`. -/
theorem closeTo_sampled_of_closeTo {x y : Run} {draw₁ draw₂ : Sampler} {δ ε : ℝ≥0∞} {k : ℕ}
    (hdraw : CloseTo (draw₁ k).eval (draw₂ k).eval δ)
    (hrun : ∀ z ∈ (draw₂ k).eval.support, CloseTo (x k z).eval (y k z).eval ε) :
    CloseTo (sampled x draw₁ k) (sampled y draw₂ k) (δ + ε) :=
  hdraw.bind fun z hz => hrun z hz

/-! ### Concrete-to-asymptotic collapses for `Close` -/

/-- A concrete `WithinAuxLen` bound whose error is negligible along every polynomial length
schedule implies asymptotic `Close`. -/
theorem Close.of_indistinguishableWithin_auxLen {x y : Run} {ε : ℕ → ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin (sampled x) (sampled y) WithinAuxLen ε)
    (hneg : ∀ L : ℕ → ℕ, PolynomiallyBounded L → Negligible (fun k => ε k (L k))) :
    Close x y :=
  h.indistinguishable PolynomiallyBounded
    (fun _ hdraw =>
      let ⟨L, hL, hw⟩ := withinAuxLen_of_isPPTOn hdraw
      ⟨L, hL, Filter.Eventually.of_forall hw⟩)
    hneg

/-- A concrete `WithinSamplerTime` bound whose error is negligible along every polynomial step
schedule implies asymptotic `Close`. -/
theorem Close.of_indistinguishableWithin_time {x y : Run} {ε : ℕ → ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin (sampled x) (sampled y) WithinSamplerTime ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun k => ε k (T k))) :
    Close x y := by
  refine h.indistinguishable PolynomiallyBounded (fun draw hdraw => ?_) hneg
  obtain ⟨T, hTpoly, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hdraw
  have hT : PolynomiallyBounded T := by
    obtain ⟨c, d, hle⟩ := hTpoly.exists_le
    refine PolynomiallyBounded.of_forall_le c d fun k => ?_
    simpa only [encUnary_apply, List.length_replicate] using hle k
  exact ⟨T, hT, Filter.Eventually.of_forall fun k => ⟨T, le_rfl, hcomp⟩⟩

/-! ### Concrete endpoint transfers, asymptotic `Witness`/`EmulatesOn` lifts, and `ExecCap` -/

/-- Concrete `Witness.of_dummy` endpoint transfer: any `Game.IndistinguishableWithin` bound for
`(X, dummyAdversary)` vs `(F, D)` against `absorbAdversary C A Z` transfers with identical error
and resource predicate to `(X, A)` vs `(F, compSim D A)`. -/
theorem indistinguishableWithin_sampled_of_dummy
    {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type} {Resource : Type*}
    {Within : ℕ → Resource → Sampler → Prop}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    (D : ExecAdversary n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁))
    (A : ExecAdversary n I O N₁ R₁ Q R)
    (C : Finset (Fin n)) (Z : Environment n I O Q R) {ε : ℕ → Resource → ℝ≥0}
    (hdummy : Game.IndistinguishableWithin
      (sampled (exec X (dummyAdversary n _ _) C (absorbAdversary C A Z)))
      (sampled (exec F D C (absorbAdversary C A Z))) Within ε) :
    Game.IndistinguishableWithin
      (sampled (exec X A C Z))
      (sampled (exec F (compSim D A) C Z)) Within ε := by
  have hL : ∀ draw, sampled (exec X A C Z) draw =
      sampled (exec X (dummyAdversary n _ _) C (absorbAdversary C A Z)) draw := by
    intro draw; funext k; unfold sampled; congr 1; funext z; rw [exec_eq_exec_dummy]
  have hR : ∀ draw, sampled (exec F (compSim D A) C Z) draw =
      sampled (exec F D C (absorbAdversary C A Z)) draw := by
    intro draw; funext k; unfold sampled; congr 1; funext z; rw [exec_compSim]
  intro k r draw hw
  simpa only [hL draw, hR draw] using hdummy k r draw hw

/-- Concrete single-child endpoint transfer matching `oneChildWitness`: any
`Game.IndistinguishableWithin` bound for child `(X, dummyAdversary)` vs `(F, D)` against
`innerTester P C A Z` transfers to
`(compose P X, A)` vs `(compose P F, compSim (hybridSim D) A)`. -/
theorem indistinguishableWithin_sampled_oneChild
    {n : ℕ} {I O N B J K XQ XR FQ FR Q R : Type} {Resource : Type*}
    {Within : ℕ → Resource → Sampler → Prop}
    (P : HybridProtocol n I O N B J K) (X : Protocol n J K XQ XR) (F : Protocol n J K FQ FR)
    (D : ExecAdversary n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR))
    (A : ExecAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R)
    (C : Finset (Fin n)) (Z : Environment n I O Q R) {ε : ℕ → Resource → ℝ≥0}
    (hchild : Game.IndistinguishableWithin
      (sampled (exec X (dummyAdversary n _ _) C (innerTester P C A Z)))
      (sampled (exec F D C (innerTester P C A Z))) Within ε) :
    Game.IndistinguishableWithin
      (sampled (exec (compose P X) A C Z))
      (sampled (exec (compose P F) (compSim (hybridSim D) A) C Z)) Within ε := by
  intro k r draw hw
  simpa only [real_endpoint P X A C Z draw k, ideal_endpoint P F D A C Z draw k] using
    hchild k r draw hw

/-- Lift a concrete `WithinAuxLen` security guarantee across all admitted testers to an
asymptotic `UC.Computational.Witness`. -/
theorem Witness.of_indistinguishableWithin_auxLen
    {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {ε : Finset (Fin n) → Environment n I O Q R → ℕ → ℕ → ℝ≥0}
    (hsim : t.Eligible control S)
    (hcarry : ∀ C Z, p.Tests party control A C Z → t.Tests party control S C Z)
    (hconc : ∀ C Z, p.Tests party control A C Z →
      Game.IndistinguishableWithin (sampled (exec X A C Z)) (sampled (exec F S C Z))
        WithinAuxLen (ε C Z))
    (hneg : ∀ C Z, p.Tests party control A C Z →
      ∀ L : ℕ → ℕ, PolynomiallyBounded L → Negligible (fun k => ε C Z k (L k))) :
    Witness party control p t X F A S :=
  ⟨hsim, hcarry, fun C Z hz =>
    Close.of_indistinguishableWithin_auxLen (hconc C Z hz) (hneg C Z hz)⟩

/-- Lift per-adversary concrete `WithinAuxLen` simulators to asymptotic `EmulatesOn`. -/
theorem EmulatesOn.of_indistinguishableWithin_auxLen
    {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {ε : ExecAdversary n I O N₁ R₁ Q R → Finset (Fin n) → Environment n I O Q R →
      ℕ → ℕ → ℝ≥0}
    (h : ∀ A, p.Eligible control A → ∃ S, t.Eligible control S ∧
      (∀ C Z, p.Tests party control A C Z → t.Tests party control S C Z) ∧
      ∀ C Z, p.Tests party control A C Z →
        Game.IndistinguishableWithin (sampled (exec X A C Z)) (sampled (exec F S C Z))
          WithinAuxLen (ε A C Z))
    (hneg : ∀ A, p.Eligible control A → ∀ C Z, p.Tests party control A C Z →
      ∀ L : ℕ → ℕ, PolynomiallyBounded L → Negligible (fun k => ε A C Z k (L k))) :
    EmulatesOn party control p t X F := fun A hA =>
  let ⟨S, hsim, hcarry, hconc⟩ := h A hA
  ⟨S, Witness.of_indistinguishableWithin_auxLen hsim hcarry hconc (hneg A hA)⟩

/-- Under `ExecCap`, binding any uniform strict-PPT `Sampler` with the untruncated ideal
execution `exec F S C Z` yields a single uniform strict-PPT Boolean experiment realizing
`sampled (exec F S C Z) draw`. -/
theorem Witness.isPPTOn_ideal_sampled
    {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {net₂ : WordPort N₂ R₂}
    {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    (w : Witness party control p t X F A S)
    (htnet : t.network = WordPort.sum party net₂)
    {C : Finset (Fin n)} {Z : Environment n I O Q R}
    (htcap : t.Tests party control S C Z → ExecCap party net₂ control F S C Z)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hF : F.IsPPT party net₂)
    (hz : p.Tests party control A C Z)
    {draw : Sampler} (hdraw : IsPPTOn encUnary encBits draw) :
    IsPPTOn encUnary encBool (fun k => draw k >>= fun z => exec F S C Z k z) :=
  hdraw.bind_with (w.isPPT_ideal_exec htnet htcap hparty hF hz)

/-! ### Parameterized concrete `< 1` sharpness witness -/

private def silentCoinProto : Protocol 1 Bool Bool Unit Unit := fun _ _ => {
  State := Unit
  init := pure ()
  handle := fun q s => match q with
    | .inl _ => pure (some false, s)
    | .inr _ => pure ((), s)
}

private noncomputable def dyadicCoinProto (b num : ℕ) : Protocol 1 Bool Bool Unit Unit :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle := fun q s => match q with
      | .inl (_, trigger) =>
        if trigger then do
          let bit ← ProbOracleComp.sample ((fun x => decide (x < num)) <$>
            ProbComp.sampleBinaryNat b)
          pure (some bit, s)
        else pure (some false, s)
      | .inr _ => pure ((), s)
  }

private def headTriggerEnv :
    Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) := fun _ z =>
  match z with
  | [] => pure false
  | bit :: _ => do
    let r ← queryParty (Out := Bool) (AdvQ := RoutedNetQ 1 Bool Unit)
      (AdvR := RoutedNetR Bool Unit) (0 : Fin 1) bit
    pure (r.getD false)

private theorem eval_exec_dummy_headTriggerEnv (π : Protocol 1 Bool Bool Unit Unit) (k : ℕ)
    (s₀ : (corruptRouter (∅ : Finset (Fin 1)) (π k ∅)).State)
    (hinit : (corruptRouter (∅ : Finset (Fin 1)) (π k ∅)).init.eval = PMF.pure s₀)
    (outDist : Bool → ProbComp Bool)
    (hstep : ∀ (bit : Bool) (s : (π k ∅).State),
      Machine.closeEval (((π k ∅).handle (.inl (0, bit))).run s) =
        (outDist bit).eval.map (fun b => (some b, s)))
    (z : List Bool) :
    (exec π (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
        ∅ headTriggerEnv k z).eval =
      match z with
      | [] => PMF.pure false
      | bit :: _ => (outDist bit).eval := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, hinit, PMF.pure_bind]
  cases z with
  | nil =>
    dsimp only [headTriggerEnv]
    simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  | cons bit _ =>
    dsimp only [headTriggerEnv, queryParty]
    rw [Machine.runFrom_bind, Machine.runFrom_query,
      corruptRouter_handle_inl_of_notMem ∅ (π k ∅) (by decide),
      Machine.closeEval_bind, PMF.map_bind]
    simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    erw [hstep bit s₀, PMF.bind_map]
    exact PMF.bind_pure _

private theorem eval_exec_silentCoinProto (k : ℕ) (z : List Bool) :
    (exec silentCoinProto (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
        ∅ headTriggerEnv k z).eval =
      PMF.pure false := by
  let s₀ : (corruptRouter (∅ : Finset (Fin 1)) (silentCoinProto k ∅)).State := ()
  have heq := eval_exec_dummy_headTriggerEnv silentCoinProto k s₀ rfl (fun _ => pure false)
    (fun _ s => by
      dsimp only [silentCoinProto, Machine.closeEval, StateT.run]
      simp only [Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map]) z
  cases z <;> simpa using heq

private theorem eval_exec_dyadicCoinProto (b num k : ℕ) (z : List Bool) :
    (exec (dyadicCoinProto b num)
        (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
        ∅ headTriggerEnv k z).eval =
      match z with
      | [] => PMF.pure false
      | bit :: _ =>
        if bit then ProbComp.eval ((fun x => decide (x < num)) <$> ProbComp.sampleBinaryNat b)
        else PMF.pure false := by
  let s₀ : (corruptRouter (∅ : Finset (Fin 1)) (dyadicCoinProto b num k ∅)).State := ()
  let outDist : Bool → ProbComp Bool := fun bit =>
    if bit then (fun x => decide (x < num)) <$> ProbComp.sampleBinaryNat b else pure false
  have heq := eval_exec_dummy_headTriggerEnv (dyadicCoinProto b num) k s₀ rfl outDist
    (fun bit s => by
      cases bit <;> dsimp only [dyadicCoinProto, Machine.closeEval, StateT.run, outDist]
      · simp only [Bool.false_eq_true, ↓reduceIte, Machine.closeProgram_pure, ProbComp.eval_pure,
          PMF.pure_map]
      · simp only [↓reduceIte, Machine.closeProgram_bind, Machine.closeProgram_sample,
          Machine.closeProgram_pure, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
          PMF.bind_map, PMF.map_comp, Function.comp_def]
        rfl) z
  cases z with
  | nil => exact heq
  | cons bit rest =>
    rw [heq]
    cases bit <;> simp [outDist]

private theorem advantage_dyadicCoinProto_lt {b num : ℕ} (hlt : num < 2 ^ b) :
    Game.advantage (PMF.pure false)
      (ProbComp.eval ((fun x => decide (x < num)) <$> ProbComp.sampleBinaryNat b)) =
      (num : ℝ≥0) / (2 : ℝ≥0) ^ b := by
  have : NeZero (2 ^ b) := ⟨(Nat.pow_pos (by decide : 0 < 2)).ne'⟩
  have htrue :
      ProbComp.eval ((fun x => decide (x < num)) <$> ProbComp.sampleBinaryNat b) true =
        (num : ℝ≥0∞) / (2 ^ b : ℕ) := by
    rw [ProbComp.eval_map, ProbComp.eval_sampleBinaryNat, PMF.map_comp]
    simpa [Nat.min_eq_right hlt.le, Function.comp_def] using
      uniformFin_decide_lt (2 ^ b) num
  rw [Game.advantage_pure_false_left, Game.succProbability, htrue]
  have hdiv :
      (num : ℝ≥0∞) / (2 ^ b : ℕ) = (((num : ℝ≥0) / (2 : ℝ≥0) ^ b : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (pow_ne_zero b two_ne_zero)]
    push_cast
    rfl
  rw [hdiv, ENNReal.toNNReal_coe]

/-- **Parameterized concrete `< 1` sharpness witness:** for every binary precision `b` and
numerator `0 < num < 2 ^ b`, there exist UC protocols `X, Y`, adversary `A`, corruption set `C`,
and environment `Z` such that:
1. `exec X A C Z` always outputs `false`, and `(X, Y)` achieve exact `0` error at `WithinAuxLen k 0`
   and tight concrete `(num : ℝ≥0) / 2 ^ b < 1` error under `WithinAuxLen` for all `len ≥ 1`;
2. a deterministic (`0`-coin, `WithinAuxLen k 1`) uniform strict-PPT `Sampler` attains exact
   advantage `(num : ℝ≥0) / 2 ^ b`, refuting every concrete `WithinAuxLen` bound strictly smaller at
   `len = 1` as well as asymptotic `UC.Computational.Close`. -/
theorem exists_sampled_exec_sharpness (b num : ℕ) (hpos : 0 < num) (hlt : num < 2 ^ b) :
    ∃ (X Y : Protocol 1 Bool Bool Unit Unit)
      (A : ExecAdversary 1 Bool Bool Unit Unit (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (C : Finset (Fin 1))
      (Z : Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)),
      (∀ k z, (exec X A C Z k z).eval = PMF.pure false) ∧
      Game.IndistinguishableWithin (sampled (exec X A C Z)) (sampled (exec Y A C Z))
        WithinAuxLen (fun _ len => if len = 0 then 0 else (num : ℝ≥0) / (2 : ℝ≥0) ^ b) ∧
      (∃ draw : Sampler, IsPPTOn encUnary encBits draw ∧
        (∀ k, WithinAuxLen k 1 draw) ∧
        (∀ k, (draw k).IsQueryBounded 0) ∧
        (∀ k, Game.advantage (sampled (exec X A C Z) draw k)
          (sampled (exec Y A C Z) draw k) = (num : ℝ≥0) / (2 : ℝ≥0) ^ b) ∧
        ((num : ℝ≥0) / (2 : ℝ≥0) ^ b < 1) ∧
        (∀ ε : ℕ → ℕ → ℝ≥0, (∃ k, ε k 1 < (num : ℝ≥0) / (2 : ℝ≥0) ^ b) →
          ¬ Game.IndistinguishableWithin (sampled (exec X A C Z))
            (sampled (exec Y A C Z)) WithinAuxLen ε) ∧
        ¬ Close (exec X A C Z) (exec Y A C Z)) := by
  refine ⟨silentCoinProto, dyadicCoinProto b num,
    dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit), ∅,
    headTriggerEnv, eval_exec_silentCoinProto, ?_, ?_⟩
  · refine indistinguishableWithin_sampled_of_closeTo fun k len _draw hw z hz => ?_
    rw [eval_exec_silentCoinProto, Game.closeTo_iff_advantage_le]
    by_cases hlen : len = 0
    · subst hlen
      have hnil : z = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hw z hz))
      subst hnil
      rw [eval_exec_dyadicCoinProto]
      simp
    · simp only [hlen, ↓reduceIte]
      cases z with
      | nil =>
        rw [eval_exec_dyadicCoinProto]
        simp
      | cons bit rest =>
        rw [eval_exec_dyadicCoinProto]
        cases bit
        · simp
        · simp only [↓reduceIte, advantage_dyadicCoinProto_lt hlt, le_rfl]
  · refine ⟨fun _ => pure [true], (ComputableInPolyTime.const [true]).isPPTOn,
      fun _ _ hz => by simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; simp [hz],
      fun _ => OracleComp.IsCostBounded.pure [true] 0, fun k => ?_, ?_, ?_, ?_⟩
    · simp only [sampled, ProbComp.eval_pure, PMF.pure_bind, eval_exec_silentCoinProto,
        eval_exec_dyadicCoinProto, ↓reduceIte, advantage_dyadicCoinProto_lt hlt]
    · have hpow : (0 : ℝ≥0) < (2 : ℝ≥0) ^ b := pow_pos two_pos _
      rw [div_lt_one hpow]
      exact_mod_cast hlt
    · rintro ε ⟨k, hk⟩
      refine Game.IndistinguishableWithin.not_of_lt k 1 (fun _ => pure [true])
        (fun _ hz => by
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; simp [hz]) ?_
      simpa only [sampled, ProbComp.eval_pure, PMF.pure_bind, eval_exec_silentCoinProto,
        eval_exec_dyadicCoinProto, ↓reduceIte, advantage_dyadicCoinProto_lt hlt] using hk
    · intro hclose
      have hneg := hclose (fun _ => pure [true]) (ComputableInPolyTime.const [true]).isPPTOn
      have hadv : ∀ k, Game.advantage
          (sampled (exec silentCoinProto
            (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)) ∅ headTriggerEnv)
            (fun _ => pure [true]) k)
          (sampled (exec (dyadicCoinProto b num)
            (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)) ∅ headTriggerEnv)
            (fun _ => pure [true]) k) = (num : ℝ≥0) / (2 : ℝ≥0) ^ b := fun k => by
        simp only [sampled, ProbComp.eval_pure, PMF.pure_bind, eval_exec_silentCoinProto,
          eval_exec_dyadicCoinProto, ↓reduceIte, advantage_dyadicCoinProto_lt hlt]
      have hlim := hneg 0
      simp only [hadv, pow_zero, one_mul, tendsto_const_nhds_iff] at hlim
      have hpos_frac : (0 : ℝ≥0) < (num : ℝ≥0) / (2 : ℝ≥0) ^ b :=
        div_pos (Nat.cast_pos.mpr hpos) (pow_pos two_pos _)
      exact hpos_frac.ne' hlim

end Cslib.Crypto.Protocols.UC.Computational
