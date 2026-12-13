/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
-- Internal CommittedOT proof modules: reads unexposed definitions and private proof lemmas.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.PMFSwap

/-!
# Single-Step Closed Evaluation, Boolean-Lens Tape Intertwining, and Supermartingale Helpers

This internal proof-support module isolates the three generic engines used by the two-hop
unconditional UC committed-OT proof:

1. **Boolean-lens uniform-tape intertwining (`BoolLens`):**
   * `BoolLens.uniform_bind_eager`: absorbing an eager `unifBool` draw into a uniform finite tape.
   * `BoolLens.uniform_bind_xor_of_indep`: pulling a masked bit `L.get τ ^^ mask τ` out of a
     uniform finite tape as a lazy `unifBool` draw when the post-step function ignores `L`.
2. **Flat real-state step equations (`RealFlatState`, `packReal`, `closeEval_real_*`):**
   flattens the 3-slot heterogeneous subroutine state `(fHComAnd, dynFotFwd, dynFotRev)` into a
   plain record and reduces every activation of `corruptRouter C (comOTProtocol cap otCap κ C)` to
   direct pure transitions of `HComAndState` and `OTState Bool`.
3. **Ideal-world step equations and supermartingale `CloseTo` combinators:**
   * `closeEval_ideal_inl`, `closeEval_ideal_inr`: closed single-step evaluation of
     `execMachine (fComOT cap otCap).toProtocol (comOTSim cap otCap) κ C`.
   * `closeTo_of_one_le`, `closeTo_unifBool_bind`: weighted
     continuation closeness for the 1-step supermartingale in Hop 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

/-! ### Boolean-lens uniform-tape intertwining -/

/-- A single-bit coordinate `(get, set)` of a finite tape type `T`. -/
structure BoolLens (T : Type) : Type where
  /-- Read the Boolean coordinate at this lens. -/
  get : T → Bool
  /-- Overwrite the Boolean coordinate at this lens. -/
  set : T → Bool → T
  /-- Reading immediately after setting returns the written bit. -/
  get_set : ∀ τ b, get (set τ b) = b
  /-- Setting twice keeps the second bit. -/
  set_set : ∀ τ b₁ b₂, set (set τ b₁) b₂ = set τ b₂
  /-- Setting to the existing bit leaves the tape unchanged. -/
  set_get : ∀ τ, set τ (get τ) = τ

/-- Overwriting a `BoolLens` coordinate of a uniform finite tape with an independent `unifBool`
preserves the uniform distribution. -/
theorem BoolLens.uniform_bind_set {T : Type} [Fintype T] [Nonempty T] (L : BoolLens T) :
    (PMF.uniformOfFintype T).bind (fun τ => unifBool.eval.map (fun b => L.set τ b)) =
      PMF.uniformOfFintype T := by
  classical
  ext τ'
  simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, eval_unifBool_apply]
  have hflip_ne : L.set τ' (!L.get τ') ≠ τ' := fun h => by
    have hg := congrArg L.get h
    rw [L.get_set] at hg
    cases h0 : L.get τ' <;> simp [h0] at hg
  have huniq : ∀ b : Bool, (L.set τ' b = τ') ↔ b = L.get τ' := fun b =>
    ⟨fun h => by rw [← h, L.get_set], fun h => by rw [h, L.set_get]⟩
  have hself : ∀ b : Bool, (τ' = L.set τ' b) ↔ L.get τ' = b := fun b => by
    rw [eq_comm, huniq b, eq_comm]
  have hinner : ∀ τ : T,
      (∑' b : Bool, if τ' = L.set τ b then (2 : ℝ≥0∞)⁻¹ else 0) =
        if τ = τ' ∨ τ = L.set τ' (!L.get τ') then (2 : ℝ≥0∞)⁻¹ else 0 := by
    intro τ
    rw [tsum_bool]
    by_cases h1 : τ = τ'
    · subst h1
      simp only [true_or, ↓reduceIte]
      cases h0 : L.get τ <;> simp [hself false, hself true, h0]
    · by_cases h2 : τ = L.set τ' (!L.get τ')
      · subst h2
        simp only [or_true, ↓reduceIte, L.set_set]
        cases h0 : L.get τ' <;> simp [hself false, hself true, h0]
      · simp only [h1, h2, or_self, ↓reduceIte]
        have hne : ∀ b : Bool, τ' ≠ L.set τ b := fun b h => by
          have hsb := congrArg (fun x => L.set x (L.get τ)) h
          rw [L.set_set, L.set_get] at hsb
          cases hτ : L.get τ <;> cases hτ' : L.get τ'
          · rw [hτ, ← hτ', L.set_get] at hsb; exact h1 hsb.symm
          · rw [hτ] at hsb; rw [hτ'] at h2; exact h2 hsb.symm
          · rw [hτ] at hsb; rw [hτ'] at h2; exact h2 hsb.symm
          · rw [hτ, ← hτ', L.set_get] at hsb; exact h1 hsb.symm
        rw [ite_eq_right (hne false), ite_eq_right (hne true), add_zero]
  simp_rw [hinner]
  have hsum : (∑' τ : T, (Fintype.card T : ℝ≥0∞)⁻¹ *
      if τ = τ' ∨ τ = L.set τ' (!L.get τ') then (2 : ℝ≥0∞)⁻¹ else 0) =
      (Fintype.card T : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ + (Fintype.card T : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
    rw [tsum_eq_add_tsum_ite τ']
    simp only [true_or, ↓reduceIte]
    congr 1
    rw [tsum_eq_single (L.set τ' (!L.get τ'))]
    · simp [hflip_ne]
    · intro τ hne
      by_cases hτ : τ = τ' <;> simp [hτ, hne]
  rw [hsum, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-- Absorbing an eager `unifBool` draw written into coordinate `L` of a uniform finite tape. -/
theorem BoolLens.uniform_bind_eager {T α : Type} [Fintype T] [Nonempty T] (L : BoolLens T)
    (F : T → α) :
    (PMF.uniformOfFintype T).bind (fun τ => unifBool.eval.map (fun b => F (L.set τ b))) =
      (PMF.uniformOfFintype T).map F := by
  have h1 : (fun τ => unifBool.eval.map (fun b => F (L.set τ b))) =
      fun τ => (unifBool.eval.map (fun b => L.set τ b)).map F := by
    funext τ; rw [PMF.map_comp]; rfl
  rw [h1, ← PMF.map_bind, L.uniform_bind_set]

/-- Pulling a masked coordinate `L.get τ ^^ mask τ` out of a uniform finite tape as a lazy
`unifBool` draw when `mask` does not depend on coordinate `L`. -/
theorem BoolLens.uniform_bind_xor_set {T α : Type} [Fintype T] [Nonempty T] (L : BoolLens T)
    (mask : T → Bool) (hmask : ∀ τ b, mask (L.set τ b) = mask τ) (F : Bool → T → α) :
    (PMF.uniformOfFintype T).map (fun τ => F (L.get τ ^^ mask τ) τ) =
      unifBool.eval.bind fun v =>
        (PMF.uniformOfFintype T).map fun τ => F v (L.set τ (v ^^ mask τ)) := by
  conv_lhs => rw [← L.uniform_bind_set]
  rw [PMF.map_bind]
  have hstep : ∀ τ : T,
      (unifBool.eval.map (fun b => L.set τ b)).map (fun τ' => F (L.get τ' ^^ mask τ') τ') =
        unifBool.eval.bind fun v => PMF.pure (F v (L.set τ (v ^^ mask τ))) := by
    intro τ
    rw [PMF.map_comp]
    change unifBool.eval.bind (fun b => PMF.pure (F (L.get (L.set τ b) ^^ mask (L.set τ b))
      (L.set τ b))) = _
    simp_rw [L.get_set, hmask]
    rw [← eval_unifBool_bind_xor (mask τ) (fun v => PMF.pure (F v (L.set τ (v ^^ mask τ))))]
    congr 1; funext b
    have hx : ((b ^^ mask τ) ^^ mask τ) = b := by cases b <;> cases mask τ <;> rfl
    rw [hx]
  simp_rw [hstep]
  pmf_swap

/-- Pulling a masked coordinate `L.get τ ^^ mask τ` out of a uniform finite tape when the
post-step function `F v` no longer reads coordinate `L`. -/
theorem BoolLens.uniform_bind_xor_of_indep {T α : Type} [Fintype T] [Nonempty T] (L : BoolLens T)
    (mask : T → Bool) (hmask : ∀ τ b, mask (L.set τ b) = mask τ) (F : Bool → T → α)
    (hF : ∀ v τ b, F v (L.set τ b) = F v τ) :
    (PMF.uniformOfFintype T).map (fun τ => F (L.get τ ^^ mask τ) τ) =
      unifBool.eval.bind fun v => (PMF.uniformOfFintype T).map (F v) := by
  rw [L.uniform_bind_xor_set mask hmask F]
  simp_rw [hF]

/-- Pulling an unmasked coordinate `L.get τ` out of a uniform finite tape when `F v` ignores `L`. -/
theorem BoolLens.uniform_bind_of_indep {T α : Type} [Fintype T] [Nonempty T] (L : BoolLens T)
    (F : Bool → T → α) (hF : ∀ v τ b, F v (L.set τ b) = F v τ) :
    (PMF.uniformOfFintype T).map (fun τ => F (L.get τ) τ) =
      unifBool.eval.bind fun v => (PMF.uniformOfFintype T).map (F v) := by
  simpa only [Bool.xor_false] using
    L.uniform_bind_xor_of_indep (fun _ => false) (fun _ _ => rfl) F hF

/-! ### Supermartingale `CloseTo` combinators -/

/-- Any two distributions are `ε`-close whenever `1 ≤ ε`. -/
theorem closeTo_of_one_le {α : Type*} (μ ν : PMF α) {ε : ℝ≥0∞} (h : 1 ≤ ε) :
    CloseTo μ ν ε := fun event =>
  (PMF.toOuterMeasure_le_one μ event).trans (h.trans le_add_self)

/-- Closeness across a shared `unifBool` draw weighted by `2⁻¹ * ε₀ + 2⁻¹ * ε₁`. -/
theorem closeTo_unifBool_bind {α : Type} {f g : Bool → PMF α} {ε₀ ε₁ δ : ℝ≥0∞}
    (h0 : CloseTo (f false) (g false) ε₀) (h1 : CloseTo (f true) (g true) ε₁)
    (hle : (2 : ℝ≥0∞)⁻¹ * ε₀ + (2 : ℝ≥0∞)⁻¹ * ε₁ ≤ δ) :
    CloseTo (unifBool.eval.bind f) (unifBool.eval.bind g) δ := by
  have h := Probability.CloseTo.bind_right_tsum unifBool.eval (f := f) (g := g)
    (err := fun b => if b then ε₁ else ε₀) (fun b _ => by cases b <;> assumption)
  refine h.mono ?_
  rw [tsum_bool]
  simpa only [eval_unifBool_apply, Bool.false_eq_true, ↓reduceIte, add_comm] using hle

/-! ### Generic polymorphic `composeHetFamily` and `composeDyn` step lemmas -/

private theorem closeEval_het_sub_generic {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type}
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (σ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j))
    (κ : ℕ) (C : Finset (Fin n)) (j : Fin m) (sq : RoutedNetQ n (SubIn j) (NQ j))
    (sρ : (ρ κ C).State) (sσ : (hetSessionRouter C fun i => σ i κ C).State) :
    Machine.closeEval (((corruptRouter C (composeHetFamily ρ σ κ C)).handle
        (.inr (.inr (.sub j sq)))).run (sρ, sσ)) =
      (Machine.closeEval (((corruptRouter C (σ j κ C)).handle (.inr sq)).run (sσ j))).map
        fun (r, st') =>
          ((.inr (.inr ⟨j, r⟩) :
              RoutedNetR Out (NetR ⊕ (i : Fin m) × RoutedNetR (SubOut i) (NR i))),
            (sρ, Function.update sσ j st')) := by
  erw [closeEval_corruptRouter_inr_inr C _, Machine.closeEval_comp_handle]
  have hrun : (hetSessionRouter C fun i => σ i κ C).runFrom
      (((pkgMultiHybridWrap (hetReplyPkg m SubOut NR).inj (ρ κ C)).handle
        (.inr (.sub j sq))).run sρ) sσ =
      (fun y : RoutedNetR (SubOut j) (NR j) × (corruptRouter C (σ j κ C)).State =>
        ((Sum.inr (⟨j, y.1⟩ : (i : Fin m) × RoutedNetR (SubOut i) (NR i)), sρ),
          Function.update sσ j y.2)) <$>
        ((corruptRouter C (σ j κ C)).handle (.inr sq)).run (sσ j) := by
    change (hetSessionRouter C fun i => σ i κ C).runFrom
      ((fun r => (Sum.inr (⟨j, r⟩ : (i : Fin m) × RoutedNetR (SubOut i) (NR i)), sρ)) <$>
        ProbOracleComp.query
          (spec := hetSessionSpec n SubIn SubOut
            (fun i => RoutedNetQ n (SubIn i) (NQ i)) (fun i => RoutedNetR (SubOut i) (NR i)))
          ⟨j, Sum.inr sq⟩) sσ = _
    rw [Machine.runFrom_map, Machine.runFrom_query]
    change (Prod.map _ id) <$> ((fun x => (x.1, Function.update sσ j x.2)) <$>
      ((corruptRouter C (σ j κ C)).handle (.inr sq)).run (sσ j)) = _
    erw [← comp_map]
    rfl
  rw [hrun]
  erw [Machine.closeEval_map, PMF.map_comp, PMF.map_comp]
  rfl

private theorem dynPass_inl_generic {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out BackQ BackR : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (C : Finset (Fin n)) (κ : ℕ)
    (initSt : F.State)
    (stepIn : Fin n → In → F.State → Option Out × F.State)
    (hInit : F.init κ C = pure initSt)
    (hIn : ∀ i x st, (F.onInput i x).run st = pure (stepIn i x st))
    (p : Fin n) (x : SubSessionInput SID In) (tbl : SID → Option F.State) :
    Machine.closeEval (((corruptRouter C
        (composeDyn (dynPassThrough SID n In Out) F.toProtocol κ C)).handle
        (.inl (p, x))).run ((), tbl)) =
      if p ∈ C then PMF.pure (none, ((), tbl))
      else
        let res := stepIn p x.input ((tbl x.ssid).getD initSt)
        PMF.pure (res.1, ((), Function.update tbl x.ssid (some res.2))) := by
  by_cases hp : p ∈ C
  · simp only [hp, ↓reduceIte]
    erw [corruptRouter_handle_inl_of_mem C _ hp]
    exact Machine.closeEval_pure _
  · simp only [hp, ↓reduceIte]
    erw [corruptRouter_handle_inl_of_notMem C _ hp, Machine.closeEval_comp_handle]
    change (Machine.closeEval ((dynSessionRouter C (F.toProtocol κ C)).runFrom
      (liftDynParty (if p ∈ C then pure (none, ()) else
        ProbOracleComp.query ⟨x.ssid, p, x.input⟩ >>= fun out => pure (out, ()))) tbl)).map _ = _
    simp only [hp, ↓reduceIte]
    have hlift : liftDynParty (NQ := RoutedNetQ n In BackQ) (NR := RoutedNetR Out BackR)
        (ProbOracleComp.query (spec := dynPartySpec SID n In Out) ⟨x.ssid, p, x.input⟩ >>=
          fun out => pure (out, ())) =
        ProbOracleComp.query
          (spec := SSP.dynSessionSpec SID (protocolSpec n In Out (RoutedNetQ n In BackQ)
            (RoutedNetR Out BackR))) (x.ssid, Sum.inl (p, x.input)) >>=
          fun out => pure (out, ()) := by
      rw [liftDynParty]
      erw [OracleComp.interpret_bind, OracleComp.interpret_query]
      rfl
    erw [hlift, Machine.runFrom_bind, Machine.runFrom_query]
    dsimp only [dynSessionRouter, SSP.parFinLazy, StateT.run]
    cases htbl : tbl x.ssid with
    | none =>
      change (Machine.closeEval ((ProbOracleComp.sample (F.init κ C) >>= fun st =>
        ((corruptRouter C (F.toProtocol κ C)).handle (.inl (p, x.input))).run st >>=
          fun y => pure (y.1, Function.update tbl x.ssid (some y.2))) >>=
        fun y => (dynSessionRouter C (F.toProtocol κ C)).runFrom (pure (y.1, ())) y.2)).map _ = _
      rw [hInit, ProbOracleComp.sample_pure, pure_bind,
        F.corruptRouter_handle_inl_run_pure κ C hIn p x.input initSt]
      uc_norm [hp, ↓reduceIte, Option.getD_none]
    | some st =>
      change (Machine.closeEval ((pure st >>= fun st =>
        ((corruptRouter C (F.toProtocol κ C)).handle (.inl (p, x.input))).run st >>=
          fun y => pure (y.1, Function.update tbl x.ssid (some y.2))) >>=
        fun y => (dynSessionRouter C (F.toProtocol κ C)).runFrom (pure (y.1, ())) y.2)).map _ = _
      rw [pure_bind, F.corruptRouter_handle_inl_run_pure κ C hIn p x.input st]
      uc_norm [hp, ↓reduceIte, Option.getD_some]

/-- Generic pure routed network step of `composeDyn (dynPassThrough ...) F.toProtocol`. -/
private def dynPassPureNet {SID : Type} [DecidableEq SID] {n : ℕ} {In Out BackQ BackR St : Type}
    (C : Finset (Fin n)) (initSt : St)
    (stepIn : Fin n → In → St → Option Out × St)
    (stepBack : BackQ → St → BackR × St)
    (sq : RoutedNetQ n (SubSessionInput SID In) (DynNetQ SID Unit (RoutedNetQ n In BackQ)))
    (tbl : SID → Option St) :
    RoutedNetR Out (Unit ⊕ RoutedNetR Out BackR) × (SID → Option St) :=
  match sq with
  | .inl _ => (.inl none, tbl)
  | .inr (.outer ()) => (.inr (.inl ()), tbl)
  | .inr (.sub sid subq) =>
    let res := routedPure C stepIn stepBack subq ((tbl sid).getD initSt)
    (.inr (.inr res.1), Function.update tbl sid (some res.2))

private theorem dynPass_inr_generic {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out BackQ BackR : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (C : Finset (Fin n)) (κ : ℕ)
    (initSt : F.State)
    (stepIn : Fin n → In → F.State → Option Out × F.State)
    (stepBack : BackQ → F.State → BackR × F.State)
    (hInit : F.init κ C = pure initSt)
    (hIn : ∀ i x st, (F.onInput i x).run st = pure (stepIn i x st))
    (hBack : ∀ q st, (F.onBackdoor q).run st = pure (stepBack q st))
    (sq : RoutedNetQ n (SubSessionInput SID In) (DynNetQ SID Unit (RoutedNetQ n In BackQ)))
    (tbl : SID → Option F.State) :
    Machine.closeEval (((corruptRouter C
        (composeDyn (dynPassThrough SID n In Out) F.toProtocol κ C)).handle
        (.inr sq)).run ((), tbl)) =
      let res := dynPassPureNet C initSt stepIn stepBack sq tbl
      PMF.pure (res.1, ((), res.2)) := by
  rcases sq with ⟨i, x⟩ | dq
  · by_cases hi : i ∈ C
    · erw [closeEval_corruptRouter_inr_inl_mem C _ hi, Machine.closeEval_comp_handle]
      change ((Machine.closeEval ((dynSessionRouter C (F.toProtocol κ C)).runFrom
        (liftDynParty (if i ∈ C then pure (none, ()) else _)) tbl)).map _).map _ = _
      simp only [hi, ↓reduceIte, liftDynParty, dynPassPureNet]
      erw [OracleComp.interpret_pure, Machine.runFrom_pure, Machine.closeEval_pure,
        PMF.pure_map, PMF.pure_map]
      rfl
    · erw [closeEval_corruptRouter_inr_inl_notMem C _ hi]; rfl
  · rcases dq with ⟨⟩ | ⟨sid, subq⟩
    · erw [closeEval_corruptRouter_inr_inr C _, Machine.closeEval_comp_handle]
      change ((Machine.closeEval ((dynSessionRouter C (F.toProtocol κ C)).runFrom
        (pure (Sum.inl (), ())) tbl)).map _).map _ = _
      erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]
      rfl
    · erw [closeEval_corruptRouter_inr_inr C _, Machine.closeEval_comp_handle]
      change ((Machine.closeEval ((dynSessionRouter C (F.toProtocol κ C)).runFrom
        ((fun r => (Sum.inr r, ())) <$> ProbOracleComp.query (sid, Sum.inr subq)) tbl)).map
        _).map _ = _
      erw [Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map]
      dsimp only [dynSessionRouter, SSP.parFinLazy, StateT.run]
      cases htbl : tbl sid with
      | none =>
        change (((Machine.closeEval (ProbOracleComp.sample (F.init κ C) >>= fun st =>
          ((corruptRouter C (F.toProtocol κ C)).handle (.inr subq)).run st >>=
            fun y => pure (y.1, Function.update tbl sid (some y.2)))).map _).map _).map _ = _
        rw [hInit, ProbOracleComp.sample_pure, pure_bind,
          F.corruptRouter_handle_inr_run_pure κ C hIn hBack]
        uc_norm [dynPassPureNet, htbl, Option.getD_none]
      | some st =>
        change (((Machine.closeEval (pure st >>= fun st =>
          ((corruptRouter C (F.toProtocol κ C)).handle (.inr subq)).run st >>=
            fun y => pure (y.1, Function.update tbl sid (some y.2)))).map _).map _).map _ = _
        rw [pure_bind, F.corruptRouter_handle_inr_run_pure κ C hIn hBack]
        uc_norm [dynPassPureNet, htbl, Option.getD_some]

/-! ### Flat subroutine-state packing for `(fHComAnd, dynFotFwd, dynFotRev)` -/

/-- Pack `(hcom, fot)` into the state of `hetSessionRouter` for `comOTSubProtocols`. -/
private def packSub (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hcom : HComAndState) (fot : Fin 2 → ComOTSid → Option (OTState Bool)) :
    (hetSessionRouter C fun j => comOTSubProtocols cap otCap j κ C).State
  | ⟨0, _⟩ => hcom
  | ⟨1, _⟩ => ((), fot 0)
  | ⟨2, _⟩ => ((), fot 1)

private theorem packSub_update_zero (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hcom hcom' : HComAndState) (fot : Fin 2 → ComOTSid → Option (OTState Bool)) :
    Function.update (packSub cap otCap κ C hcom fot) 0 hcom' =
      packSub cap otCap κ C hcom' fot := by
  funext j; fin_cases j <;> rfl

private theorem packSub_update_one (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hcom : HComAndState) (fot : Fin 2 → ComOTSid → Option (OTState Bool))
    (t' : ComOTSid → Option (OTState Bool)) :
    Function.update (packSub cap otCap κ C hcom fot) 1 ((), t') =
      packSub cap otCap κ C hcom (Function.update fot 0 t') := by
  funext j; fin_cases j <;> rfl

private theorem packSub_update_two (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hcom : HComAndState) (fot : Fin 2 → ComOTSid → Option (OTState Bool))
    (t' : ComOTSid → Option (OTState Bool)) :
    Function.update (packSub cap otCap κ C hcom fot) 2 ((), t') =
      packSub cap otCap κ C hcom (Function.update fot 1 t') := by
  funext j; fin_cases j <;> rfl

private theorem hetSub_init_eval (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    ProbComp.eval (hetSessionRouter C fun j => comOTSubProtocols cap otCap j κ C).init =
      PMF.pure (packSub cap otCap κ C (HComAndState.init (comOTExtCap cap otCap κ))
        (fun _ _ => none)) := by
  let sub0 := packSub cap otCap κ C (HComAndState.init (comOTExtCap cap otCap κ)) (fun _ _ => none)
  have hinit : ∀ j : Fin 3,
      (corruptRouter C (comOTSubProtocols cap otCap j κ C)).init = pure (sub0 j) := by
    intro j; fin_cases j
    · rfl
    · change (pure () >>= fun a => (pure (fun _ => none) :
        ProbComp (ComOTSid → Option (OTState Bool))) >>= fun b => pure (a, b)) = pure (sub0 1)
      simp only [pure_bind]; rfl
    · change (pure () >>= fun a => (pure (fun _ => none) :
        ProbComp (ComOTSid → Option (OTState Bool))) >>= fun b => pure (a, b)) = pure (sub0 2)
      simp only [pure_bind]; rfl
  change ProbComp.eval (OracleComp.pi fun j : Fin 3 =>
    (corruptRouter C (comOTSubProtocols cap otCap j κ C)).init) = PMF.pure sub0
  simp_rw [hinit]
  exact ProbComp.eval_pi_pure sub0

/-- Pure subroutine oracle answering `ComOTPartySpec` queries directly on `(hcom, fot)`. -/
private noncomputable def realSubOracle (C : Finset (Fin 2)) (c : HetSubSessionCall 3 2 comOTSubIn)
    (st : HComAndState × (Fin 2 → ComOTSid → Option (OTState Bool))) :
    PMF (ComOTPartySpec c ×
      (HComAndState × (Fin 2 → ComOTSid → Option (OTState Bool)))) :=
  match c with
  | ⟨⟨0, _⟩, p, x⟩ =>
    if p ∈ C then PMF.pure (none, st)
    else let res := st.1.stepInput p x; PMF.pure (res.1, (res.2, st.2))
  | ⟨⟨1, _⟩, p, ⟨sid, x⟩⟩ =>
    if p ∈ C then PMF.pure (none, st)
    else
      let res := dirFotStepInput 0 p x ((st.2 0 sid).getD {})
      PMF.pure (res.1, (st.1, Function.update st.2 0 (Function.update (st.2 0) sid (some res.2))))
  | ⟨⟨2, _⟩, p, ⟨sid, x⟩⟩ =>
    if p ∈ C then PMF.pure (none, st)
    else
      let res := dirFotStepInput 1 p x ((st.2 1 sid).getD {})
      PMF.pure (res.1, (st.1, Function.update st.2 1 (Function.update (st.2 1) sid (some res.2))))

private theorem fot_onInput_eq_dir0 (i : Fin 2) (x : OTInput Bool) (st : OTState Bool) :
    ((fot Bool).onInput i x).run st = pure (dirFotStepInput 0 i x st) := by
  cases st with
  | mk sm rc del ab =>
    fin_cases i <;> cases x <;> cases sm <;> cases rc <;> rfl

private theorem fot_embedPair_onInput_eq_dir1 (i : Fin 2) (x : OTInput Bool) (st : OTState Bool) :
    (((fot Bool).embedPair 1 0 (by decide)).onInput i x).run st =
      pure (dirFotStepInput 1 i x st) := by
  cases st with
  | mk sm rc del ab =>
    fin_cases i <;> cases x <;> cases sm <;> cases rc <;> rfl

private theorem fot_onBackdoor_eq (q : OTBackdoor) (st : OTState Bool) :
    ((fot Bool).onBackdoor q).run st = pure (fotStepBackdoor q st) := by
  cases st with
  | mk sm rc del ab =>
    cases q <;> cases sm <;> cases rc <;> cases del <;> cases ab <;> rfl

/-- Running any `ComOTPartySpec` program against `hetSessionRouter` from `packSub hcom fot`
coincides with running it against the pure flat oracle `realSubOracle C`. -/
private theorem closeEval_runFrom_het_packSub {α : Type} (cap otCap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (prog : ProbOracleComp ComOTPartySpec α)
    (hcom : HComAndState) (fot : Fin 2 → ComOTSid → Option (OTState Bool)) :
    Machine.closeEval ((hetSessionRouter C fun j => comOTSubProtocols cap otCap j κ C).runFrom
        (liftHetMultiParty prog) (packSub cap otCap κ C hcom fot)) =
      (ProbOracleComp.runWith (realSubOracle C) prog (hcom, fot)).map
        fun (a, (h', f')) => (a, packSub cap otCap κ C h' f') := by
  induction prog using OracleComp.induction generalizing hcom fot with
  | pure a =>
    change Machine.closeEval (pure (a, packSub cap otCap κ C hcom fot)) = _
    rw [Machine.closeEval_pure, ProbOracleComp.runWith_pure, PMF.pure_map]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rcases q with k | c
    · rw [liftHetMultiParty_bind, liftHetMultiParty_query_inl]
      erw [Machine.runFrom_bind, Machine.runFrom_query_inl, Machine.closeEval_bind,
        Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map]
      have hcoin : ProbOracleComp.runWith (realSubOracle C)
          (OracleComp.query (spec := probOracleSpec ComOTPartySpec) (.inl k) >>= cont) (hcom, fot) =
          (ProbComp.unifFin k).eval.bind fun a =>
            ProbOracleComp.runWith (realSubOracle C) (cont a) (hcom, fot) := by
        change ProbOracleComp.runWith (realSubOracle C)
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) (hcom, fot) = _
        rw [ProbOracleComp.runWith_sample_bind]
      rw [hcoin, PMF.map_bind]
      congr 1; funext a
      exact ih a hcom fot
    · rw [liftHetMultiParty_bind, liftHetMultiParty_query_inr]
      erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
      rw [ProbOracleComp.runWith_bind]
      erw [ProbOracleComp.runWith_query]
      rw [PMF.map_bind]
      have hstep : Machine.closeEval
          (((hetSessionRouter C fun j => comOTSubProtocols cap otCap j κ C).handle
            ⟨c.session, .inl (c.party, c.input)⟩).run (packSub cap otCap κ C hcom fot)) =
          (realSubOracle C c (hcom, fot)).map
            fun (r, (h', f')) => (r, packSub cap otCap κ C h' f') := by
        rcases c with ⟨j, p, x⟩
        erw [SSP.parFinDep_handle, Machine.closeEval_map]
        fin_cases j
        · change (Machine.closeEval (((corruptRouter C
              ((fHComAnd (comOTExtCap cap otCap)).toProtocol κ C)).handle
              (.inl (p, x))).run hcom)).map
              (fun y => (y.1, Function.update (packSub cap otCap κ C hcom fot) 0 y.2)) = _
          erw [(fHComAnd (comOTExtCap cap otCap)).corruptRouter_handle_inl_run_pure κ C
            (fun _ _ _ => rfl) p x hcom, Machine.closeEval_pure, PMF.pure_map]
          by_cases hp : p ∈ C <;>
            (simp only [hp, ↓reduceIte, realSubOracle, PMF.pure_map];
              erw [packSub_update_zero]; rfl)
        · change (Machine.closeEval (((corruptRouter C (dynFotFwd κ C)).handle
              (.inl (p, x))).run ((), fot 0))).map
              (fun y => (y.1, Function.update (packSub cap otCap κ C hcom fot) 1 y.2)) = _
          erw [dynPass_inl_generic (UC.fot Bool) C κ {} (dirFotStepInput 0) rfl
            fot_onInput_eq_dir0 p x (fot 0)]
          by_cases hp : p ∈ C
          · simp only [hp, ↓reduceIte, realSubOracle]
            erw [PMF.pure_map, PMF.pure_map, packSub_update_one]
            simp only [Function.update_eq_self]; rfl
          · simp only [hp, ↓reduceIte, realSubOracle]
            erw [PMF.pure_map, PMF.pure_map, packSub_update_one]
            rfl
        · change (Machine.closeEval (((corruptRouter C (dynFotRev κ C)).handle
              (.inl (p, x))).run ((), fot 1))).map
              (fun y => (y.1, Function.update (packSub cap otCap κ C hcom fot) 2 y.2)) = _
          erw [dynPass_inl_generic ((UC.fot Bool).embedPair 1 0 (by decide)) C κ {}
            (dirFotStepInput 1) rfl fot_embedPair_onInput_eq_dir1 p x (fot 1)]
          by_cases hp : p ∈ C
          · simp only [hp, ↓reduceIte, realSubOracle]
            erw [PMF.pure_map, PMF.pure_map, packSub_update_two]
            simp only [Function.update_eq_self]; rfl
          · simp only [hp, ↓reduceIte, realSubOracle]
            erw [PMF.pure_map, PMF.pure_map, packSub_update_two]
            rfl
      erw [hstep, PMF.bind_map]
      congr 1; funext ⟨r, h', f'⟩
      exact ih r h' f'

/-! ### Polymorphic 3-slot `composeHetFamily` step lemmas -/

private theorem closeEval_het_inl {In Out NetQ NetR : Type}
    (ρ : HetMultiHybridProtocol 3 2 In Out NetQ NetR comOTSubIn comOTSubOut)
    (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : In)
    (sρ : (ρ κ C).State) (hcom : HComAndState) (fot : Fin 2 → ComOTSid → Option (OTState Bool)) :
    Machine.closeEval
        (((corruptRouter C (composeHetFamily ρ (comOTSubProtocols cap otCap) κ C)).handle
          (.inl (i, x))).run (sρ, packSub cap otCap κ C hcom fot)) =
      if i ∈ C then PMF.pure (none, (sρ, packSub cap otCap κ C hcom fot))
      else (ProbOracleComp.runWith (realSubOracle C) (((ρ κ C).handle (.inl (i, x))).run sρ)
          (hcom, fot)).map fun ((r, sρ'), (hcom', fot')) =>
            (r, (sρ', packSub cap otCap κ C hcom' fot')) := by
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]
    erw [corruptRouter_handle_inl_of_mem C _ hi]
    exact Machine.closeEval_pure _
  · simp only [hi, ↓reduceIte]
    erw [corruptRouter_handle_inl_of_notMem C _ hi, Machine.closeEval_comp_handle]
    change (Machine.closeEval ((hetSessionRouter C fun j =>
      comOTSubProtocols cap otCap j κ C).runFrom
      (liftHetMultiParty (((ρ κ C).handle (.inl (i, x))).run sρ))
      (packSub cap otCap κ C hcom fot))).map _ = _
    rw [closeEval_runFrom_het_packSub]
    erw [PMF.map_comp]
    rfl

private theorem closeEval_het_inr_inl {In Out NetQ NetR : Type}
    (ρ : HetMultiHybridProtocol 3 2 In Out NetQ NetR comOTSubIn comOTSubOut)
    (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : In)
    (sρ : (ρ κ C).State) (hcom : HComAndState) (fot : Fin 2 → ComOTSid → Option (OTState Bool))
    (hcor : i ∈ C → ((ρ κ C).handle (.inl (i, x))).run sρ = pure (none, sρ)) :
    Machine.closeEval
        (((corruptRouter C (composeHetFamily ρ (comOTSubProtocols cap otCap) κ C)).handle
          (.inr (.inl (i, x)))).run (sρ, packSub cap otCap κ C hcom fot)) =
      PMF.pure (.inl none, (sρ, packSub cap otCap κ C hcom fot)) := by
  by_cases hi : i ∈ C
  · erw [closeEval_corruptRouter_inr_inl_mem C _ hi, Machine.closeEval_comp_handle]
    change ((Machine.closeEval ((hetSessionRouter C fun j =>
      comOTSubProtocols cap otCap j κ C).runFrom
      (liftHetMultiParty (((ρ κ C).handle (.inl (i, x))).run sρ))
      (packSub cap otCap κ C hcom fot))).map _).map _ = _
    rw [hcor hi, closeEval_runFrom_het_packSub, ProbOracleComp.runWith_pure]
    erw [PMF.pure_map, PMF.pure_map, PMF.pure_map]
    rfl
  · exact closeEval_corruptRouter_inr_inl_notMem C _ hi _ _

private theorem closeEval_het_outer {In Out NetQ NetR : Type}
    (ρ : HetMultiHybridProtocol 3 2 In Out NetQ NetR comOTSubIn comOTSubOut)
    (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (nq : NetQ)
    (sρ : (ρ κ C).State) (hcom : HComAndState) (fot : Fin 2 → ComOTSid → Option (OTState Bool)) :
    Machine.closeEval
        (((corruptRouter C (composeHetFamily ρ (comOTSubProtocols cap otCap) κ C)).handle
          (.inr (.inr (.outer nq)))).run (sρ, packSub cap otCap κ C hcom fot)) =
      (ProbOracleComp.runWith (realSubOracle C) (((ρ κ C).handle (.inr nq)).run sρ)
        (hcom, fot)).map fun ((r, sρ'), (hcom', fot')) =>
          (.inr (.inl r), (sρ', packSub cap otCap κ C hcom' fot')) := by
  erw [closeEval_corruptRouter_inr_inr C _, Machine.closeEval_comp_handle]
  change ((Machine.closeEval ((hetSessionRouter C fun j =>
    comOTSubProtocols cap otCap j κ C).runFrom
    (liftHetMultiParty ((Sum.inl <$> (ρ κ C).handle (.inr nq)).run sρ))
    (packSub cap otCap κ C hcom fot))).map _).map _ = _
  erw [closeEval_runFrom_het_packSub, StateT.run_map, ProbOracleComp.runWith_map,
    PMF.map_comp, PMF.map_comp, PMF.map_comp]
  rfl

/-! ### Flat real-state view of `comOTProtocol` -/

/-- Flattened state of `corruptRouter C (comOTProtocol cap otCap κ C)`. -/
private structure RealFlatState : Type where
  hyb : ComOTHybridState
  hcom : HComAndState
  fot : Fin 2 → ComOTSid → Option (OTState Bool)

/-- Initial flattened real state at extended capacity `extC = comOTExtCap cap otCap κ`. -/
private def RealFlatState.init (extC : ℕ) : RealFlatState where
  hyb := {}
  hcom := HComAndState.init extC
  fot := fun _ _ => none

/-- Pack a `RealFlatState` into `(corruptRouter C (comOTProtocol cap otCap κ C)).State`. -/
private noncomputable def packReal (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s : RealFlatState) : (corruptRouter C (comOTProtocol cap otCap κ C)).State :=
  (s.hyb, packSub cap otCap κ C s.hcom s.fot)

/-- Pure routed network step of `dynFotFwd` (`dir = 0`) or `dynFotRev` (`dir = 1`). -/
private def dynFotPureNet (C : Finset (Fin 2)) (dir : Fin 2)
    (sq : RoutedNetQ 2 (SubSessionInput ComOTSid (OTInput Bool))
      (DynNetQ ComOTSid Unit (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))
    (tbl : ComOTSid → Option (OTState Bool)) :
    RoutedNetR (OTOutput Bool) (Unit ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply) ×
      (ComOTSid → Option (OTState Bool)) :=
  dynPassPureNet C {} (dirFotStepInput dir) fotStepBackdoor sq tbl

private theorem real_init_eval (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C (comOTProtocol cap otCap κ C)).init.eval =
      PMF.pure (packReal cap otCap κ C (RealFlatState.init (comOTExtCap cap otCap κ))) := by
  change ProbComp.eval ((pure {} : ProbComp ComOTHybridState) >>= fun a =>
    (hetSessionRouter C fun j => comOTSubProtocols cap otCap j κ C).init >>=
      fun b => pure (a, b)) = _
  rw [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_bind, hetSub_init_eval,
    PMF.pure_bind]
  rfl

private theorem closeEval_real_inl (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : ComOTInput) (s : RealFlatState) :
    Machine.closeEval (((corruptRouter C (comOTProtocol cap otCap κ C)).handle
        (.inl (i, x))).run (packReal cap otCap κ C s)) =
      if i ∈ C then PMF.pure (none, packReal cap otCap κ C s)
      else (ProbOracleComp.runWith (realSubOracle C)
          (handlePartyInput (cap κ) (otCap κ) (comOTExtCap cap otCap κ) i x s.hyb)
          (s.hcom, s.fot)).map fun ((r, hyb'), (hcom', fot')) =>
            (r, packReal cap otCap κ C ⟨hyb', hcom', fot'⟩) := by
  refine (closeEval_het_inl (comOTHybrid cap otCap) cap otCap κ C i x s.hyb s.hcom s.fot).trans ?_
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]; rfl
  · simp only [hi, ↓reduceIte]
    have hh : ((comOTHybrid cap otCap κ C).handle (.inl (i, x))).run s.hyb =
        handlePartyInput (cap κ) (otCap κ) (comOTExtCap cap otCap κ) i x s.hyb := by
      simp [comOTHybrid, hi, StateT.run]
    rw [hh]; rfl

private theorem closeEval_real_inr_inl (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : ComOTInput) (s : RealFlatState) :
    Machine.closeEval (((corruptRouter C (comOTProtocol cap otCap κ C)).handle
        (.inr (.inl (i, x)))).run (packReal cap otCap κ C s)) =
      PMF.pure (.inl none, packReal cap otCap κ C s) :=
  closeEval_het_inr_inl (comOTHybrid cap otCap) cap otCap κ C i x s.hyb s.hcom s.fot fun hi => by
    simp [comOTHybrid, hi, StateT.run]

private theorem closeEval_real_outer (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (nq : ComOTNetQ) (s : RealFlatState) :
    Machine.closeEval (((corruptRouter C (comOTProtocol cap otCap κ C)).handle
        (.inr (.inr (.outer nq)))).run (packReal cap otCap κ C s)) =
      (ProbOracleComp.runWith (realSubOracle C)
        (((comOTHybrid cap otCap κ C).handle (.inr nq)).run s.hyb) (s.hcom, s.fot)).map
        fun ((r, hyb'), (hcom', fot')) =>
          (.inr (.inl r), packReal cap otCap κ C ⟨hyb', hcom', fot'⟩) :=
  closeEval_het_outer (comOTHybrid cap otCap) cap otCap κ C nq s.hyb s.hcom s.fot

private theorem closeEval_real_sub_hcom (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sq : RoutedNetQ 2 HComAndInput HComAndBackdoor) (s : RealFlatState) :
    Machine.closeEval (((corruptRouter C (comOTProtocol cap otCap κ C)).handle
        (.inr (.inr (.sub 0 sq)))).run (packReal cap otCap κ C s)) =
      let res := routedPure C HComAndState.stepInput HComAndState.stepBackdoor sq s.hcom
      PMF.pure (.inr (.inr ⟨0, res.1⟩), packReal cap otCap κ C { s with hcom := res.2 }) := by
  refine (closeEval_het_sub_generic (comOTHybrid cap otCap) (comOTSubProtocols cap otCap) κ C 0 sq
    s.hyb (packSub cap otCap κ C s.hcom s.fot)).trans ?_
  change (Machine.closeEval (((corruptRouter C ((fHComAnd (comOTExtCap cap otCap)).toProtocol
      κ C)).handle (.inr sq)).run s.hcom)).map _ = _
  erw [(fHComAnd (comOTExtCap cap otCap)).corruptRouter_handle_inr_run_pure κ C
    (fun _ _ _ => rfl) (fun _ _ => rfl) sq s.hcom, Machine.closeEval_pure, PMF.pure_map]
  dsimp only
  erw [packSub_update_zero]
  rfl

private theorem closeEval_real_sub_fotFwd (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sq : RoutedNetQ 2 (SubSessionInput ComOTSid (OTInput Bool))
      (DynNetQ ComOTSid Unit (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))
    (s : RealFlatState) :
    Machine.closeEval (((corruptRouter C (comOTProtocol cap otCap κ C)).handle
        (.inr (.inr (.sub 1 sq)))).run (packReal cap otCap κ C s)) =
      let res := dynFotPureNet C 0 sq (s.fot 0)
      PMF.pure (.inr (.inr ⟨1, res.1⟩),
        packReal cap otCap κ C { s with fot := Function.update s.fot 0 res.2 }) := by
  refine (closeEval_het_sub_generic (comOTHybrid cap otCap) (comOTSubProtocols cap otCap) κ C 1 sq
    s.hyb (packSub cap otCap κ C s.hcom s.fot)).trans ?_
  change (Machine.closeEval (((corruptRouter C (dynFotFwd κ C)).handle (.inr sq)).run
      ((), s.fot 0))).map _ = _
  erw [dynPass_inr_generic (fot Bool) C κ {} (dirFotStepInput 0) fotStepBackdoor rfl
    fot_onInput_eq_dir0 fot_onBackdoor_eq sq (s.fot 0), PMF.pure_map]
  dsimp only
  erw [packSub_update_one]
  rfl

private theorem closeEval_real_sub_fotRev (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sq : RoutedNetQ 2 (SubSessionInput ComOTSid (OTInput Bool))
      (DynNetQ ComOTSid Unit (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))
    (s : RealFlatState) :
    Machine.closeEval (((corruptRouter C (comOTProtocol cap otCap κ C)).handle
        (.inr (.inr (.sub 2 sq)))).run (packReal cap otCap κ C s)) =
      let res := dynFotPureNet C 1 sq (s.fot 1)
      PMF.pure (.inr (.inr ⟨2, res.1⟩),
        packReal cap otCap κ C { s with fot := Function.update s.fot 1 res.2 }) := by
  refine (closeEval_het_sub_generic (comOTHybrid cap otCap) (comOTSubProtocols cap otCap) κ C 2 sq
    s.hyb (packSub cap otCap κ C s.hcom s.fot)).trans ?_
  change (Machine.closeEval (((corruptRouter C (dynFotRev κ C)).handle (.inr sq)).run
      ((), s.fot 1))).map _ = _
  erw [dynPass_inr_generic ((fot Bool).embedPair 1 0 (by decide)) C κ {} (dirFotStepInput 1)
    fotStepBackdoor rfl fot_embedPair_onInput_eq_dir1 fot_onBackdoor_eq sq (s.fot 1), PMF.pure_map]
  dsimp only
  erw [packSub_update_two]
  rfl

/-! ### Ideal-world closed single-step equations -/

/-- Pure oracle answering `fComOT` routed network queries for `comOTSim`. -/
private noncomputable def idealPureOracle (C : Finset (Fin 2))
    (q : RoutedNetQ 2 ComOTInput ComOTBackdoor) (sF : ComOTState) :
    PMF (RoutedNetR ComOTOutput ComOTBackdoorReply × ComOTState) :=
  PMF.pure (routedPure C ComOTState.stepInput ComOTState.stepBackdoor q sF)

private theorem idealNetOracle_fComOT (cap otCap : ℕ → ℕ) (C : Finset (Fin 2)) :
    idealNetOracle (fComOT cap otCap) C = idealPureOracle C := by
  funext q sF
  rcases q with ⟨i, x⟩ | bq
  · rw [idealNetOracle_inl]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, idealPureOracle, routedPure, routeNet, StateT.run, Id.run]
      change PMF.map (fun p : Option ComOTOutput × ComOTState => (Sum.inl p.1, p.2))
        (ProbComp.eval (pure (ComOTState.stepInput i x sF))) = _
      rw [ProbComp.eval_pure, PMF.pure_map]
      rfl
    · simp only [hi, ↓reduceIte, idealPureOracle, routedPure, routeNet, StateT.run, Id.run]
      rfl
  · rw [idealNetOracle_inr]
    change PMF.map (fun p : ComOTBackdoorReply × ComOTState => (Sum.inr p.1, p.2))
      (ProbComp.eval (pure (ComOTState.stepBackdoor bq sF))) = _
    rw [ProbComp.eval_pure, PMF.pure_map]
    rfl

/-- Closed evaluation of `execMachine (fComOT cap otCap).toProtocol (comOTSim cap otCap) κ C`
on a party input `.inl (i, x)`. -/
private theorem closeEval_ideal_inl (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : ComOTInput) (sS : ComOTSimState) (sF : ComOTState) :
    Machine.closeEval (((execMachine (fComOT cap otCap).toProtocol (comOTSim cap otCap) κ C).handle
        (.inl (i, x))).run (sS, sF)) =
      if i ∈ C then PMF.pure (none, (sS, sF))
      else
        let res := sF.stepInput i x
        PMF.pure (res.1, (sS, res.2)) := by
  have h := closeEval_execMachine_ideal_inl (fComOT cap otCap) (comOTSim cap otCap) κ C i x (sS, sF)
  refine h.trans ?_
  split_ifs
  · rfl
  · change PMF.map (fun p : Option ComOTOutput × ComOTState => (p.1, (sS, p.2)))
      (ProbComp.eval (pure (sF.stepInput i x))) = _
    erw [ProbComp.eval_pure, PMF.pure_map]

/-- Closed evaluation of `execMachine (fComOT cap otCap).toProtocol (comOTSim cap otCap) κ C`
on an adversary query `.inr q`. -/
private theorem closeEval_ideal_inr (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 ComOTInput ComOTFullNetQ) (sS : ComOTSimState) (sF : ComOTState) :
    Machine.closeEval (((execMachine (fComOT cap otCap).toProtocol (comOTSim cap otCap) κ C).handle
        (.inr q)).run (sS, sF)) =
      (ProbOracleComp.runWith (idealPureOracle C)
        (((comOTSim cap otCap κ C).handle q).run sS) sF).map
        fun ((r, sS'), sF') => (r, (sS', sF')) := by
  have h := closeEval_execMachine_ideal_inr (fComOT cap otCap) (comOTSim cap otCap) κ C q sS sF
  exact h.trans (by rw [idealNetOracle_fComOT]; rfl)

end Cslib.Crypto.Protocols.UC
