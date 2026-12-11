/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.DistributedConcrete

set_option linter.privateModule false

/-!
# Concrete tests for `UC.DistributedConcrete`

Private checks exercising `CslibFrontier.Crypto.Protocols.UC.DistributedConcrete`,
`CslibFrontier.Crypto.Protocols.UC.adaptiveRouter_isBounded`, and
`CslibFrontier.Languages.Probabilistic.Oracle.isCostBounded_pi_sum` on `3`-party protocols:
tight heterogeneous per-party budgets, static closeness (both `< 1` initialization-only and
non-zero `(εP, εN, ε)` multi-term bounds), snapshot-adaptive closeness across distinct state types,
and exact sharpness/corruption-boundary separations via `Game.IndistinguishableWithin.not_of_lt`.
-/

namespace CslibFrontierTests.Crypto.ConcreteUcDistributedProtocol

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

/-! ### Shared Bernoulli, query-bound, and protocol fixtures -/

private theorem card_filter_val_lt (w D : ℕ) (hD : 0 < D) (hw : w ≤ D) :
    (Finset.univ.filter fun r : Fin (D - 1 + 1) => r.val < w).card = w := by
  have heq : (Finset.univ.filter fun r : Fin (D - 1 + 1) => r.val < w).image Fin.val =
      Finset.range w := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨r, hr, hrv⟩ => hrv ▸ hr, fun hk => ⟨⟨k, by omega⟩, hk, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]

private theorem eval_biasCoin_true (w D : ℕ) (hD : 0 < D) (hw : w ≤ D) :
    (ProbComp.unifFin (D - 1) >>= fun r => pure (decide (r.val < w))).eval true =
      (w : ℝ≥0∞) / D := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_unifFin, PMF.bind_apply,
    tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.sub_add_cancel hD,
    PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, mul_ite, mul_one, mul_zero,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]
  rw [card_filter_val_lt w D hD hw]

private theorem advantage_pmf_eq_of_true_pure_false (p : PMF Bool) (w D : ℕ)
    (htrue : p true = (w : ℝ≥0∞) / D) :
    Game.advantage p (PMF.pure false) = (w : ℝ≥0) / D := by
  rw [Game.advantage, Game.succProbability, Game.succProbability, htrue]
  have htnn0 : (0 : ℝ≥0∞).toNNReal = 0 := rfl
  simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, htnn0,
    ENNReal.toNNReal_div, ENNReal.toNNReal_natCast, nnDist]
  ext
  change dist ((w : ℝ≥0) / D) 0 = _
  rw [NNReal.dist_eq]
  simp only [NNReal.coe_zero, sub_zero, abs_eq_self]
  positivity

private theorem closeTo_biasCoin_false (w D : ℕ) (hD : 0 < D) (hw : w ≤ D) :
    CloseTo
      ((ProbComp.unifFin (D - 1) >>= fun r => pure (decide (r.val < w))).eval)
      (pure false : ProbComp Bool).eval ((w : ℝ≥0∞) / D) := by
  have hadv := le_of_eq (advantage_pmf_eq_of_true_pure_false _ w D
    (eval_biasCoin_true w D hD hw))
  exact by
    simpa [ENNReal.coe_div (by positivity : (D : ℝ≥0) ≠ 0)] using
      Game.closeTo_iff_advantage_le.mpr hadv

private theorem isQueryBounded_ite_unifFin {n : ℕ} {α : Type} (i i₀ : Fin n) (k : ℕ)
    (f : Fin (k + 1) → α) (base : α) :
    OracleComp.IsQueryBounded
      (if i = i₀ then ProbComp.unifFin k >>= fun r => pure (f r) else pure base)
      (if i = i₀ then 1 else 0) := by
  by_cases hi : i = i₀
  · simp only [hi, ↓reduceIte]
    exact ((OracleComp.IsCostBounded.query k).bind fun _ => .pure _ 0).mono (by simp)
  · simp only [hi, ↓reduceIte]
    exact .pure _ 0

private theorem map_query_isQueryBounded {Query : Type} {spec : Query → Type} {β : Type}
    (q : Query) (f : spec q → β) :
    ProbOracleComp.IsQueryBounded (f <$> ProbOracleComp.query (spec := spec) q) 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)

private theorem map_query_isTotalCallBounded {Query : Type} {spec : Query → Type} {β : Type}
    (q : Query) (f : spec q → β) :
    OracleComp.IsQueryBounded (f <$> ProbOracleComp.query (spec := spec) q) 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)

/-- `n`-party distributed protocol initializing party `i₀` to bit `b` and others to `false`. -/
private def distBitProto (n : ℕ) (i₀ : Fin n) (b : Bool) :
    DistributedProtocol n Unit Bool Unit Unit where
  PartyState := Bool
  NetState := Unit
  initParty _ i := pure (if i = i₀ then b else false)
  initNet _ := pure ()
  onInput _ _ _ := fun (ps, ns) => pure (some ps, (ps, ns))
  onNet _ _ := fun ns => pure ((), ns)

/-- `n`-party distributed protocol where party `i₀` initializes from a `w / D` Bernoulli coin. -/
private def distBiasInitProto (n : ℕ) (i₀ : Fin n) (w D : ℕ) :
    DistributedProtocol n Unit Bool Unit Unit where
  PartyState := Bool
  NetState := Unit
  initParty _ i :=
    if i = i₀ then ProbComp.unifFin (D - 1) >>= fun r => pure (decide (r.val < w))
    else pure false
  initNet _ := pure ()
  onInput _ _ _ := fun (ps, ns) => pure (some ps, (ps, ns))
  onNet _ _ := fun ns => pure ((), ns)

/-- `n`-party distributed protocol with `1 / 8` party-`0` init, `1 / 16` net init, and `1 / 32`
activation flip relative to `distBitProto n 0 false`. -/
private def noisyStepProto (n : ℕ) (i₀ : Fin n) : DistributedProtocol n Unit Bool Unit Unit where
  PartyState := Bool
  NetState := Bool
  initParty _ i :=
    if i = i₀ then ProbComp.unifFin 7 >>= fun r => pure (decide (r.val < 1))
    else pure false
  initNet _ := ProbComp.unifFin 15 >>= fun r => pure (decide (r.val < 1))
  onInput _ _ _ := fun (ps, ns) =>
    ProbComp.unifFin 31 >>= fun r => pure (some (ps || decide (r.val < 1)), (ps, ns))
  onNet _ _ := fun ns =>
    ProbComp.unifFin 31 >>= fun _ => pure ((), ns)

/-- `n`-party distributed protocol whose `onCorrupt` flips the corrupted party's local bit. -/
private def distCorruptFlipProto (n : ℕ) :
    DistributedProtocol n Unit Bool Unit Unit where
  PartyState := Bool
  NetState := Unit
  initParty _ _ := pure false
  initNet _ := pure ()
  onInput _ _ _ := fun (ps, ns) => pure (some ps, (ps, ns))
  onNet _ _ := fun ns => pure ((), ns)
  onCorrupt _ _ ps := !ps

/-- `3`-party protocol with richer state types (`Bool × Unit`, `Unit × Bool`), `1/8`-biased
initialization at party `0`, and bit-flipping `onCorrupt`. -/
private def paddedBiasProto : DistributedProtocol 3 Unit Bool Unit Unit where
  PartyState := Bool × Unit
  NetState := Unit × Bool
  initParty _ i :=
    if i = (0 : Fin 3) then ProbComp.unifFin 7 >>= fun r => pure (decide (r.val < 1), ())
    else pure (false, ())
  initNet _ := pure ((), true)
  onInput _ _ _ := fun (ps, ns) => pure (some ps.1, (ps, ns))
  onNet _ _ := fun ns => pure ((), ns)
  onCorrupt _ _ ps := (!ps.1, ())

private def distHonestProbeEnv {n : ℕ} {AdvQ AdvR : Type} (i₀ : Fin n) :
    Environment n Unit Bool AdvQ AdvR :=
  fun _ _ => (fun r => r.getD false) <$>
    ProbOracleComp.query (spec := execSpec n Unit Bool AdvQ AdvR) (.inl (i₀, ()))

private def distCorruptProbeEnv {n : ℕ} (i₀ : Fin n) :
    Environment n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit) :=
  fun _ _ => (fun r => match r with | .inl (some b) => b | _ => false) <$>
    ProbOracleComp.query
      (spec := execSpec n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit))
      (.inr (.inl (i₀, ())))

private def distCorruptQueryEnv {n : ℕ} (i₀ : Fin n) :
    AdaptiveEnvironment n Unit Bool (AdaptiveNetQ n Unit Unit) (AdaptiveNetR Bool Unit Bool) :=
  fun _ _ => (fun r => match r with | .corrupt (some rep) => rep.current | _ => false) <$>
    ProbOracleComp.query
      (spec := adaptiveExecSpec n Unit Bool (AdaptiveNetQ n Unit Unit)
        (AdaptiveNetR Bool Unit Bool))
      (.inr (.corrupt i₀))

private def relayNetAdv : ExecAdversary 3 Unit Bool Unit Unit Unit Unit :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun q =>
        StateT.lift ((fun r => match r with | .inr v => v | .inl _ => ()) <$>
          ProbOracleComp.query
            (spec := netSpec (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit)) (.inr q)) }

private theorem relayNetAdv_isBounded (κ : ℕ) (C : Finset (Fin 3)) :
    (relayNetAdv κ C).IsBounded 1 := by
  refine ⟨.pure _ 1, fun q _ => ?_⟩
  dsimp only [relayNetAdv, StateT.lift, StateT.run]
  rw [bind_pure_comp, Functor.map_map]
  exact map_query_isTotalCallBounded _ _

/-! ### 1. Tight per-party call budgets (`isCostBounded_pi_sum`, `toMachine_isBounded_tight`,
`adaptiveRouter_isBounded`) -/

example (κ : ℕ) :
    DistributedProtocol.distMachineBound (fun i : Fin 3 => if i = 0 then 1 else 0) 0 0 0 = 1 ∧
      DistributedProtocol.distMachineBound (fun i : Fin 3 => if i = 0 then 1 else 0) 0 0 0 < 3 ∧
      OracleComp.IsCostBounded (spec := fun _ : Unit => Unit) (fun _ : Unit => (1 : ℕ))
        (OracleComp.pi fun i : Fin 3 =>
          if i = 0 then OracleComp.query () else pure ()) 1 ∧
      ((distBiasInitProto 3 0 1 8).toMachine κ).IsBounded 1 ∧
      (adaptiveRouter .adaptive (paddedBiasProto.toAdaptive .nonErasing) κ {1}).IsBounded 1 ∧
      ((mapViewSim (n := 3) (In := Unit) (Out := Bool) (NetQ := Unit) (NetR := Unit)
        (Prod.fst : Bool × Unit → Bool) (fun _ => {1})).machine κ).IsBounded 1 := by
  have hpi : OracleComp.IsCostBounded (spec := fun _ : Unit => Unit) (fun _ : Unit => (1 : ℕ))
      (OracleComp.pi fun i : Fin 3 =>
        if i = 0 then OracleComp.query () else pure ()) 1 := by
    have h := OracleComp.isCostBounded_pi_sum
      (spec := fun _ : Unit => Unit) (cost := fun _ : Unit => (1 : ℕ))
      (programs := fun i : Fin 3 => if i = 0 then OracleComp.query () else pure ())
      (c := fun i : Fin 3 => if i = 0 then 1 else 0)
      (fun i => by
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte]
          exact OracleComp.IsCostBounded.query ()
        · simp only [hi, ↓reduceIte]
          exact OracleComp.IsCostBounded.pure _ 0)
    have hsum : (∑ i : Fin 3, if i = (0 : Fin 3) then 1 else 0) = 1 := by decide
    rw [hsum] at h
    exact h
  have hB : DistributedProtocol.distMachineBound
      (fun i : Fin 3 => if i = 0 then 1 else 0) 0 0 0 = 1 := rfl
  have hM1 := (distBiasInitProto 3 0 1 8).toMachine_isBounded_tight (κ := κ)
    (fun i => isQueryBounded_ite_unifFin i 0 7 (fun r => decide (r.val < 1)) false)
    (.pure _ 0) (fun _ _ _ _ => .pure _ 0) (fun _ _ => .pure _ 0)
  have hM2 := paddedBiasProto.toMachine_isBounded_tight (κ := κ)
    (fun i => isQueryBounded_ite_unifFin i 0 7 (fun r => (decide (r.val < 1), ())) (false, ()))
    (.pure _ 0) (fun _ _ _ _ => .pure _ 0) (fun _ _ => .pure _ 0)
  have hR := adaptiveRouter_isBounded .adaptive (paddedBiasProto.toAdaptive .nonErasing) κ {1} hM2
  rw [hB] at hM1 hR
  exact ⟨rfl, by decide, hpi, hM1, hR, mapViewSim_isBounded _ _ κ⟩

/-! ### 2. Heterogeneous static `< 1` closeness (both init-only and positive `(εP, εN, ε)`) -/

private theorem biasInit_party_close (κ : ℕ) (i : Fin 3) :
    CloseTo (((distBiasInitProto 3 0 1 8).initParty κ i).eval.map id)
      ((distBitProto 3 0 false).initParty κ i).eval
      (((if i = 0 then (1 : ℝ≥0) / 8 else 0) : ℝ≥0) : ℝ≥0∞) := by
  rw [PMF.map_id]
  dsimp only [distBiasInitProto, distBitProto]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    simpa using closeTo_biasCoin_false 1 8 (by decide) (by decide)
  · simp only [hi, ↓reduceIte, ENNReal.coe_zero]
    exact CloseTo.refl _

private theorem static_init_and_query_checks (κ : ℕ) :
    CloseTo
        (((distBiasInitProto 3 0 1 8).toMachine κ).init.eval.map (DistributedState.map id id))
        ((distBitProto 3 0 false).toMachine κ).init.eval ((1 : ℝ≥0∞) / 8) ∧
      CloseTo
        (((distBiasInitProto 3 0 1 8).toMachine κ).init.eval.map (DistributedState.map id id))
        ((distBitProto 3 0 false).toMachine κ).init.eval (3 * ((1 : ℝ≥0∞) / 8) + 0) ∧
      CloseTo
        ((corruptRouter {1} ((distBiasInitProto 3 0 1 8).toMachine κ)).run
          (ProbOracleComp.sample (ProbComp.unifFin 3) >>= fun _ =>
            (fun r => r.getD false) <$> ProbOracleComp.query
              (spec := protocolSpec 3 Unit Bool (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit))
              (.inl (0, ())))).eval
        ((corruptRouter {1} ((distBitProto 3 0 false).toMachine κ)).run
          (ProbOracleComp.sample (ProbComp.unifFin 3) >>= fun _ =>
            (fun r => r.getD false) <$> ProbOracleComp.query
              (spec := protocolSpec 3 Unit Bool (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit))
              (.inl (0, ())))).eval
        ((1 : ℝ≥0∞) / 8) ∧
      CloseTo
        ((Machine.closeEval ((((distBiasInitProto 3 0 1 8).toMachine κ).handle (.inl (0, ()))).run
            { parties := fun _ => false, net := () })).map
          (Prod.map id (DistributedState.map (id : Bool → Bool) (id : Unit → Unit))))
        (Machine.closeEval ((((distBitProto 3 0 false).toMachine κ).handle (.inl (0, ()))).run
          (DistributedState.map (id : Bool → Bool) (id : Unit → Unit)
            { parties := fun _ => false, net := () })))
        0 := by
  have hinit := DistributedProtocol.closeTo_toMachine_init_sum
    (distBiasInitProto 3 0 1 8) (distBitProto 3 0 false) (id : Bool → Bool) (id : Unit → Unit) κ
    (εN := 0) (biasInit_party_close κ) (by simp [distBiasInitProto, distBitProto])
  have hinitU := DistributedProtocol.closeTo_toMachine_init
    (distBiasInitProto 3 0 1 8) (distBitProto 3 0 false) (id : Bool → Bool) (id : Unit → Unit) κ
    (εP := (1 : ℝ≥0∞) / 8) (εN := 0)
    (fun i => (biasInit_party_close κ i).mono (by by_cases hi : i = 0 <;> simp [hi]))
    (by simp [distBiasInitProto, distBitProto])
  have hq : (ProbOracleComp.sample (ProbComp.unifFin 3) >>= fun _ =>
      (fun r => r.getD false) <$> ProbOracleComp.query
        (spec := protocolSpec 3 Unit Bool (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit))
        (.inl (0, ()))).IsQueryBounded 1 := by
    have h1 : (ProbOracleComp.sample
        (spec := protocolSpec 3 Unit Bool (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit))
        (ProbComp.unifFin 3)).IsQueryBounded 0 :=
      ProbOracleComp.IsQueryBounded.sample _
    exact (h1.bind fun _ => map_query_isQueryBounded _ _).mono (by simp)
  have hIn : ∀ (i : Fin 3) (x : Unit) (ps : Bool) (ns : Unit), CloseTo
      ((((distBiasInitProto 3 0 1 8).onInput κ i x).run (ps, ns)).eval.map
        (Prod.map id (Prod.map (id : Bool → Bool) (id : Unit → Unit))))
      (((distBitProto 3 0 false).onInput κ i x).run (id ps, id ns)).eval 0 := by
    intro _ _ ps ns
    simp only [distBiasInitProto, distBitProto, StateT.run, ProbComp.eval_pure, PMF.pure_map,
      Prod.map_apply, id_eq]
    exact CloseTo.refl _
  have hNet : ∀ (q : Unit) (ns : Unit), CloseTo
      ((((distBiasInitProto 3 0 1 8).onNet κ q).run ns).eval.map
        (Prod.map id (id : Unit → Unit)))
      (((distBitProto 3 0 false).onNet κ q).run (id ns)).eval 0 := by
    intro _ ns
    simp only [distBiasInitProto, distBitProto, StateT.run, ProbComp.eval_pure, PMF.pure_map,
      Prod.map_apply, id_eq]
    exact CloseTo.refl _
  have hhandle := DistributedProtocol.closeTo_closeEval_toMachine_handle
    (distBiasInitProto 3 0 1 8) (distBitProto 3 0 false) (id : Bool → Bool) (id : Unit → Unit) κ
    (ε := 0) hIn hNet (.inl (0, ())) { parties := fun _ => false, net := () }
  have hrun := DistributedProtocol.closeTo_eval_corruptRouter_run_of_isQueryBounded
    (distBiasInitProto 3 0 1 8) (distBitProto 3 0 false) (id : Bool → Bool) (id : Unit → Unit)
    {1} κ (εN := 0) (ε := 0) (biasInit_party_close κ)
    (by simp [distBiasInitProto, distBitProto]) hIn hNet hq
  have hsum : (∑ i : Fin 3, (((if i = 0 then (1 : ℝ≥0) / 8 else 0) : ℝ≥0) : ℝ≥0∞)) =
      (1 : ℝ≥0∞) / 8 := by
    simp [Fin.sum_univ_three]
  have hU : ((3 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 8) + 0 = 3 * ((1 : ℝ≥0∞) / 8) + 0 := by norm_num
  simp only [hsum, add_zero, mul_zero] at hinit hrun
  exact ⟨hinit, hU ▸ hinitU, hrun, hhandle⟩

/-- Concrete static `{Resource := ULift ℕ}` transfers (external-query dummy vs total-call non-dummy
`relayNetAdv`) and uniform `emulatesDummyWithin_toProtocol`. -/
example :
    Game.IndistinguishableWithin
        (ucDummyGame (distBiasInitProto 3 0 1 8).toProtocol)
        (ucDummyGame (distBitProto 3 0 false).toProtocol)
        (fun κ (r : ULift ℕ) (t : UCTest 3 Unit Bool _ _) => (t.env κ t.aux).IsQueryBounded r.down)
        (fun _ _ => (1 : ℝ≥0) / 8) ∧
      Game.IndistinguishableWithin
        (ucGame (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv)
        (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv)
        (fun κ (r : ULift ℕ) (t : UCTest 3 Unit Bool Unit Unit) =>
          OracleComp.IsQueryBounded (t.env κ t.aux) r.down)
        (fun _ _ => (1 : ℝ≥0) / 8) ∧
      EmulatesDummyWithin (distBiasInitProto 3 0 1 8).toProtocol
        (distBitProto 3 0 false).toProtocol 1 (fun _ _ => 3 * ((1 : ℝ≥0) / 8)) := by
  have hN0 : ∀ κ, CloseTo (((distBiasInitProto 3 0 1 8).initNet κ).eval.map id)
      ((distBitProto 3 0 false).initNet κ).eval ((0 : ℝ≥0) : ℝ≥0∞) := fun _ => by
    simp [distBiasInitProto, distBitProto]
  have hIn0 : ∀ κ i x ps ns, CloseTo
      ((((distBiasInitProto 3 0 1 8).onInput κ i x).run (ps, ns)).eval.map
        (Prod.map id (Prod.map id id)))
      (((distBitProto 3 0 false).onInput κ i x).run (ps, ns)).eval ((0 : ℝ≥0) : ℝ≥0∞) :=
    fun _ _ _ _ _ => by simp [distBiasInitProto, distBitProto, StateT.run]
  have hNet0 : ∀ κ q ns, CloseTo
      ((((distBiasInitProto 3 0 1 8).onNet κ q).run ns).eval.map (Prod.map id id))
      (((distBitProto 3 0 false).onNet κ q).run ns).eval ((0 : ℝ≥0) : ℝ≥0∞) := fun _ _ _ => by
    simp [distBiasInitProto, distBitProto, StateT.run]
  have hd := DistributedProtocol.indistinguishableWithin_toProtocol_dummy
    (Resource := ULift ℕ) (distBiasInitProto 3 0 1 8) (distBitProto 3 0 false) id id
    (Within := fun κ (r : ULift ℕ) (t : UCTest 3 Unit Bool _ _) =>
      (t.env κ t.aux).IsQueryBounded r.down)
    (qZ := fun _ r => r.down) (fun _ _ _ hW => hW)
    (εP := fun _ i => if i = 0 then (1 : ℝ≥0) / 8 else 0) (εN := fun _ => 0) (ε := fun _ => 0)
    biasInit_party_close hN0 hIn0 hNet0
  have ha := DistributedProtocol.indistinguishableWithin_toProtocol_of_adversary
    (Resource := ULift ℕ) (distBiasInitProto 3 0 1 8) (distBitProto 3 0 false) id id relayNetAdv
    (qA := fun _ => 1) relayNetAdv_isBounded
    (Within := fun κ (r : ULift ℕ) (t : UCTest 3 Unit Bool Unit Unit) =>
      OracleComp.IsQueryBounded (t.env κ t.aux) r.down)
    (qZ := fun _ r => r.down) (fun _ _ _ hW => hW)
    (εP := fun _ i => if i = 0 then (1 : ℝ≥0) / 8 else 0) (εN := fun _ => 0) (ε := fun _ => 0)
    biasInit_party_close hN0 hIn0 hNet0
  have he := DistributedProtocol.emulatesDummyWithin_toProtocol
    (distBiasInitProto 3 0 1 8) (distBitProto 3 0 false) id id
    (εP := fun _ => (1 : ℝ≥0) / 8) (εN := fun _ => 0) (ε := fun _ => 0)
    (fun κ i => (biasInit_party_close κ i).mono (by by_cases hi : i = 0 <;> simp [hi]))
    hN0 hIn0 hNet0
  refine ⟨fun κ r t hW => ?_, fun κ r t hW => ?_, ?_⟩
  · simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero, mul_zero] using
      hd κ r t hW
  · simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero, mul_zero] using
      ha κ r t hW
  · rcases he with ⟨S, hS, hAdv⟩
    exact ⟨S, hS, fun Z pZ hZ κ z => by
      simpa only [add_zero, mul_zero, Nat.cast_ofNat] using hAdv Z pZ hZ κ z⟩

/-- Multi-term `< 1` closeness with non-zero `(εP = 1/8, εN = 1/16, ε = 1/32)` totaling
`7/32 < 1`. -/
example :
    Game.advantage
      (ucDummyGame (noisyStepProto 3 0).toProtocol ⟨{1}, distHonestProbeEnv 0, []⟩ 0)
      (ucDummyGame (distBitProto 3 0 false).toProtocol ⟨{1}, distHonestProbeEnv 0, []⟩ 0) ≤
      (7 : ℝ≥0) / 32 := by
  have hNoise := DistributedProtocol.indistinguishableWithin_toProtocol_dummy
    (Resource := ℕ) (noisyStepProto 3 0) (distBitProto 3 0 false) id (fun _ => ())
    (Within := fun κ q (t : UCTest 3 Unit Bool _ _) => (t.env κ t.aux).IsQueryBounded q)
    (qZ := fun _ q => q) (fun _ _ _ hW => hW)
    (εP := fun _ i => if i = 0 then (1 : ℝ≥0) / 8 else 0)
    (εN := fun _ => (1 : ℝ≥0) / 16) (ε := fun _ => (1 : ℝ≥0) / 32)
    (fun _ i => by
      dsimp only [noisyStepProto, distBitProto]
      rw [PMF.map_id]
      by_cases hi : i = 0
      · simpa [hi] using closeTo_biasCoin_false 1 8 (by decide) (by decide)
      · simp [hi])
    (fun _ => by
      dsimp only [noisyStepProto, distBitProto]
      simpa [PMF.pure_map] using
        (closeTo_biasCoin_false 1 16 (by decide) (by decide)).map (fun _ => ()))
    (fun _ _ _ (ps : Bool) (ns : Bool) => by
      dsimp only [noisyStepProto, distBitProto, StateT.run, Prod.map, Function.comp_def]
      have h32 := (closeTo_biasCoin_false 1 32 (by decide) (by decide)).map
        (fun b : Bool => (some (ps || b), (ps, ())))
      simpa [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
        PMF.map_comp, Function.comp_def, Prod.map, Bool.or_false, id_eq] using h32)
    (fun _ _ (ns : Bool) => by
      have h0 : CloseTo
          (((((noisyStepProto 3 0).onNet 0 ()).run ns).eval.map (Prod.map id (fun _ => ()))) :
            PMF (Unit × Unit))
          (PMF.pure ((), ())) 0 := by
        simp only [noisyStepProto, StateT.run, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.bind_const, PMF.pure_map, Prod.map_apply, id_eq]
        exact CloseTo.refl _
      exact CloseTo.mono h0 zero_le)
  have hStep : (Finset.univ.sum fun i : Fin 3 => if i = 0 then (1 : ℝ≥0) / 8 else 0) +
      (1 : ℝ≥0) / 16 + (1 : ℕ) * ((1 : ℝ≥0) / 32) = (7 : ℝ≥0) / 32 := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Nat.cast_one, one_mul]
    norm_num
  exact hStep ▸ hNoise 0 1 ⟨{1}, distHonestProbeEnv 0, []⟩ (map_query_isQueryBounded _ _)

/-! ### 3. Snapshot-adaptive `< 1` closeness across distinct state types -/

private theorem paddedBias_party_close (κ : ℕ) (i : Fin 3) :
    CloseTo ((paddedBiasProto.initParty κ i).eval.map (Prod.fst : Bool × Unit → Bool))
      ((distCorruptFlipProto 3).initParty κ i).eval
      (((if i = 0 then (1 : ℝ≥0) / 8 else 0) : ℝ≥0) : ℝ≥0∞) := by
  dsimp only [paddedBiasProto, distCorruptFlipProto]
  by_cases hi : i = 0
  · simpa [hi, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
      PMF.map_comp, Function.comp_def] using closeTo_biasCoin_false 1 8 (by decide) (by decide)
  · simp [hi]

example (mode : CorruptionMode) (mem : PartyMemory) (κ : ℕ) (z : List Bool) :
    mapCorruptionReport (Prod.fst : Bool × Unit → Bool)
        { current := (true, ()), history := some [(false, ())] } =
        { current := true, history := some [false] } ∧
      mapAdaptiveNetR (Out := Bool) (NetR := Unit) (Prod.fst : Bool × Unit → Bool)
        (.corrupt (some { current := (true, ()), history := some [(false, ())] })) =
        .corrupt (some { current := true, history := some [false] }) ∧
      mapAdaptiveResp (n := 3) (In := Unit) (Out := Bool) (NetQ := Unit) (NetR := Unit)
        (Prod.fst : Bool × Unit → Bool) (.inl (.party 0 ())) (some true) = some true ∧
      (DistributedState.mapRouter (Prod.fst : Bool × Unit → Bool) (Prod.fst : Unit × Bool → Unit)
        { inner := { parties := fun _ : Fin 3 => (true, ()), net := ((), false) }
          corrupted := ({1} : Finset (Fin 3))
          trace := fun _ => [(false, ())] }).corrupted = {1} ∧
      CloseTo
        ((adaptiveRouter mode (paddedBiasProto.toAdaptive mem) κ {1}).init.eval.map
          (DistributedState.mapRouter (Prod.fst : Bool × Unit → Bool)
            (Prod.fst : Unit × Bool → Unit)))
        (adaptiveRouter mode ((distCorruptFlipProto 3).toAdaptive mem) κ {1}).init.eval
        ((1 : ℝ≥0∞) / 8) ∧
      CloseTo
        ((Machine.closeEval
          (((adaptiveRouter mode (paddedBiasProto.toAdaptive mem) κ {1}).handle
              (.inr (.corrupt 0))).run
            { inner := { parties := fun _ => (false, ()), net := ((), true) }
              corrupted := {1}, trace := fun _ => [(false, ())] })).map
          (Prod.map (mapAdaptiveResp (n := 3) (In := Unit) (Out := Bool) (NetQ := Unit)
              (NetR := Unit) (Prod.fst : Bool × Unit → Bool) (.inr (.corrupt 0)))
            (DistributedState.mapRouter (Prod.fst : Bool × Unit → Bool)
              (Prod.fst : Unit × Bool → Unit))))
        (Machine.closeEval
          (((adaptiveRouter mode ((distCorruptFlipProto 3).toAdaptive mem) κ {1}).handle
              (.inr (.corrupt 0))).run
            (DistributedState.mapRouter (Prod.fst : Bool × Unit → Bool)
              (Prod.fst : Unit × Bool → Unit)
              { inner := { parties := fun _ => (false, ()), net := ((), true) }
                corrupted := {1}, trace := fun _ => [(false, ())] })))
        0 ∧
      CloseTo
        (adaptiveExec mode (paddedBiasProto.toAdaptive mem)
          (mapViewSim (Prod.fst : Bool × Unit → Bool) (fun _ => {1}))
          (distCorruptQueryEnv 0) κ z).eval
        (adaptiveExec mode ((distCorruptFlipProto 3).toAdaptive mem)
          (adaptiveDummyAdversary (fun _ => {1}) Unit Unit)
          (distCorruptQueryEnv 0) κ z).eval
        ((1 : ℝ≥0∞) / 8) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld mode ((distCorruptFlipProto 3).toAdaptive mem)
          (adaptiveDummyAdversary (fun _ => {1}) Unit Unit))
        (adaptiveWorld mode (paddedBiasProto.toAdaptive mem)
          (mapViewSim (Prod.fst : Bool × Unit → Bool) (fun _ => {1})))
        (fun κ (r : ULift ℕ) (t : AdaptiveTest 3 Unit Bool _ _) =>
          (t.env κ t.aux).IsQueryBounded r.down)
        (fun _ _ => (1 : ℝ≥0) / 8) ∧
      AdaptiveEmulatesDummyWithin mode ((distCorruptFlipProto 3).toAdaptive mem)
        (paddedBiasProto.toAdaptive mem) 1 (fun _ _ => (1 : ℝ≥0) / 8) ∧
      (mapViewSim (n := 3) (In := Unit) (Out := Bool) (NetQ := Unit) (NetR := Unit)
        (id : Bool → Bool) (fun _ => ∅)) =
        adaptiveDummyAdversary (fun _ => ∅) Unit Unit := by
  have hN : ∀ κ, CloseTo ((paddedBiasProto.initNet κ).eval.map (Prod.fst : Unit × Bool → Unit))
      ((distCorruptFlipProto 3).initNet κ).eval 0 := fun _ => by
    simp [paddedBiasProto, distCorruptFlipProto]
  have hIn : ∀ κ i x ps ns, CloseTo
      (((paddedBiasProto.onInput κ i x).run (ps, ns)).eval.map
        (Prod.map id (Prod.map (Prod.fst : Bool × Unit → Bool) (Prod.fst : Unit × Bool → Unit))))
      (((distCorruptFlipProto 3).onInput κ i x).run (ps.1, ns.1)).eval 0 :=
    fun _ _ _ (ps : Bool × Unit) (ns : Unit × Bool) => by
      simp only [paddedBiasProto, distCorruptFlipProto, StateT.run, ProbComp.eval_pure,
        PMF.pure_map, Prod.map_apply, id_eq]
      exact CloseTo.refl _
  have hNet : ∀ κ q ns, CloseTo
      (((paddedBiasProto.onNet κ q).run ns).eval.map
        (Prod.map id (Prod.fst : Unit × Bool → Unit)))
      (((distCorruptFlipProto 3).onNet κ q).run ns.1).eval 0 := fun _ _ _ => by
    simp [paddedBiasProto, distCorruptFlipProto, StateT.run]
  have hinit := DistributedProtocol.closeTo_adaptiveRouter_init
    paddedBiasProto (distCorruptFlipProto 3) Prod.fst Prod.fst mode mem κ {1}
    (fun _ _ => rfl) (paddedBias_party_close κ) (hN κ)
  have hstep := DistributedProtocol.closeTo_closeEval_adaptiveRouter_handle
    paddedBiasProto (distCorruptFlipProto 3) Prod.fst Prod.fst mode mem κ {1}
    (fun _ _ => rfl) (hIn κ) (hNet κ) (.inr (.corrupt 0))
    { inner := { parties := fun _ => (false, ()), net := ((), true) }
      corrupted := {1}, trace := fun _ => [(false, ())] }
  have hexec := DistributedProtocol.closeTo_eval_adaptiveExec_mapViewSim
    paddedBiasProto (distCorruptFlipProto 3) Prod.fst Prod.fst mode mem (fun _ => {1}) κ
    (fun _ _ => rfl) (paddedBias_party_close κ) (hN κ) (hIn κ) (hNet κ)
    (distCorruptQueryEnv 0) z (map_query_isQueryBounded _ _)
  have hind := DistributedProtocol.indistinguishableWithin_toAdaptive_mapViewSim
    (Resource := ULift ℕ) paddedBiasProto (distCorruptFlipProto 3) Prod.fst Prod.fst mode mem
    (fun _ => {1})
    (Within := fun κ (r : ULift ℕ) (t : AdaptiveTest 3 Unit Bool _ _) =>
      (t.env κ t.aux).IsQueryBounded r.down)
    (qZ := fun _ r => r.down) (fun _ _ _ hW => hW)
    (εP := fun _ i => if i = 0 then (1 : ℝ≥0) / 8 else 0) (εN := fun _ => 0) (ε := fun _ => 0)
    (fun _ _ _ => rfl) paddedBias_party_close hN hIn hNet
  have hemu := DistributedProtocol.adaptiveEmulatesDummyWithin_toAdaptive
    (distCorruptFlipProto 3) paddedBiasProto Prod.fst Prod.fst mode mem
    (εP := fun _ i => if i = 0 then (1 : ℝ≥0) / 8 else 0) (εN := fun _ => 0) (ε := fun _ => 0)
    (fun _ _ _ => rfl) paddedBias_party_close hN hIn hNet
  have hsumE : (∑ i : Fin 3, (((if i = 0 then (1 : ℝ≥0) / 8 else 0) : ℝ≥0) : ℝ≥0∞)) =
      (1 : ℝ≥0∞) / 8 := by
    simp [Fin.sum_univ_three]
  have hsumN (m : ℝ≥0) : (∑ i : Fin 3, if i = 0 then (1 : ℝ≥0) / 8 else 0) + 0 + m * 0 =
      (1 : ℝ≥0) / 8 := by
    simp
  simp only [hsumE, add_zero, mul_zero] at hinit hexec
  refine ⟨rfl, rfl, rfl, rfl, hinit, hstep, hexec, fun κ' r t hW => ?_, fun C₀ => ?_,
    mapViewSim_id _⟩
  · exact hsumN _ ▸ hind κ' r t hW
  · rcases hemu C₀ with ⟨S, hS, hAdv⟩
    refine ⟨S, hS, fun Z pZ hZ κ' z' => ?_⟩
    exact hsumN _ ▸ hAdv Z pZ hZ κ' z'

/-! ### 4. Sharpness, corruption-boundary, and `onCorrupt` separations (`not_of_lt`) -/

private theorem eval_exec_echo_honest {n : ℕ} {AdvQ AdvR : Type}
    (initP : Fin n → ProbComp Bool)
    (A : ExecAdversary n Unit Bool Unit Unit AdvQ AdvR) (C : Finset (Fin n)) (i₀ : Fin n)
    (κ : ℕ) (z : List Bool) :
    let P : DistributedProtocol n Unit Bool Unit Unit :=
      { PartyState := Bool, NetState := Unit, initParty := fun _ => initP,
        initNet := fun _ => pure (),
        onInput := fun _ _ _ => fun (ps, ns) => pure (some ps, (ps, ns)),
        onNet := fun _ _ => fun ns => pure ((), ns) }
    (exec P.toProtocol A C (distHonestProbeEnv i₀) κ z).eval =
      if i₀ ∈ C then PMF.pure false else (initP i₀).eval := by
  intro P
  rw [exec_eq_exec_dummy, exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  have hlink : (absorbAdversary C A (distHonestProbeEnv i₀) κ z) =
      ProbOracleComp.sample (A κ C).init >>= fun _ =>
        (fun r => r.getD false) <$> ProbOracleComp.query
          (spec := protocolSpec n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit))
          (.inl (i₀, ())) := by
    dsimp only [absorbAdversary, Machine.link, liftAdversary, Machine.liftRight, distHonestProbeEnv]
    refine bind_congr fun sA => ?_
    rw [Machine.runFrom_map, Machine.runFrom_query]
    change Prod.fst <$> (Prod.map (fun r : Option Bool => r.getD false) id <$>
      ((fun a => (a, sA)) <$> ProbOracleComp.query
        (spec := protocolSpec n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit))
        (.inl (i₀, ())))) = _
    rw [Functor.map_map, Functor.map_map]
    rfl
  rw [hlink]
  have hrun (s : (corruptRouter C (P.toMachine κ)).State) :
      (Machine.closeEval ((corruptRouter C (P.toMachine κ)).runFrom
        (ProbOracleComp.sample (A κ C).init >>= fun _ =>
          (fun r => r.getD false) <$> ProbOracleComp.query
            (spec := protocolSpec n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit))
            (.inl (i₀, ()))) s)).map Prod.fst =
      PMF.pure (if i₀ ∈ C then false else s.parties i₀) := by
    rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, Machine.closeEval_bind,
      Machine.closeEval_sample, PMF.map_bind]
    have hq : (Machine.closeEval ((corruptRouter C (P.toMachine κ)).runFrom
        ((fun r => r.getD false) <$> ProbOracleComp.query
          (spec := protocolSpec n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit))
          (.inl (i₀, ()))) s)).map Prod.fst =
        PMF.pure (if i₀ ∈ C then false else s.parties i₀) := by
      rw [Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map, PMF.map_comp]
      by_cases hi : i₀ ∈ C
      · rw [corruptRouter_handle_inl_of_mem C _ hi]
        dsimp only [StateT.run]
        erw [Machine.closeEval_pure, PMF.pure_map]
        simp [hi]
      · rw [corruptRouter_handle_inl_of_notMem C _ hi]
        dsimp only [P, DistributedProtocol.toMachine, StateT.run]
        simp only [ProbOracleComp.sample_pure]
        erw [Machine.closeEval_pure, PMF.pure_map]
        simp only [hi, ↓reduceIte]
        rfl
    simp only [hq, PMF.bind_const]
  refine (congrArg (PMF.bind _) (funext hrun)).trans ?_
  dsimp only [corruptRouter, DistributedProtocol.toProtocol, P, DistributedProtocol.toMachine]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    ProbComp.eval_pi_eq_piFin]
  by_cases hi : i₀ ∈ C
  · simp only [hi, ↓reduceIte, PMF.bind_const]
  · simp only [hi, ↓reduceIte]
    exact (PMF.bind_pure_comp (fun v : Fin n → Bool => v i₀) _).symm.trans
      (PMF.piFin_map_eval (fun i => (initP i).eval) i₀)

private theorem eval_exec_distBitProto_corrupt_dummy {n : ℕ} (i₀ : Fin n) (b : Bool)
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    (exec (distBitProto n i₀ b).toProtocol (dummyAdversary n _ _) C
      (distCorruptProbeEnv i₀) κ z).eval =
      if i₀ ∈ C then PMF.pure b else PMF.pure false := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  dsimp only [distCorruptProbeEnv]
  have hstep (s : (corruptRouter C ((distBitProto n i₀ b).toMachine κ)).State) :
      (Machine.closeEval ((corruptRouter C ((distBitProto n i₀ b).toMachine κ)).runFrom
        ((fun r => match r with | .inl (some v) => v | _ => false) <$>
          ProbOracleComp.query (.inr (.inl (i₀, ())))) s)).map Prod.fst =
      PMF.pure (if i₀ ∈ C then s.parties i₀ else false) := by
    rw [Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map, PMF.map_comp]
    by_cases hi : i₀ ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
      dsimp only [distBitProto, DistributedProtocol.toMachine, StateT.map, Functor.map, StateT.run]
      simp only [hi, ↓reduceIte, ProbOracleComp.sample_pure, bind_pure_comp, Functor.map_map]
      erw [Machine.closeEval_pure, PMF.pure_map]
      rfl
    · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
      dsimp only [StateT.run]
      erw [Machine.closeEval_pure, PMF.pure_map]
      simp [hi]
  refine (congrArg (PMF.bind _) (funext hstep)).trans ?_
  dsimp only [corruptRouter, DistributedProtocol.toProtocol, distBitProto,
    DistributedProtocol.toMachine]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    ProbComp.eval_pi_eq_piFin]
  by_cases hi : i₀ ∈ C
  · simp only [hi, ↓reduceIte]
    exact (PMF.bind_pure_comp (fun v : Fin n → Bool => v i₀) _).trans
      (by simpa only [↓reduceIte] using
        PMF.piFin_map_eval (fun i : Fin n => PMF.pure (if i = i₀ then b else false)) i₀)
  · simp only [hi, ↓reduceIte, PMF.bind_const]

private theorem applyInitialCorruptions_empty {n : ℕ} {In Out NetQ NetR : Type}
    (P : DistributedProtocol n In Out NetQ NetR) (mem : PartyMemory) (κ : ℕ)
    (s : DistributedState n P.PartyState P.NetState) :
    (P.toAdaptive mem).applyInitialCorruptions κ ∅ s = s := by
  have hfold : ∀ (l : List (Fin n)) (s : ((P.toAdaptive mem).machine κ).State),
      l.foldl (fun acc i => if i ∈ (∅ : Finset (Fin n)) then
        (P.toAdaptive mem).onCorrupt κ i acc else acc) s = s := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons i l ih =>
      intro s
      rw [List.foldl_cons]
      simp only [Finset.notMem_empty, ↓reduceIte]
      exact ih s
  exact hfold (List.finRange n) s

private theorem eval_adaptiveExec_corruptQuery_on {n : ℕ} (i₀ : Fin n) (mem : PartyMemory)
    (initP : Fin n → Bool) (hinit : initP i₀ = false) (onC : Bool → Bool) (κ : ℕ) (z : List Bool) :
    let P : DistributedProtocol n Unit Bool Unit Unit :=
      { PartyState := Bool, NetState := Unit, initParty := fun _ i => pure (initP i),
        initNet := fun _ => pure (),
        onInput := fun _ _ _ => fun (ps, ns) => pure (some ps, (ps, ns)),
        onNet := fun _ _ => fun ns => pure ((), ns),
        onCorrupt := fun _ _ => onC }
    (adaptiveExec .adaptive (P.toAdaptive mem)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
      (distCorruptQueryEnv i₀) κ z).eval = PMF.pure (onC false) := by
  intro P
  rw [adaptiveExec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  dsimp only [distCorruptQueryEnv]
  have hpi : (PMF.piFin fun i : Fin n => PMF.pure (initP i)) = PMF.pure initP := by
    ext v
    rw [PMF.piFin_apply, PMF.pure_apply]
    by_cases hv : v = initP
    · subst hv; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      simp only [hv, ↓reduceIte]
      rw [Finset.prod_eq_zero (Finset.mem_univ i)]
      simp [PMF.pure_apply, hi]
  let s₀ : (adaptiveRouter .adaptive (P.toAdaptive mem) κ ∅).State :=
    AdaptiveRouterState.mk (DistributedState.mk initP ()) ∅ (fun i => [initP i])
  have hinit_eval : (adaptiveRouter .adaptive (P.toAdaptive mem) κ ∅).init.eval = PMF.pure s₀ := by
    have h0 := applyInitialCorruptions_empty P mem κ (DistributedState.mk initP ())
    dsimp only [adaptiveRouter, DistributedProtocol.toAdaptive, P, DistributedProtocol.toMachine]
      at h0 ⊢
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      ProbComp.eval_pi_eq_piFin, hpi]
    rw [h0]
    rfl
  have hstep (s : (adaptiveRouter .adaptive (P.toAdaptive mem) κ ∅).State)
      (hinner : s.inner = DistributedState.mk initP ()) (hc : s.corrupted = ∅) :
      (Machine.closeEval ((adaptiveRouter .adaptive (P.toAdaptive mem) κ ∅).runFrom
        (ProbOracleComp.query (spec := adaptiveProtocolSpec n Unit Bool Unit Unit P.PartyState)
          (Sum.inr (AdaptiveNetQ.corrupt i₀))) s)).map Prod.fst =
        PMF.pure (.corrupt (some
          { current := onC false,
            history := if mem = .nonErasing then some (s.trace i₀) else none })) := by
    have hc' : i₀ ∉ s.corrupted := by simp [hc]
    have hs : s.inner.parties i₀ = false := by rw [hinner]; exact hinit
    rw [Machine.runFrom_query]
    dsimp only [adaptiveRouter, AdaptiveProtocol.corruptionReport,
      DistributedProtocol.toAdaptive, StateT.run, P]
    simp only [hc', ↓reduceIte, hs]
    erw [Machine.closeEval_pure, PMF.pure_map]
    simp only [Function.update_self]
  erw [hinit_eval, PMF.pure_bind]
  have hfst : ∀ {α β γ : Type} (f : α → γ),
      Prod.fst ∘ Prod.map f (id : β → β) = f ∘ Prod.fst :=
    fun _ => funext fun ⟨_, _⟩ => rfl
  rw [Machine.runFrom_map, Machine.closeEval_map, PMF.map_comp, hfst, ← PMF.map_comp]
  erw [hstep s₀ rfl rfl, PMF.pure_map]

/-- Static corruption boundaries and `not_of_lt` refutations. -/
example (κ : ℕ) (z : List Bool) :
    advantage (distBitProto 3 0 true).toProtocol (distBitProto 3 0 false).toProtocol
        relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) κ z = 1 ∧
      advantage (distBitProto 3 1 true).toProtocol (distBitProto 3 1 false).toProtocol
        relayNetAdv relayNetAdv {1} (distHonestProbeEnv 1) κ z = 0 ∧
      ¬ Game.IndistinguishableWithin
        (ucGame (distBitProto 3 0 true).toProtocol relayNetAdv)
        (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv)
        (fun κ q (t : UCTest 3 Unit Bool Unit Unit) => (t.env κ t.aux).IsQueryBounded q)
        (fun _ _ => (1 : ℝ≥0) / 2) ∧
      advantage (distBitProto 3 1 true).toProtocol (distBitProto 3 1 false).toProtocol
        (dummyAdversary 3 _ _) (dummyAdversary 3 _ _) {1} (distCorruptProbeEnv 1) κ z = 1 ∧
      ¬ Game.IndistinguishableWithin
        (ucDummyGame (distBitProto 3 1 true).toProtocol)
        (ucDummyGame (distBitProto 3 1 false).toProtocol)
        (fun κ q (t : UCTest 3 Unit Bool _ _) => (t.env κ t.aux).IsQueryBounded q)
        (fun _ _ => (1 : ℝ≥0) / 2) := by
  have hnot0 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have hmem1 : (1 : Fin 3) ∈ ({1} : Finset (Fin 3)) := by decide
  have hHon (b : Bool) (i : Fin 3) (k z') :
      (exec (distBitProto 3 i b).toProtocol relayNetAdv {1} (distHonestProbeEnv i) k z').eval =
        if i ∈ ({1} : Finset (Fin 3)) then PMF.pure false else PMF.pure b := by
    simpa [distBitProto, ProbComp.eval_pure] using
      eval_exec_echo_honest (fun j : Fin 3 => pure (if j = i then b else false))
        relayNetAdv {1} i k z'
  have hAdvHon0 (k z') :
      advantage (distBitProto 3 0 true).toProtocol (distBitProto 3 0 false).toProtocol
        relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) k z' = 1 := by
    rw [advantage, hHon, hHon]; simp [hnot0, Game.advantage, Game.succProbability]
  have hAdvHon1 : advantage (distBitProto 3 1 true).toProtocol (distBitProto 3 1 false).toProtocol
      relayNetAdv relayNetAdv {1} (distHonestProbeEnv 1) κ z = 0 := by
    rw [advantage, hHon, hHon]; simp [hmem1]
  have hAdvCor1 (k z') :
      advantage (distBitProto 3 1 true).toProtocol (distBitProto 3 1 false).toProtocol
        (dummyAdversary 3 _ _) (dummyAdversary 3 _ _) {1} (distCorruptProbeEnv 1) k z' = 1 := by
    rw [advantage, eval_exec_distBitProto_corrupt_dummy, eval_exec_distBitProto_corrupt_dummy]
    simp [hmem1, Game.advantage, Game.succProbability]
  have hlt1 : ((1 : ℝ≥0) / 2) < Game.advantage
      (ucGame (distBitProto 3 0 true).toProtocol relayNetAdv ⟨{1}, distHonestProbeEnv 0, []⟩ 0)
      (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv
        ⟨{1}, distHonestProbeEnv 0, []⟩ 0) := by
    change ((1 : ℝ≥0) / 2) < advantage (distBitProto 3 0 true).toProtocol
      (distBitProto 3 0 false).toProtocol relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) 0 []
    rw [hAdvHon0 0 []]; norm_num
  have hlt2 : ((1 : ℝ≥0) / 2) < Game.advantage
      (ucDummyGame (distBitProto 3 1 true).toProtocol ⟨{1}, distCorruptProbeEnv 1, []⟩ 0)
      (ucDummyGame (distBitProto 3 1 false).toProtocol ⟨{1}, distCorruptProbeEnv 1, []⟩ 0) := by
    change ((1 : ℝ≥0) / 2) < advantage (distBitProto 3 1 true).toProtocol
      (distBitProto 3 1 false).toProtocol (dummyAdversary 3 _ _) (dummyAdversary 3 _ _) {1}
      (distCorruptProbeEnv 1) 0 []
    rw [hAdvCor1 0 []]; norm_num
  exact ⟨hAdvHon0 κ z, hAdvHon1,
    Game.IndistinguishableWithin.not_of_lt 0 1 ⟨{1}, distHonestProbeEnv 0, []⟩
      (map_query_isQueryBounded _ _) hlt1,
    hAdvCor1 κ z,
    Game.IndistinguishableWithin.not_of_lt 0 1 ⟨{1}, distCorruptProbeEnv 1, []⟩
      (map_query_isQueryBounded _ _) hlt2⟩

/-- Tight `= 1/8` initialization sharpness, refutation of `< 1/8` (`1/16`), and per-party isolation
at `j = 2 ≠ 0`. -/
example (κ : ℕ) (z : List Bool) :
    advantage (distBiasInitProto 3 0 1 8).toProtocol (distBitProto 3 0 false).toProtocol
        relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) κ z = (1 : ℝ≥0) / 8 ∧
      (exec (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv {1}
        (distHonestProbeEnv 2) κ z).eval = PMF.pure false ∧
      ¬ Game.IndistinguishableWithin
        (ucGame (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv)
        (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv)
        (fun κ q (t : UCTest 3 Unit Bool Unit Unit) => (t.env κ t.aux).IsQueryBounded q)
        (fun _ _ => (1 : ℝ≥0) / 16) := by
  have hnot0 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have hnot2 : (2 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have hne20 : (2 : Fin 3) ≠ 0 := by decide
  have hHon0 (k z') :
      (exec (distBitProto 3 0 false).toProtocol relayNetAdv {1} (distHonestProbeEnv 0) k z').eval =
        PMF.pure false := by
    simpa [hnot0, distBitProto, ProbComp.eval_pure] using
      eval_exec_echo_honest (fun j : Fin 3 => pure (if j = 0 then false else false))
        relayNetAdv {1} 0 k z'
  have hBias0 (k z') :
      (exec (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv {1}
          (distHonestProbeEnv 0) k z').eval true = (1 : ℝ≥0∞) / 8 := by
    have h := eval_exec_echo_honest (fun i => (distBiasInitProto 3 0 1 8).initParty k i)
      relayNetAdv {1} 0 k z'
    change (exec (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv {1}
      (distHonestProbeEnv 0) k z').eval = _ at h
    rw [h]
    dsimp only [distBiasInitProto]
    simp only [hnot0, ↓reduceIte]
    simpa only [Nat.cast_one, Nat.cast_ofNat] using eval_biasCoin_true 1 8 (by decide) (by decide)
  have hAdvBias (k z') :
      advantage (distBiasInitProto 3 0 1 8).toProtocol (distBitProto 3 0 false).toProtocol
        relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) k z' = (1 : ℝ≥0) / 8 := by
    rw [advantage, hHon0 k z']
    simpa only [Nat.cast_one, Nat.cast_ofNat] using advantage_pmf_eq_of_true_pure_false
      (exec (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv {1}
        (distHonestProbeEnv 0) k z').eval 1 8 (by simpa using hBias0 k z')
  have hIso : (exec (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv {1}
      (distHonestProbeEnv 2) κ z).eval = PMF.pure false := by
    have h := eval_exec_echo_honest (fun i => (distBiasInitProto 3 0 1 8).initParty κ i)
      relayNetAdv {1} 2 κ z
    change (exec (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv {1}
      (distHonestProbeEnv 2) κ z).eval = _ at h
    rw [h]
    simp [hnot2, hne20, distBiasInitProto, ProbComp.eval_pure]
  have hlt : ((1 : ℝ≥0) / 16) < Game.advantage
      (ucGame (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv ⟨{1}, distHonestProbeEnv 0, []⟩ 0)
      (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv
        ⟨{1}, distHonestProbeEnv 0, []⟩ 0) := by
    change ((1 : ℝ≥0) / 16) < advantage (distBiasInitProto 3 0 1 8).toProtocol
      (distBitProto 3 0 false).toProtocol relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) 0 []
    rw [hAdvBias 0 []]
    norm_num
  exact ⟨hAdvBias κ z, hIso,
    Game.IndistinguishableWithin.not_of_lt 0 1 ⟨{1}, distHonestProbeEnv 0, []⟩
      (map_query_isQueryBounded _ _) hlt⟩

/-- Adaptive vs static `onCorrupt` separation (`0` in `.static`, `1` in `.adaptive`) and direct
`not_of_lt` refutation for both `.erasing` and `.nonErasing`. -/
example (mem : PartyMemory) (κ : ℕ) (z : List Bool) :
    adaptiveExec .static ((distCorruptFlipProto 3).toAdaptive mem)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) (distCorruptQueryEnv 0) κ z =
      adaptiveExec .static ((distBitProto 3 0 false).toAdaptive mem)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) (distCorruptQueryEnv 0) κ z ∧
      adaptiveAdvantage .adaptive ((distCorruptFlipProto 3).toAdaptive mem)
        ((distBitProto 3 0 false).toAdaptive mem)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
        (distCorruptQueryEnv 0) κ z = 1 ∧
      ¬ Game.IndistinguishableWithin
        (adaptiveWorld .adaptive ((distCorruptFlipProto 3).toAdaptive mem)
          (adaptiveDummyAdversary (fun _ => ∅) Unit Unit))
        (adaptiveWorld .adaptive ((distBitProto 3 0 false).toAdaptive mem)
          (adaptiveDummyAdversary (fun _ => ∅) Unit Unit))
        (fun κ q (t : AdaptiveTest 3 Unit Bool _ _) => (t.env κ t.aux).IsQueryBounded q)
        (fun _ _ => (1 : ℝ≥0) / 2) := by
  have hstat : adaptiveExec .static ((distCorruptFlipProto 3).toAdaptive mem)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) (distCorruptQueryEnv 0) κ z =
      adaptiveExec .static ((distBitProto 3 0 false).toAdaptive mem)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) (distCorruptQueryEnv 0) κ z := by
    have hR : adaptiveRouter .static ((distCorruptFlipProto 3).toAdaptive mem) κ ∅ =
        adaptiveRouter .static ((distBitProto 3 0 false).toAdaptive mem) κ ∅ := by
      dsimp only [adaptiveRouter]
      congr 1
    exact congrArg (fun R => ((liftAdaptiveAdversary _).comp R).run (distCorruptQueryEnv 0 κ z)) hR
  have h1 (k z') : adaptiveAdvantage .adaptive ((distCorruptFlipProto 3).toAdaptive mem)
      ((distBitProto 3 0 false).toAdaptive mem)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
      (distCorruptQueryEnv 0) k z' = 1 := by
    have he1 := eval_adaptiveExec_corruptQuery_on (0 : Fin 3) mem (fun _ => false) rfl (!·) k z'
    have he2 := eval_adaptiveExec_corruptQuery_on (0 : Fin 3) mem
      (fun i => if i = 0 then false else false) (by simp) id k z'
    dsimp only [adaptiveAdvantage]
    erw [he1, he2]
    simp [Game.advantage, Game.succProbability]
  have hlt : ((1 : ℝ≥0) / 2) < Game.advantage
      (adaptiveWorld .adaptive ((distCorruptFlipProto 3).toAdaptive mem)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) ⟨distCorruptQueryEnv 0, []⟩ 0)
      (adaptiveWorld .adaptive ((distBitProto 3 0 false).toAdaptive mem)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) ⟨distCorruptQueryEnv 0, []⟩ 0) := by
    change ((1 : ℝ≥0) / 2) < adaptiveAdvantage _ _ _ _ _ _ 0 []
    rw [h1 0 []]
    norm_num
  exact ⟨hstat, h1 κ z,
    Game.IndistinguishableWithin.not_of_lt 0 1 ⟨distCorruptQueryEnv 0, []⟩
      (map_query_isQueryBounded _ _) hlt⟩

end CslibFrontierTests.Crypto.ConcreteUcDistributedProtocol
