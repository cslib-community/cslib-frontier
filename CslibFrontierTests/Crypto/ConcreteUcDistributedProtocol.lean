/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.DistributedProtocolConcrete

/-!
# Concrete tests for `DistributedProtocolConcrete`

Private checks of `CslibFrontier/Crypto/Protocols/UC/DistributedProtocolConcrete.lean` on concrete
`3`-party protocols: tight per-party and router budgets, heterogeneous static closeness at `1 / 8`
on concrete tests, snapshot-adaptive closeness across distinct state types, and the sharpness and
boundary witnesses (`distBitProto`, `distBiasInitProto`, `distCorruptFlipProto`) showing that the
corruption boundary, the per-party initialization sum, and the `onCorrupt` hypothesis are needed.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcDistributedProtocol

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

/-! ### Helper distributions and concrete protocols -/

private theorem card_filter_val_lt (w D : ℕ) (hD : 0 < D) (hw : w ≤ D) :
    (Finset.univ.filter fun r : Fin (D - 1 + 1) => r.val < w).card = w := by
  have heq : (Finset.univ.filter fun r : Fin (D - 1 + 1) => r.val < w).image Fin.val =
      Finset.range w := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨r, hr, hrv⟩ => hrv ▸ hr, fun hk => ⟨⟨k, by omega⟩, hk, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]

private theorem closeTo_biasCoin_false (w D : ℕ) (hD : 0 < D) (hw : w ≤ D) :
    CloseTo
      ((ProbComp.unifFin (D - 1) >>= fun r => pure (decide (r.val < w))).eval)
      (pure false : ProbComp Bool).eval ((w : ℝ≥0∞) / D) := by
  have htrue : (ProbComp.unifFin (D - 1) >>= fun r => pure (decide (r.val < w))).eval true =
      (w : ℝ≥0∞) / D := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_unifFin, PMF.bind_apply,
      tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.sub_add_cancel hD,
      PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
    rw [card_filter_val_lt w D hD hw]
  have hadv : Game.advantage
      (ProbComp.unifFin (D - 1) >>= fun r => pure (decide (r.val < w))).eval
      (pure false : ProbComp Bool).eval ≤ (w : ℝ≥0) / D := by
    rw [Game.advantage, Game.succProbability, Game.succProbability, htrue]
    have htnn0 : (0 : ℝ≥0∞).toNNReal = 0 := rfl
    simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      htnn0, ENNReal.toNNReal_div, ENNReal.toNNReal_natCast, nnDist]
    apply le_of_eq
    ext
    change dist ((w : ℝ≥0) / D) 0 = _
    rw [NNReal.dist_eq]
    simp only [NNReal.coe_zero, sub_zero, abs_eq_self]
    positivity
  have hcl := Game.closeTo_iff_advantage_le.mpr hadv
  simpa [ENNReal.coe_div (by positivity : (D : ℝ≥0) ≠ 0)] using hcl

/-! ### Concrete sharpness and boundary-separation witnesses -/

/-- `n`-party distributed protocol initializing party `i₀` to bit `b` and every other party to
`false`, echoing each party's own local bit on input (`0` calls). -/
private def distBitProto (n : ℕ) (i₀ : Fin n) (b : Bool) :
    DistributedProtocol n Unit Bool Unit Unit where
  PartyState := Bool
  NetState := Unit
  initParty _ i := pure (if i = i₀ then b else false)
  initNet _ := pure ()
  onInput _ _ _ := fun (ps, ns) => pure (some ps, (ps, ns))
  onNet _ _ := fun ns => pure ((), ns)

/-- `n`-party distributed protocol where party `i₀` initializes from a `w / D` Bernoulli coin
(`1` call) and every other party initializes deterministically to `false` (`0` calls). -/
private def distBiasInitProto (n : ℕ) (i₀ : Fin n) (w D : ℕ) :
    DistributedProtocol n Unit Bool Unit Unit where
  PartyState := Bool
  NetState := Unit
  initParty _ i :=
    if i = i₀ then do
      let r ← ProbComp.unifFin (D - 1)
      pure (decide (r.val < w))
    else pure false
  initNet _ := pure ()
  onInput _ _ _ := fun (ps, ns) => pure (some ps, (ps, ns))
  onNet _ _ := fun ns => pure ((), ns)

/-- `n`-party distributed protocol initializing every party to `false`, whose `onCorrupt` hook
flips the corrupted party's local state bit. -/
private def distCorruptFlipProto (n : ℕ) :
    DistributedProtocol n Unit Bool Unit Unit where
  PartyState := Bool
  NetState := Unit
  initParty _ _ := pure false
  initNet _ := pure ()
  onInput _ _ _ := fun (ps, ns) => pure (some ps, (ps, ns))
  onNet _ _ := fun ns => pure ((), ns)
  onCorrupt _ _ ps := !ps

/-- `1`-query static environment activating party `i₀` directly and returning its Boolean output. -/
private def distHonestProbeEnv {n : ℕ} {AdvQ AdvR : Type} (i₀ : Fin n) :
    Environment n Unit Bool AdvQ AdvR :=
  fun _ _ => (fun r => r.getD false) <$>
    ProbOracleComp.query (spec := execSpec n Unit Bool AdvQ AdvR) (.inl (i₀, ()))

/-- `1`-query static environment activating party `i₀` through `dummyAdversary`'s corrupted-party
channel `.inr (.inl (i₀, ()))`. -/
private def distCorruptProbeEnv {n : ℕ} (i₀ : Fin n) :
    Environment n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit) :=
  fun _ _ => (fun r => match r with | .inl (some b) => b | _ => false) <$>
    ProbOracleComp.query
      (spec := execSpec n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit))
      (.inr (.inl (i₀, ())))

/-- `1`-query adaptive environment sending `.corrupt i₀` through `adaptiveDummyAdversary` and
returning `report.current` (or `false` on `none`). -/
private def distCorruptQueryEnv {n : ℕ} (i₀ : Fin n) :
    AdaptiveEnvironment n Unit Bool (AdaptiveNetQ n Unit Unit) (AdaptiveNetR Bool Unit Bool) :=
  fun _ _ => (fun r => match r with | .corrupt (some rep) => rep.current | _ => false) <$>
    ProbOracleComp.query
      (spec := adaptiveExecSpec n Unit Bool (AdaptiveNetQ n Unit Unit)
        (AdaptiveNetR Bool Unit Bool))
      (.inr (.corrupt i₀))

/-- `distBiasInitProto` has tight machine call budget `1` (versus `n` under uniform `n * bInitP`),
since only party `i₀` draws a coin at initialization. -/
private theorem distBiasInitProto_isBounded {n : ℕ} (i₀ : Fin n) (w D : ℕ) (κ : ℕ) :
    ((distBiasInitProto n i₀ w D).toMachine κ).IsBounded 1 := by
  have hInitP (i : Fin n) : ((distBiasInitProto n i₀ w D).initParty κ i).IsQueryBounded
      (if i = i₀ then 1 else 0) := by
    dsimp only [distBiasInitProto]
    by_cases hi : i = i₀
    · simp only [hi, ↓reduceIte]
      exact ((OracleComp.IsCostBounded.query (D - 1)).bind fun _ => .pure _ 0).mono (by simp)
    · simp only [hi, ↓reduceIte]
      exact .pure _ 0
  have hsum : (∑ i : Fin n, if i = i₀ then 1 else 0) = 1 := by simp
  have h := (distBiasInitProto n i₀ w D).toMachine_isBounded_tight (κ := κ) hInitP
    (.pure _ 0) (fun _ _ _ _ => .pure _ 0) (fun _ _ => .pure _ 0)
  exact h.mono (by dsimp only [DistributedProtocol.distMachineBound]; rw [hsum]; omega)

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

/-- Against `distBitProto n i₀ b`, `distHonestProbeEnv i₀` outputs `PMF.pure b` when `i₀ ∉ C` and
`PMF.pure false` when `i₀ ∈ C`, for every adversary `A`. -/
private theorem eval_exec_distBitProto_honest {n : ℕ} {AdvQ AdvR : Type} (i₀ : Fin n) (b : Bool)
    (A : ExecAdversary n Unit Bool Unit Unit AdvQ AdvR) (C : Finset (Fin n))
    (κ : ℕ) (z : List Bool) :
    (exec (distBitProto n i₀ b).toProtocol A C (distHonestProbeEnv i₀) κ z).eval =
      if i₀ ∈ C then PMF.pure false else PMF.pure b := by
  have h := eval_exec_echo_honest (fun i : Fin n => pure (if i = i₀ then b else false)) A C i₀ κ z
  simpa [distBitProto, ProbComp.eval_pure] using h

/-- **Static corruption-boundary separation (honest party `i₀ ∉ C`):** `distHonestProbeEnv i₀`
achieves advantage `1` separating `distBitProto n i₀ true` from `distBitProto n i₀ false` against
every pair of adversaries/simulators `A, S`. -/
private theorem advantage_distBitProto_honest_of_notMem {n : ℕ} {AdvQ AdvR : Type} (i₀ : Fin n)
    (A S : ExecAdversary n Unit Bool Unit Unit AdvQ AdvR)
    {C : Finset (Fin n)} (hi₀ : i₀ ∉ C) (κ : ℕ) (z : List Bool) :
    advantage (distBitProto n i₀ true).toProtocol (distBitProto n i₀ false).toProtocol
      A S C (distHonestProbeEnv i₀) κ z = 1 := by
  rw [advantage, eval_exec_distBitProto_honest, eval_exec_distBitProto_honest]
  simp only [hi₀, ↓reduceIte, Game.advantage]
  ext
  simp

/-- When `i₀ ∈ C`, `distHonestProbeEnv i₀` is blocked by `corruptRouter` and gets advantage `0`. -/
private theorem advantage_distBitProto_honest_of_mem {n : ℕ} {AdvQ AdvR : Type} (i₀ : Fin n)
    (A S : ExecAdversary n Unit Bool Unit Unit AdvQ AdvR)
    {C : Finset (Fin n)} (hi₀ : i₀ ∈ C) (κ : ℕ) (z : List Bool) :
    advantage (distBitProto n i₀ true).toProtocol (distBitProto n i₀ false).toProtocol
      A S C (distHonestProbeEnv i₀) κ z = 0 := by
  rw [advantage, eval_exec_distBitProto_honest, eval_exec_distBitProto_honest]
  simp [hi₀]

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

/-- **Static corruption-boundary separation (corrupted party `i₀ ∈ C`):** `distCorruptProbeEnv i₀`
achieves advantage `1` through `dummyAdversary` when `i₀ ∈ C`. -/
private theorem advantage_distBitProto_corrupt_dummy_of_mem {n : ℕ} (i₀ : Fin n)
    {C : Finset (Fin n)} (hi₀ : i₀ ∈ C) (κ : ℕ) (z : List Bool) :
    advantage (distBitProto n i₀ true).toProtocol (distBitProto n i₀ false).toProtocol
      (dummyAdversary n _ _) (dummyAdversary n _ _) C (distCorruptProbeEnv i₀) κ z = 1 := by
  rw [advantage, eval_exec_distBitProto_corrupt_dummy, eval_exec_distBitProto_corrupt_dummy]
  simp only [hi₀, ↓reduceIte, Game.advantage]
  ext
  simp

/-- When `i₀ ∉ C`, `distCorruptProbeEnv i₀` is blocked by `corruptRouter` and gets advantage `0`. -/
private theorem advantage_distBitProto_corrupt_dummy_of_notMem {n : ℕ} (i₀ : Fin n)
    {C : Finset (Fin n)} (hi₀ : i₀ ∉ C) (κ : ℕ) (z : List Bool) :
    advantage (distBitProto n i₀ true).toProtocol (distBitProto n i₀ false).toProtocol
      (dummyAdversary n _ _) (dummyAdversary n _ _) C (distCorruptProbeEnv i₀) κ z = 0 := by
  rw [advantage, eval_exec_distBitProto_corrupt_dummy, eval_exec_distBitProto_corrupt_dummy]
  simp [hi₀]

/-- Exact `true`-probability `w / D` of `distHonestProbeEnv i₀` against `distBiasInitProto` for
any honest party `i₀ ∉ C` and any adversary `A`. -/
private theorem eval_exec_distBiasInitProto_honest {n : ℕ} {AdvQ AdvR : Type} (i₀ : Fin n)
    (w D : ℕ) (hD : 0 < D) (hw : w ≤ D)
    (A : ExecAdversary n Unit Bool Unit Unit AdvQ AdvR) {C : Finset (Fin n)} (hi₀ : i₀ ∉ C)
    (κ : ℕ) (z : List Bool) :
    (exec (distBiasInitProto n i₀ w D).toProtocol A C (distHonestProbeEnv i₀) κ z).eval true =
      (w : ℝ≥0∞) / D := by
  have h := eval_exec_echo_honest (fun i => (distBiasInitProto n i₀ w D).initParty κ i) A C i₀ κ z
  change (exec (distBiasInitProto n i₀ w D).toProtocol A C
    (distHonestProbeEnv i₀) κ z).eval = _ at h
  rw [h]
  simp only [hi₀, ↓reduceIte, distBiasInitProto, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_unifFin, PMF.bind_apply, tsum_fintype,
    PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.sub_add_cancel hD, PMF.pure_apply,
    eq_comm (a := true), decide_eq_true_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [card_filter_val_lt w D hD hw]

/-- **Tight heterogeneous initialization sharpness:** for `i₀ ∉ C` and `w ≤ D`,
`distHonestProbeEnv i₀` achieves advantage literally equal to `w / D` against every `A, S`,
matching `closeTo_toMachine_init_sum`'s per-party sum `∑ i, εP i = w / D` with equality. -/
private theorem advantage_distBiasInitProto_eq {n : ℕ} {AdvQ AdvR : Type} (i₀ : Fin n)
    (w D : ℕ) (hD : 0 < D) (hw : w ≤ D)
    (A S : ExecAdversary n Unit Bool Unit Unit AdvQ AdvR) {C : Finset (Fin n)} (hi₀ : i₀ ∉ C)
    (κ : ℕ) (z : List Bool) :
    advantage (distBiasInitProto n i₀ w D).toProtocol (distBitProto n i₀ false).toProtocol
      A S C (distHonestProbeEnv i₀) κ z = (w : ℝ≥0) / D := by
  rw [advantage, Game.advantage, Game.succProbability, Game.succProbability,
    eval_exec_distBitProto_honest, eval_exec_distBiasInitProto_honest i₀ w D hD hw A hi₀ κ z]
  have htnn0 : (0 : ℝ≥0∞).toNNReal = 0 := rfl
  simp only [hi₀, ↓reduceIte, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
    htnn0, ENNReal.toNNReal_div, ENNReal.toNNReal_natCast, nnDist]
  ext
  change dist ((w : ℝ≥0) / D) 0 = _
  rw [NNReal.dist_eq]
  simp only [NNReal.coe_zero, sub_zero, abs_eq_self]
  positivity

/-- **Concrete per-party isolation witness:** activating any honest party `j ≠ i₀` (`j ∉ C`) in
`distBiasInitProto` always outputs `PMF.pure false`, unaffected by party `i₀`'s coin flip or
arbitrary adversary `A`. -/
private theorem eval_exec_distBiasInitProto_other_honest {n : ℕ} {AdvQ AdvR : Type} (i₀ j : Fin n)
    (hji : j ≠ i₀) (w D : ℕ)
    (A : ExecAdversary n Unit Bool Unit Unit AdvQ AdvR) {C : Finset (Fin n)} (hj : j ∉ C)
    (κ : ℕ) (z : List Bool) :
    (exec (distBiasInitProto n i₀ w D).toProtocol A C (distHonestProbeEnv j) κ z).eval =
      PMF.pure false := by
  have h := eval_exec_echo_honest (fun i => (distBiasInitProto n i₀ w D).initParty κ i) A C j κ z
  change (exec (distBiasInitProto n i₀ w D).toProtocol A C
    (distHonestProbeEnv j) κ z).eval = _ at h
  rw [h]
  simp [hj, hji, distBiasInitProto, ProbComp.eval_pure]

private theorem applyInitialCorruptions_empty {n : ℕ} {In Out NetQ NetR : Type}
    (P : DistributedProtocol n In Out NetQ NetR) (mem : PartyMemory) (κ : ℕ)
    (s : DistributedState n P.PartyState P.NetState) :
    (P.toAdaptive mem).applyInitialCorruptions κ ∅ s = s := by
  have hfold : ∀ (l : List (Fin n)) (acc : DistributedState n P.PartyState P.NetState),
      l.foldl (fun a i => if i ∈ (∅ : Finset (Fin n)) then
        (P.toAdaptive mem).onCorrupt κ i a else a) acc = acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons i tl ih =>
      intro acc
      change List.foldl _
        (if i ∈ (∅ : Finset (Fin n)) then (P.toAdaptive mem).onCorrupt κ i acc else acc) tl = acc
      simp only [Finset.notMem_empty, ↓reduceIte]
      exact ih acc
  exact hfold (List.finRange n) s

/-- **Static-mode invariance of `onCorrupt`:** in `.static` mode with `A.initial κ = ∅`,
`distCorruptFlipProto` and `distBitProto n i₀ false` have literally identical `adaptiveExec`
computations for every environment `Z` and every `mem` (so `adaptiveAdvantage = 0`). -/
private theorem adaptiveExec_static_distCorruptFlip_eq {n : ℕ} {AdvQ AdvR : Type} (i₀ : Fin n)
    (mem : PartyMemory)
    (A : AdaptiveAdversary n Unit Bool Unit Unit Bool AdvQ AdvR)
    (hA0 : ∀ κ, A.initial κ = ∅)
    (Z : AdaptiveEnvironment n Unit Bool AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    adaptiveExec .static ((distCorruptFlipProto n).toAdaptive mem) A Z κ z =
      adaptiveExec .static ((distBitProto n i₀ false).toAdaptive mem) A Z κ z := by
  have hR : adaptiveRouter .static ((distCorruptFlipProto n).toAdaptive mem) κ (A.initial κ) =
      adaptiveRouter .static ((distBitProto n i₀ false).toAdaptive mem) κ (A.initial κ) := by
    rw [hA0 κ]
    have h1 := applyInitialCorruptions_empty (distCorruptFlipProto n) mem κ
    dsimp only [adaptiveRouter]
    congr 1
    have hbody1 :
        (fun s₀ : DistributedState n Bool Unit =>
          (pure (AdaptiveRouterState.mk
            (((distCorruptFlipProto n).toAdaptive mem).applyInitialCorruptions κ ∅ s₀) ∅
            (fun i => (((distCorruptFlipProto n).toAdaptive mem).view κ i
              (((distCorruptFlipProto n).toAdaptive mem).applyInitialCorruptions κ ∅ s₀)) ::
                [])) : ProbComp _)) =
        (fun s₀ : DistributedState n Bool Unit =>
          (pure (AdaptiveRouterState.mk s₀ ∅ (fun i => [s₀.parties i])) : ProbComp _)) := by
      funext s₀; erw [h1]; rfl
    have hMinit : ((distCorruptFlipProto n).toMachine κ).init =
        ((distBitProto n i₀ false).toMachine κ).init := by
      dsimp only [DistributedProtocol.toMachine, distCorruptFlipProto, distBitProto]
      congr 2
      funext i
      simp
    change ((distCorruptFlipProto n).toMachine κ).init >>= _ =
      ((distBitProto n i₀ false).toMachine κ).init >>= _
    erw [hbody1]
    exact congrArg (· >>= fun s₀ : DistributedState n Bool Unit =>
      (pure (AdaptiveRouterState.mk s₀ ∅ (fun i => [s₀.parties i])) : ProbComp _)) hMinit
  exact congrArg (fun R => ((liftAdaptiveAdversary (A.machine κ)).comp R).run (Z κ z)) hR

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
  have hstep (s : (adaptiveRouter .adaptive (P.toAdaptive mem) κ ∅).State)
      (hcor : s.corrupted = ∅) (hs : s.inner.parties i₀ = false) :
      (Machine.closeEval ((adaptiveRouter .adaptive (P.toAdaptive mem) κ ∅).runFrom
        ((fun r => match r with | .corrupt (some rep) => rep.current | _ => false) <$>
          ProbOracleComp.query (.inr (.corrupt i₀))) s)).map Prod.fst =
      PMF.pure (onC false) := by
    rw [Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map, PMF.map_comp]
    dsimp only [adaptiveRouter, AdaptiveProtocol.corruptionReport, DistributedProtocol.toAdaptive,
      StateT.run, P]
    simp only [hcor, Finset.notMem_empty, ↓reduceIte]
    erw [Machine.closeEval_pure, PMF.pure_map]
    simp [hs]
  have hinit_eval : (adaptiveRouter .adaptive (P.toAdaptive mem) κ ∅).init.eval =
      PMF.pure (AdaptiveRouterState.mk (DistributedState.mk initP ()) ∅
        (fun i => [initP i])) := by
    dsimp only [adaptiveRouter]
    have hpi : (PMF.piFin fun i : Fin n => PMF.pure (initP i)) = PMF.pure initP := by
      ext v
      rw [PMF.piFin_apply, PMF.pure_apply]
      by_cases hv : v = initP
      · subst hv; simp
      · have hex : ∃ i, v i ≠ initP i := by
          by_contra h; exact hv (funext fun i => not_ne_iff.mp (not_exists.mp h i))
        obtain ⟨i, hi⟩ := hex
        simp only [hv, ↓reduceIte]
        rw [Finset.prod_eq_zero (Finset.mem_univ i)]
        simp [PMF.pure_apply, hi]
    have h0 := applyInitialCorruptions_empty P mem κ (DistributedState.mk initP ())
    dsimp only [DistributedProtocol.toAdaptive, P, DistributedProtocol.toMachine] at h0 ⊢
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      ProbComp.eval_pi_eq_piFin, hpi]
    rw [h0]
  erw [hinit_eval, PMF.pure_bind]
  exact hstep _ rfl hinit

/-- **Adaptive `onCorrupt` separation (`= 1` vs `= 0`):** in `.adaptive` mode with `C₀ = ∅`, the
`1`-query environment `distCorruptQueryEnv i₀` distinguishes `distCorruptFlipProto` from
`distBitProto n i₀ false` with exact advantage `1` for every `mem` (`.erasing` or `.nonErasing`).
-/
private theorem adaptiveAdvantage_distCorruptFlip_adaptive_eq_one {n : ℕ} (i₀ : Fin n)
    (mem : PartyMemory) (κ : ℕ) (z : List Bool) :
    adaptiveAdvantage .adaptive ((distCorruptFlipProto n).toAdaptive mem)
      ((distBitProto n i₀ false).toAdaptive mem)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
      (distCorruptQueryEnv i₀) κ z = 1 := by
  have h1 := eval_adaptiveExec_corruptQuery_on i₀ mem (fun _ => false) rfl (!·) κ z
  have h2 := eval_adaptiveExec_corruptQuery_on i₀ mem (fun i => if i = i₀ then false else false)
    (by simp) id κ z
  dsimp only [adaptiveAdvantage]
  change Game.advantage
    (adaptiveExec .adaptive ((distCorruptFlipProto n).toAdaptive mem)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) (distCorruptQueryEnv i₀) κ z).eval
    (adaptiveExec .adaptive ((distBitProto n i₀ false).toAdaptive mem)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) (distCorruptQueryEnv i₀) κ z).eval = 1
  erw [h1, h2]
  simp only [Game.advantage]
  ext
  simp

/-- `3`-party protocol with richer state types (`PartyState := Bool × Unit`,
`NetState := Unit × Bool`), `1/8`-biased initialization at party `0`, and bit-flipping `onCorrupt`.
-/
private def paddedBiasProto : DistributedProtocol 3 Unit Bool Unit Unit where
  PartyState := Bool × Unit
  NetState := Unit × Bool
  initParty _ i :=
    if i = (0 : Fin 3) then do
      let r ← ProbComp.unifFin 7
      pure (decide (r.val < 1), ())
    else pure (false, ())
  initNet _ := pure ((), true)
  onInput _ _ _ := fun (ps, ns) => pure (some ps.1, (ps, ns))
  onNet _ _ := fun ns => pure ((), ns)
  onCorrupt _ _ ps := (!ps.1, ())

/-- Stateless `1`-call non-dummy adversary forwarding network queries verbatim. -/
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
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (OracleComp.IsCostBounded.query (spec := probOracleSpec
      (netSpec (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit))) (.inr (.inr q)))

/-! ### 1. Tight per-party call budgets -/

section BudgetChecks

private theorem budget_distBiasInit_tight :
    DistributedProtocol.distMachineBound (fun i : Fin 3 => if i = 0 then 1 else 0) 0 0 0 = 1 ∧
      DistributedProtocol.distMachineBound (fun i : Fin 3 => if i = 0 then 1 else 0) 0 0 0 < 3 := by
  decide

private theorem budget_adaptiveRouter_and_mapViewSim (κ : ℕ) :
    (adaptiveRouter .adaptive ((distBiasInitProto 3 0 1 8).toAdaptive .nonErasing) κ {1}).IsBounded
        1 ∧
      ((distBiasInitProto 3 0 1 8).toMachine κ).IsBounded 1 ∧
      ((mapViewSim (n := 3) (In := Unit) (Out := Bool) (NetQ := Unit) (NetR := Unit)
        (Prod.fst : Bool × Unit → Bool) (fun _ => {1})).machine κ).IsBounded 1 := by
  have hInitP (i : Fin 3) : ((distBiasInitProto 3 0 1 8).initParty κ i).IsQueryBounded
      (if i = 0 then 1 else 0) := by
    dsimp only [distBiasInitProto]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact ((OracleComp.IsCostBounded.query 7).bind fun _ => .pure _ 0).mono (by simp)
    · simp only [hi, ↓reduceIte]
      exact .pure _ 0
  have hRouter := adaptiveRouter_isBounded .adaptive
    ((distBiasInitProto 3 0 1 8).toAdaptive .nonErasing) κ {1}
    ((distBiasInitProto 3 0 1 8).toMachine_isBounded_tight (κ := κ) hInitP (.pure _ 0)
      (fun _ _ _ _ => .pure _ 0) (fun _ _ => .pure _ 0))
  have hB : DistributedProtocol.distMachineBound
      (fun i : Fin 3 => if i = 0 then 1 else 0) 0 0 0 = 1 := budget_distBiasInit_tight.1
  rw [hB] at hRouter
  exact ⟨hRouter, distBiasInitProto_isBounded 0 1 8 κ,
    mapViewSim_isBounded (Prod.fst : Bool × Unit → Bool) (fun _ => {1}) κ⟩

private theorem budget_execMachine_composite (κ : ℕ) :
    (paddedBiasProto.toMachine κ).IsBounded 1 ∧
      (adaptiveExecMachine .adaptive (paddedBiasProto.toAdaptive .nonErasing)
        (mapViewSim (Prod.fst : Bool × Unit → Bool) (fun _ => {1})) κ).IsBounded 5 := by
  have hInitP (i : Fin 3) : (paddedBiasProto.initParty κ i).IsQueryBounded
      (if i = 0 then 1 else 0) := by
    dsimp only [paddedBiasProto]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact ((OracleComp.IsCostBounded.query 7).bind fun _ => .pure _ 0).mono (by simp)
    · simp only [hi, ↓reduceIte]
      exact .pure _ 0
  have hM := paddedBiasProto.toMachine_isBounded_tight (κ := κ)
    hInitP (.pure _ 0) (fun _ _ _ _ => .pure _ 0) (fun _ _ => .pure _ 0)
  have hR := adaptiveRouter_isBounded .adaptive (paddedBiasProto.toAdaptive .nonErasing) κ {1} hM
  have hB : DistributedProtocol.distMachineBound
      (fun i : Fin 3 => if i = 0 then 1 else 0) 0 0 0 = 1 := budget_distBiasInit_tight.1
  rw [hB] at hM hR
  have hS := mapViewSim_isBounded (n := 3) (In := Unit) (Out := Bool) (NetQ := Unit) (NetR := Unit)
    (Prod.fst : Bool × Unit → Bool) (fun _ => {1}) κ
  exact ⟨hM, ((Machine.isBounded_liftRight _ hS).comp hR).mono (by decide)⟩

end BudgetChecks

/-! ### 2. Heterogeneous static `< 1` closeness and `{Resource : Type*}` transfers -/

section StaticClosenessChecks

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

private theorem biasInit_initNet_close (κ : ℕ) :
    CloseTo (((distBiasInitProto 3 0 1 8).initNet κ).eval.map id)
      ((distBitProto 3 0 false).initNet κ).eval (0 : ℝ≥0) := by
  dsimp only [distBiasInitProto, distBitProto]
  rw [PMF.map_id, ENNReal.coe_zero]
  exact CloseTo.refl _

private theorem biasInit_onInput_close (κ : ℕ) (i : Fin 3) (x : Unit) (ps : Bool) (ns : Unit) :
    CloseTo
      ((((distBiasInitProto 3 0 1 8).onInput κ i x).run (ps, ns)).eval.map
        (Prod.map id (Prod.map id id)))
      (((distBitProto 3 0 false).onInput κ i x).run (ps, ns)).eval (0 : ℝ≥0) := by
  dsimp only [distBiasInitProto, distBitProto]
  simp only [Prod.map_id, PMF.map_id, ENNReal.coe_zero]
  exact CloseTo.refl _

private theorem biasInit_onNet_close (κ : ℕ) (q : Unit) (ns : Unit) :
    CloseTo
      ((((distBiasInitProto 3 0 1 8).onNet κ q).run ns).eval.map (Prod.map id id))
      (((distBitProto 3 0 false).onNet κ q).run ns).eval (0 : ℝ≥0) := by
  dsimp only [distBiasInitProto, distBitProto]
  simp only [Prod.map_id, PMF.map_id, ENNReal.coe_zero]
  exact CloseTo.refl _

private theorem static_init_and_query_bounded_regime (κ : ℕ) :
    CloseTo
        (((distBiasInitProto 3 0 1 8).toMachine κ).init.eval.map (DistributedState.map id id))
        ((distBitProto 3 0 false).toMachine κ).init.eval ((1 : ℝ≥0∞) / 8) ∧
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
        ((1 : ℝ≥0∞) / 8) := by
  have hsum :
      (∑ i : Fin 3, (((if i = 0 then (1 : ℝ≥0) / 8 else 0) : ℝ≥0) : ℝ≥0∞)) = 1 / 8 := by
    simp [Fin.sum_univ_three]
  have hinit := DistributedProtocol.closeTo_toMachine_init_sum
    (distBiasInitProto 3 0 1 8) (distBitProto 3 0 false) id id κ
    (biasInit_party_close κ) (biasInit_initNet_close κ)
  rw [hsum, ENNReal.coe_zero, add_zero] at hinit
  have hq : (ProbOracleComp.sample (ProbComp.unifFin 3) >>= fun _ =>
      (fun r => r.getD false) <$> ProbOracleComp.query
        (spec := protocolSpec 3 Unit Bool (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit))
        (.inl (0, ()))).IsQueryBounded 1 := by
    have h1 : (ProbOracleComp.sample
        (spec := protocolSpec 3 Unit Bool (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit))
        (ProbComp.unifFin 3)).IsQueryBounded 0 :=
      OracleComp.IsCostBounded.query (spec := probOracleSpec
        (protocolSpec 3 Unit Bool (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit))) (.inl 3)
    have h2 : ((fun r => r.getD false) <$> ProbOracleComp.query
        (spec := protocolSpec 3 Unit Bool (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit))
        (.inl (0, ()))).IsQueryBounded 1 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
    exact (h1.bind fun _ => h2).mono (by simp)
  have hrun := DistributedProtocol.closeTo_eval_corruptRouter_run_of_isQueryBounded
    (distBiasInitProto 3 0 1 8) (distBitProto 3 0 false) id id {1} κ
    (biasInit_party_close κ) (biasInit_initNet_close κ)
    (biasInit_onInput_close κ) (biasInit_onNet_close κ) hq
  rw [hsum, ENNReal.coe_zero, add_zero, mul_zero, add_zero] at hrun
  exact ⟨hinit, hrun⟩

/-- Universe-1 `{Resource := ULift ℕ}` transfer under `dummyAdversary` (`≤ 1/8 < 1`). -/
private theorem static_dummy_ulift_indistinguishable :
    Game.IndistinguishableWithin
      (ucDummyGame (distBiasInitProto 3 0 1 8).toProtocol)
      (ucDummyGame (distBitProto 3 0 false).toProtocol)
      (fun (κ : ℕ) (r : ULift ℕ) (t : UCTest 3 Unit Bool _ _) =>
        (t.env κ t.aux).IsQueryBounded r.down)
      (fun _ _ => (1 : ℝ≥0) / 8) := by
  have h := DistributedProtocol.indistinguishableWithin_toProtocol_dummy
    (Resource := ULift ℕ) (distBiasInitProto 3 0 1 8) (distBitProto 3 0 false) id id
    (Within := fun κ (r : ULift ℕ) (t : UCTest 3 Unit Bool _ _) =>
      (t.env κ t.aux).IsQueryBounded r.down)
    (qZ := fun _ r => r.down) (fun _ _ _ hW => hW)
    (εP := fun _ i => if i = 0 then (1 : ℝ≥0) / 8 else 0) (εN := fun _ => 0) (ε := fun _ => 0)
    biasInit_party_close biasInit_initNet_close biasInit_onInput_close biasInit_onNet_close
  intro κ r t hW
  have hle := h κ r t hW
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero, mul_zero] at hle
  exact hle

/-- Non-dummy call-bounded adversary `relayNetAdv` transfer (`{Resource := ULift ℕ}`, `≤ 1/8 < 1`).
-/
private theorem static_nonDummy_adversary_indistinguishable :
    Game.IndistinguishableWithin
      (ucGame (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv)
      (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv)
      (fun (κ : ℕ) (r : ULift ℕ) (t : UCTest 3 Unit Bool Unit Unit) =>
        OracleComp.IsQueryBounded (t.env κ t.aux) r.down)
      (fun _ _ => (1 : ℝ≥0) / 8) := by
  have h := DistributedProtocol.indistinguishableWithin_toProtocol_of_adversary
    (Resource := ULift ℕ) (distBiasInitProto 3 0 1 8) (distBitProto 3 0 false) id id relayNetAdv
    (qA := fun _ => 1) (fun κ C => relayNetAdv_isBounded κ C)
    (Within := fun κ (r : ULift ℕ) (t : UCTest 3 Unit Bool Unit Unit) =>
      OracleComp.IsQueryBounded (t.env κ t.aux) r.down)
    (qZ := fun _ r => r.down) (fun _ _ _ hW => hW)
    (εP := fun _ i => if i = 0 then (1 : ℝ≥0) / 8 else 0) (εN := fun _ => 0) (ε := fun _ => 0)
    biasInit_party_close biasInit_initNet_close biasInit_onInput_close biasInit_onNet_close
  intro κ r t hW
  have hle := h κ r t hW
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero, mul_zero] at hle
  exact hle

/-- Both static transfers on the concrete test probing honest party `0` (`1` external query). -/
private theorem static_transfers_concrete_test :
    Game.advantage
        (ucDummyGame (distBiasInitProto 3 0 1 8).toProtocol ⟨∅, distHonestProbeEnv 0, []⟩ 0)
        (ucDummyGame (distBitProto 3 0 false).toProtocol ⟨∅, distHonestProbeEnv 0, []⟩ 0) ≤
        1 / 8 ∧
      Game.advantage
        (ucGame (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv ⟨∅, distHonestProbeEnv 0, []⟩ 0)
        (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv ⟨∅, distHonestProbeEnv 0, []⟩ 0) ≤
        1 / 8 :=
  ⟨static_dummy_ulift_indistinguishable 0 (ULift.up.{1} 1) _
      (((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)).mono
        (by simp)),
    static_nonDummy_adversary_indistinguishable 0 (ULift.up.{1} 1) _
      (((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)).mono
        (by simp))⟩

end StaticClosenessChecks

/-! ### 3. Snapshot-adaptive `< 1` closeness across distinct state types -/

section AdaptiveClosenessChecks

private theorem paddedBias_party_close (κ : ℕ) (i : Fin 3) :
    CloseTo ((paddedBiasProto.initParty κ i).eval.map (Prod.fst : Bool × Unit → Bool))
      ((distCorruptFlipProto 3).initParty κ i).eval
      (((if i = 0 then (1 : ℝ≥0) / 8 else 0) : ℝ≥0) : ℝ≥0∞) := by
  dsimp only [paddedBiasProto, distCorruptFlipProto]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    have h := closeTo_biasCoin_false 1 8 (by decide) (by decide)
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, Nat.cast_one, Nat.cast_ofNat] at h
    simpa only [ENNReal.coe_div (by positivity : (8 : ℝ≥0) ≠ 0), ENNReal.coe_one,
      ENNReal.coe_ofNat] using h
  · simp only [hi, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, ENNReal.coe_zero]
    exact CloseTo.refl _

private theorem paddedBias_initNet_close (κ : ℕ) :
    CloseTo ((paddedBiasProto.initNet κ).eval.map (Prod.fst : Unit × Bool → Unit))
      ((distCorruptFlipProto 3).initNet κ).eval 0 := by
  simp only [paddedBiasProto, distCorruptFlipProto, ProbComp.eval_pure, PMF.pure_map]
  exact CloseTo.refl _

private theorem paddedBias_onInput_close (κ : ℕ) (i : Fin 3) (x : Unit)
    (ps : Bool × Unit) (ns : Unit × Bool) :
    CloseTo
      (((paddedBiasProto.onInput κ i x).run (ps, ns)).eval.map
        (Prod.map id (Prod.map (Prod.fst : Bool × Unit → Bool) (Prod.fst : Unit × Bool → Unit))))
      (((distCorruptFlipProto 3).onInput κ i x).run (ps.1, ns.1)).eval 0 := by
  simp only [paddedBiasProto, distCorruptFlipProto, StateT.run, ProbComp.eval_pure, PMF.pure_map,
    Prod.map_apply, id_eq]
  exact CloseTo.refl _

private theorem paddedBias_onNet_close (κ : ℕ) (q : Unit) (ns : Unit × Bool) :
    CloseTo
      (((paddedBiasProto.onNet κ q).run ns).eval.map
        (Prod.map id (Prod.fst : Unit × Bool → Unit)))
      (((distCorruptFlipProto 3).onNet κ q).run ns.1).eval 0 := by
  simp only [paddedBiasProto, distCorruptFlipProto, StateT.run, ProbComp.eval_pure, PMF.pure_map,
    Prod.map_apply, id_eq]
  exact CloseTo.refl _

private theorem mapView_helpers_compute :
    let rep : CorruptionReport (Bool × Unit) :=
      { current := (true, ()), history := some [(false, ())] }
    mapCorruptionReport (Prod.fst : Bool × Unit → Bool) rep =
        { current := true, history := some [false] } ∧
      mapAdaptiveNetR (Out := Bool) (NetR := Unit) (Prod.fst : Bool × Unit → Bool)
        (.corrupt (some rep)) = .corrupt (some { current := true, history := some [false] }) ∧
      (DistributedState.mapRouter (Prod.fst : Bool × Unit → Bool) (Prod.fst : Unit × Bool → Unit)
        { inner := { parties := fun _ : Fin 3 => (true, ()), net := ((), false) }
          corrupted := ({1} : Finset (Fin 3))
          trace := fun _ => [(false, ())] }).corrupted = {1} := by
  exact ⟨rfl, rfl, rfl⟩

private theorem adaptive_router_and_exec_close (mode : CorruptionMode) (mem : PartyMemory)
    (κ : ℕ) (z : List Bool) :
    CloseTo
        ((adaptiveRouter mode (paddedBiasProto.toAdaptive mem) κ {1}).init.eval.map
          (DistributedState.mapRouter (Prod.fst : Bool × Unit → Bool)
            (Prod.fst : Unit × Bool → Unit)))
        (adaptiveRouter mode ((distCorruptFlipProto 3).toAdaptive mem) κ {1}).init.eval
        ((1 : ℝ≥0∞) / 8) ∧
      CloseTo
        (adaptiveExec mode (paddedBiasProto.toAdaptive mem)
          (mapViewSim (Prod.fst : Bool × Unit → Bool) (fun _ => {1}))
          (distCorruptQueryEnv 0) κ z).eval
        (adaptiveExec mode ((distCorruptFlipProto 3).toAdaptive mem)
          (adaptiveDummyAdversary (fun _ => {1}) Unit Unit)
          (distCorruptQueryEnv 0) κ z).eval
        ((1 : ℝ≥0∞) / 8) := by
  have hsum :
      (∑ i : Fin 3, (((if i = 0 then (1 : ℝ≥0) / 8 else 0) : ℝ≥0) : ℝ≥0∞)) = 1 / 8 := by
    simp [Fin.sum_univ_three]
  have hinit := DistributedProtocol.closeTo_adaptiveRouter_init
    paddedBiasProto (distCorruptFlipProto 3) Prod.fst Prod.fst mode mem κ {1}
    (fun _ _ => rfl) (paddedBias_party_close κ) (paddedBias_initNet_close κ)
  rw [hsum, add_zero] at hinit
  have hq : (distCorruptQueryEnv (n := 3) 0 κ z).IsQueryBounded 1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  have hexec := DistributedProtocol.closeTo_eval_adaptiveExec_mapViewSim
    paddedBiasProto (distCorruptFlipProto 3) Prod.fst Prod.fst mode mem (fun _ => {1}) κ
    (fun _ _ => rfl) (paddedBias_party_close κ) (paddedBias_initNet_close κ)
    (paddedBias_onInput_close κ) (paddedBias_onNet_close κ) (distCorruptQueryEnv 0) z hq
  rw [hsum, add_zero, mul_zero, add_zero] at hexec
  exact ⟨hinit, hexec⟩

/-- Universe-1 `{Resource := ULift ℕ}` adaptive transfer + concrete `AdaptiveEmulatesDummyWithin`
across distinct `PartyState` (`Bool × Unit` vs `Bool`) and `NetState` (`Unit × Bool` vs `Unit`),
for every `mode` and `mem`. -/
private theorem adaptive_ulift_and_emulates_regime (mode : CorruptionMode) (mem : PartyMemory) :
    Game.IndistinguishableWithin
        (adaptiveWorld mode ((distCorruptFlipProto 3).toAdaptive mem)
          (adaptiveDummyAdversary (fun _ => {1}) Unit Unit))
        (adaptiveWorld mode (paddedBiasProto.toAdaptive mem)
          (mapViewSim (Prod.fst : Bool × Unit → Bool) (fun _ => {1})))
        (fun (κ : ℕ) (r : ULift ℕ) (t : AdaptiveTest 3 Unit Bool _ _) =>
          (t.env κ t.aux).IsQueryBounded r.down)
        (fun _ _ => (1 : ℝ≥0) / 8) ∧
      AdaptiveEmulatesDummyWithin mode ((distCorruptFlipProto 3).toAdaptive mem)
        (paddedBiasProto.toAdaptive mem) 1 (fun _ _ => (1 : ℝ≥0) / 8) ∧
      (adaptiveExec .adaptive ((distCorruptFlipProto 3).toAdaptive mem)
          (mapViewSim id (fun _ => ∅)) (distCorruptQueryEnv 0) 0 []).eval = PMF.pure true := by
  have hind := DistributedProtocol.indistinguishableWithin_toAdaptive_mapViewSim
    (Resource := ULift ℕ) paddedBiasProto (distCorruptFlipProto 3) Prod.fst Prod.fst mode mem
    (fun _ => {1})
    (Within := fun κ (r : ULift ℕ) (t : AdaptiveTest 3 Unit Bool _ _) =>
      (t.env κ t.aux).IsQueryBounded r.down)
    (qZ := fun _ r => r.down) (fun _ _ _ hW => hW)
    (εP := fun _ i => if i = 0 then (1 : ℝ≥0) / 8 else 0) (εN := fun _ => 0) (ε := fun _ => 0)
    (fun _ _ _ => rfl) (fun κ i => paddedBias_party_close κ i)
    paddedBias_initNet_close paddedBias_onInput_close paddedBias_onNet_close
  have hemu := DistributedProtocol.adaptiveEmulatesDummyWithin_toAdaptive
    (distCorruptFlipProto 3) paddedBiasProto Prod.fst Prod.fst mode mem
    (εP := fun _ i => if i = 0 then (1 : ℝ≥0) / 8 else 0) (εN := fun _ => 0) (ε := fun _ => 0)
    (fun _ _ _ => rfl) (fun κ i => paddedBias_party_close κ i)
    paddedBias_initNet_close paddedBias_onInput_close paddedBias_onNet_close
  refine ⟨fun κ r t hW => ?_, ?_, ?_⟩
  · have hle := hind κ r t hW
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero, mul_zero] at hle
    exact hle
  · intro C₀
    rcases hemu C₀ with ⟨S, hS, hAdv⟩
    refine ⟨S, hS, fun Z pZ hZ κ z => ?_⟩
    have hle := hAdv Z pZ hZ κ z
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero, mul_zero] at hle
    exact hle
  · erw [adaptiveExec_mapViewSim_id]
    exact eval_adaptiveExec_corruptQuery_on 0 mem (fun _ => false) rfl (!·) 0 []

end AdaptiveClosenessChecks

/-! ### 4. Exact sharpness, boundary separations, and `not_of_lt` refutations -/

section BoundaryChecks

private theorem static_honest_boundary_and_refutation (κ : ℕ) (z : List Bool) :
    (exec (distBitProto 3 0 true).toProtocol relayNetAdv {1} (distHonestProbeEnv 0) κ z).eval =
        PMF.pure true ∧
      advantage (distBitProto 3 0 true).toProtocol (distBitProto 3 0 false).toProtocol
        relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) κ z = 1 ∧
      advantage (distBitProto 3 1 true).toProtocol (distBitProto 3 1 false).toProtocol
        relayNetAdv relayNetAdv {1} (distHonestProbeEnv 1) κ z = 0 ∧
      ¬ Game.IndistinguishableWithin
        (ucGame (distBitProto 3 0 true).toProtocol relayNetAdv)
        (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv)
        (fun (κ : ℕ) (q : ℕ) (t : UCTest 3 Unit Bool Unit Unit) =>
          (t.env κ t.aux).IsQueryBounded q)
        (fun _ _ => (1 : ℝ≥0) / 2) := by
  have hnot : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have hmem : (1 : Fin 3) ∈ ({1} : Finset (Fin 3)) := by decide
  have heval := eval_exec_distBitProto_honest 0 true relayNetAdv {1} κ z
  simp only [hnot, ↓reduceIte] at heval
  have h1 := advantage_distBitProto_honest_of_notMem 0 relayNetAdv relayNetAdv hnot κ z
  have h0 := advantage_distBitProto_honest_of_mem 1 relayNetAdv relayNetAdv hmem κ z
  let t0 : UCTest 3 Unit Bool Unit Unit := ⟨{1}, distHonestProbeEnv 0, []⟩
  have hq : (t0.env 0 t0.aux).IsQueryBounded 1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  have hlt : ((1 : ℝ≥0) / 2) <
      Game.advantage
        (ucGame (distBitProto 3 0 true).toProtocol relayNetAdv t0 0)
        (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv t0 0) := by
    change ((1 : ℝ≥0) / 2) < advantage (distBitProto 3 0 true).toProtocol
      (distBitProto 3 0 false).toProtocol relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) 0 []
    rw [advantage_distBitProto_honest_of_notMem 0 relayNetAdv relayNetAdv hnot 0 []]
    norm_num
  exact ⟨heval, h1, h0, Game.IndistinguishableWithin.not_of_lt 0 1 t0 hq hlt⟩

private theorem static_corrupt_boundary_and_refutation (κ : ℕ) (z : List Bool) :
    advantage (distBitProto 3 1 true).toProtocol (distBitProto 3 1 false).toProtocol
        (dummyAdversary 3 _ _) (dummyAdversary 3 _ _) {1} (distCorruptProbeEnv 1) κ z = 1 ∧
      advantage (distBitProto 3 0 true).toProtocol (distBitProto 3 0 false).toProtocol
        (dummyAdversary 3 _ _) (dummyAdversary 3 _ _) {1} (distCorruptProbeEnv 0) κ z = 0 ∧
      ¬ Game.IndistinguishableWithin
        (ucDummyGame (distBitProto 3 1 true).toProtocol)
        (ucDummyGame (distBitProto 3 1 false).toProtocol)
        (fun (κ : ℕ) (q : ℕ) (t : UCTest 3 Unit Bool _ _) => (t.env κ t.aux).IsQueryBounded q)
        (fun _ _ => (1 : ℝ≥0) / 2) := by
  have hmem : (1 : Fin 3) ∈ ({1} : Finset (Fin 3)) := by decide
  have hnot : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have h1 := advantage_distBitProto_corrupt_dummy_of_mem 1 hmem κ z
  have h0 := advantage_distBitProto_corrupt_dummy_of_notMem 0 hnot κ z
  let t1 : UCTest 3 Unit Bool (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit) :=
    ⟨{1}, distCorruptProbeEnv 1, []⟩
  have hq : (t1.env 0 t1.aux).IsQueryBounded 1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  have hlt : ((1 : ℝ≥0) / 2) <
      Game.advantage
        (ucDummyGame (distBitProto 3 1 true).toProtocol t1 0)
        (ucDummyGame (distBitProto 3 1 false).toProtocol t1 0) := by
    change ((1 : ℝ≥0) / 2) < advantage (distBitProto 3 1 true).toProtocol
      (distBitProto 3 1 false).toProtocol (dummyAdversary 3 _ _) (dummyAdversary 3 _ _) {1}
      (distCorruptProbeEnv 1) 0 []
    rw [advantage_distBitProto_corrupt_dummy_of_mem 1 hmem 0 []]
    norm_num
  exact ⟨h1, h0, Game.IndistinguishableWithin.not_of_lt 0 1 t1 hq hlt⟩

/-- Tight `= 1/8` initialization sharpness, refutation of `< 1/8` (`1/16`), and per-party isolation
at `j = 2 ≠ 0`. -/
private theorem biasInit_sharpness_and_isolation (κ : ℕ) (z : List Bool) :
    (exec (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv {1}
        (distHonestProbeEnv 0) κ z).eval true = (1 : ℝ≥0∞) / 8 ∧
      advantage (distBiasInitProto 3 0 1 8).toProtocol (distBitProto 3 0 false).toProtocol
        relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) κ z = (1 : ℝ≥0) / 8 ∧
      (exec (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv {1}
        (distHonestProbeEnv 2) κ z).eval = PMF.pure false ∧
      ¬ Game.IndistinguishableWithin
        (ucGame (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv)
        (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv)
        (fun (κ : ℕ) (q : ℕ) (t : UCTest 3 Unit Bool Unit Unit) =>
          (t.env κ t.aux).IsQueryBounded q)
        (fun _ _ => (1 : ℝ≥0) / 16) := by
  have hnot0 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have hnot2 : (2 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have hne : (2 : Fin 3) ≠ 0 := by decide
  have hp := eval_exec_distBiasInitProto_honest 0 1 8 (by decide) (by decide) relayNetAdv hnot0 κ z
  have ha := advantage_distBiasInitProto_eq 0 1 8 (by decide) (by decide)
    relayNetAdv relayNetAdv hnot0 κ z
  have hiso := eval_exec_distBiasInitProto_other_honest 0 2 hne 1 8 relayNetAdv hnot2 κ z
  let t0 : UCTest 3 Unit Bool Unit Unit := ⟨{1}, distHonestProbeEnv 0, []⟩
  have hq : (t0.env 0 t0.aux).IsQueryBounded 1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  have hlt : ((1 : ℝ≥0) / 16) <
      Game.advantage
        (ucGame (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv t0 0)
        (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv t0 0) := by
    change ((1 : ℝ≥0) / 16) < advantage (distBiasInitProto 3 0 1 8).toProtocol
      (distBitProto 3 0 false).toProtocol relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) 0 []
    rw [advantage_distBiasInitProto_eq 0 1 8 (by decide) (by decide)
      relayNetAdv relayNetAdv hnot0 0 []]
    norm_num
  exact ⟨by simpa using hp, by simpa using ha, hiso,
    Game.IndistinguishableWithin.not_of_lt 0 1 t0 hq hlt⟩

/-- Adaptive vs static `onCorrupt` separation (`0` in `.static`, `1` in `.adaptive`) and direct
`not_of_lt` refutation for both `.erasing` and `.nonErasing`. -/
private theorem adaptive_onCorrupt_separation_and_refutation (mem : PartyMemory)
    (κ : ℕ) (z : List Bool) :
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
        (fun (κ : ℕ) (q : ℕ) (t : AdaptiveTest 3 Unit Bool _ _) => (t.env κ t.aux).IsQueryBounded q)
        (fun _ _ => (1 : ℝ≥0) / 2) := by
  have hstat := adaptiveExec_static_distCorruptFlip_eq (0 : Fin 3) mem
    (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) (fun _ => rfl) (distCorruptQueryEnv 0) κ z
  have hadv := adaptiveAdvantage_distCorruptFlip_adaptive_eq_one (0 : Fin 3) mem κ z
  let t0 : AdaptiveTest 3 Unit Bool (AdaptiveNetQ 3 Unit Unit) (AdaptiveNetR Bool Unit Bool) :=
    ⟨distCorruptQueryEnv 0, []⟩
  have hq : (t0.env 0 t0.aux).IsQueryBounded 1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  have hlt : ((1 : ℝ≥0) / 2) <
      Game.advantage
        (adaptiveWorld .adaptive ((distCorruptFlipProto 3).toAdaptive mem)
          (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) t0 0)
        (adaptiveWorld .adaptive ((distBitProto 3 0 false).toAdaptive mem)
          (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) t0 0) := by
    change ((1 : ℝ≥0) / 2) < adaptiveAdvantage .adaptive ((distCorruptFlipProto 3).toAdaptive mem)
      ((distBitProto 3 0 false).toAdaptive mem)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) (distCorruptQueryEnv 0) 0 []
    rw [adaptiveAdvantage_distCorruptFlip_adaptive_eq_one (0 : Fin 3) mem 0 []]
    norm_num
  exact ⟨hstat, hadv, Game.IndistinguishableWithin.not_of_lt 0 1 t0 hq hlt⟩

end BoundaryChecks

end CslibFrontierTests.Crypto.ConcreteUcDistributedProtocol
