/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComKernel
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Emulation
public import CslibFrontier.Crypto.Protocols.UC.MultiSession
public import CslibFrontier.Crypto.Protocols.UC.PairEmbed
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComChallengeSteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComNetSteps
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support

/-!
# Statistical UC Realization of `fMultiHCom n cap` from Pairwise `fHCom2`

This module assembles the coupling kernel `multiHComKernel` (`MultiHComKernel.lean`) and the
top-level single-step discharge `closeTo_step_multiHCom` (`MultiHComChallengeSteps.lean`,
incorporating `MultiHComSteps.lean`, `MultiHComNetSteps.lean`, and `MultiHComDeliverySteps.lean`)
into the statistical UC realization of `fMultiHCom n cap` by `multiHComProtocol n cap` in this
library's call-bounded, static-corruption, pull-based UC port model (`Execution.lean`,
`DummyAdversary.lean`, `MultiSession.lean`).

## Security guarantees and model scope

* **Concrete adaptive statistical simulation (`closeTo_exec_multiHCom_dummy`,
  `advantage_multiHCom_dummy_le`):** for every capacity schedule `cap : ℕ → ℕ`, static corruption
  set `C : Finset (Fin n)`, arbitrary `Environment` `Z`, `κ : ℕ`, and `z : List Bool`, the
  real and ideal execution distributions against `dummyAdversary` and the straight-line
  constant-budget simulator `multiHComSim n cap` (`multiHComSim_polyBounded`, budget
  `Polynomial.C 2`) are within `multiHComErr n cap C κ`, which equals
  `(C.card * cap κ) * 2⁻¹ ^ (κ + 1)` when `2 ≤ (Finset.univ \ C).card` and `0` when
  `C = ∅`, `n ≤ 2`, or `(Finset.univ \ C).card ≤ 1`.
* **Call-bounded concrete and asymptotic UC realization (`realizesWithin_multiHCom`,
  `realizes_multiHCom`, `realizes_multiHCom_of_hCom2`):** `realizesWithin_multiHCom` yields
  black-box simulator overhead `compSimPoly (Polynomial.C 2)` and environment-independent error
  `(n * cap κ) * 2⁻¹ ^ (κ + 1)` for arbitrary `cap`; when `cap` is polynomially bounded,
  `realizes_multiHCom` establishes `Realizes (multiHComProtocol n cap) (fMultiHCom n cap)` and
  `realizes_multiHCom_of_hCom2` composes with any budgeted two-party protocol `π` realizing
  `fHCom2 (multiHComPairCap n cap)`.
* **Authenticated-channel hybrid model & call-budget scope:** as in `MultiHComProtocol.lean`, outer
  consistency-check delivery enforces authenticated-channel wire guards (the adversary controls
  scheduling and observes payloads, but cannot forge honest-party commitments or openings).
  `RealizesWithin` and `Realizes` bound oracle and coin calls of unbounded adversaries,
  environments, and simulators rather than Turing-machine runtime; no equivalence with interactive
  Turing machine UC ([Canetti2020]) is claimed, and strict-PPT `Computational.EmulatesOn` is not
  established here.
* **Honest-run completeness (`honestMultiHComEnv`, `eval_exec_multiHCom_honest_complete`):** an
  explicit honest environment commits two distinct slots `(id₀, b₀)` and `(id₁, b₁)` at `C = ∅`,
  executes all `(κ + 1)`-round pairwise consistency checks, delivers commitments and the linear
  XOR opening `[id₀, id₁]`, and observes `b₀ ^^ b₁` with probability `1`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.multiHComErr`: concrete statistical error bound vanishing when
  `C = ∅` or `(Finset.univ \ C).card ≤ 1`.
* `Cslib.Crypto.Protocols.UC.honestMultiHComEnv`: honest-run completeness environment.

## Main results

* `Cslib.Crypto.Protocols.UC.multiHComSim_polyBounded`: constant `Polynomial.C 2` call budget for
  `multiHComSim n cap`.
* `Cslib.Crypto.Protocols.UC.closeTo_exec_multiHCom_dummy`: `CloseTo` bound for `dummyAdversary`.
* `Cslib.Crypto.Protocols.UC.eval_exec_multiHCom_dummy_eq_of_err_zero`,
  `eval_exec_multiHCom_dummy_eq_of_empty`, `eval_exec_multiHCom_dummy_eq_of_le_two`: exact `0`-error
  execution equality whenever `multiHComErr = 0` (including `C = ∅` and `n ≤ 2`).
* `Cslib.Crypto.Protocols.UC.advantage_multiHCom_dummy_le`: concrete dummy-adversary advantage
  bound.
* `Cslib.Crypto.Protocols.UC.emulatesDummyWithin_multiHCom`, `realizesWithin_multiHCom`: concrete
  statistical dummy emulation and UC realization for arbitrary `cap : ℕ → ℕ`.
* `Cslib.Crypto.Protocols.UC.realizes_multiHCom`, `realizes_multiHCom_of_hCom2`: asymptotic UC
  realization of `fMultiHCom n cap` for polynomially bounded `cap`.
* `Cslib.Crypto.Protocols.UC.eval_exec_multiHCom_honest_complete`: honest-run completeness
  (`= PMF.pure true`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3 and Theorem 22: UC
  realization, dummy adversary, and composition adapted to this library's call-bounded
  static-corruption model.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Concrete statistical error bound and boundary properties -/

/-- Concrete statistical simulation error `(C.card * cap κ) * 2⁻¹ ^ (κ + 1)` for
`multiHComProtocol n cap` against `fMultiHCom n cap`, vanishing when `(Finset.univ \ C).card ≤ 1`
or `C = ∅`. -/
@[expose] noncomputable def multiHComErr (n : ℕ) (cap : ℕ → ℕ) (C : Finset (Fin n)) (κ : ℕ) :
    ℝ≥0 :=
  if (Finset.univ \ C).card ≤ 1 then 0 else ((C.card * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)

/-- `multiHComErr` vanishes whenever at most one party is honest. -/
theorem multiHComErr_of_honest_card_le_one {n : ℕ} (cap : ℕ → ℕ) {C : Finset (Fin n)}
    (hcard : (Finset.univ \ C).card ≤ 1) (κ : ℕ) : multiHComErr n cap C κ = 0 := by
  simp [multiHComErr, hcard]

/-- `multiHComErr` vanishes when no party is corrupted (`C = ∅`). -/
theorem multiHComErr_empty (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) :
    multiHComErr n cap (∅ : Finset (Fin n)) κ = 0 := by
  simp [multiHComErr]

/-- `multiHComErr` vanishes when every party is corrupted (`C = Finset.univ`). -/
theorem multiHComErr_univ (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) :
    multiHComErr n cap (Finset.univ : Finset (Fin n)) κ = 0 := by
  simp [multiHComErr]

/-- `multiHComErr` vanishes for `n ≤ 2` parties and every corruption set `C`. -/
theorem multiHComErr_of_le_two {n : ℕ} (hn : n ≤ 2) (cap : ℕ → ℕ) (C : Finset (Fin n)) (κ : ℕ) :
    multiHComErr n cap C κ = 0 := by
  by_cases hC : C = ∅
  · subst hC
    exact multiHComErr_empty n cap κ
  · have hpos : 0 < C.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hC)
    have hs : (Finset.univ \ C).card = n - C.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin]
    exact multiHComErr_of_honest_card_le_one cap (by omega) κ

/-- Corruption-set-independent upper bound `(n * cap κ) * 2⁻¹ ^ (κ + 1)` on `multiHComErr`. -/
theorem multiHComErr_le_global (n : ℕ) (cap : ℕ → ℕ) (C : Finset (Fin n)) (κ : ℕ) :
    multiHComErr n cap C κ ≤ ((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  dsimp only [multiHComErr]
  split_ifs
  · exact zero_le
  · refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact_mod_cast Nat.mul_le_mul_right (cap κ) (le_trans (Finset.card_le_univ C) (by simp))

private theorem coe_multiHComErr (n : ℕ) (cap : ℕ → ℕ) (C : Finset (Fin n)) (κ : ℕ) :
    ((multiHComErr n cap C κ : ℝ≥0) : ℝ≥0∞) =
      if (Finset.univ \ C).card ≤ 1 then 0
      else ((C.card * cap κ : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (κ + 1))⁻¹ := by
  dsimp only [multiHComErr]
  split_ifs
  · simp
  · rw [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_pow,
      ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat, ENNReal.inv_pow]

/-! ### Simulator call budget, initial kernel identity, and UC realization -/

/-- `multiHComSim n cap` makes at most `2` oracle/coin calls per activation. -/
theorem multiHComSim_polyBounded (n : ℕ) (cap : ℕ → ℕ) :
    (multiHComSim n cap).PolyBounded (Polynomial.C 2) := fun κ C => by
  rw [Polynomial.eval_C]
  let netQ := RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n)
  let netR := RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n))
  let outT := MultiHComNetR × MultiHComSimState n
  have hq (x : netQ) {b : ℕ} {k : netR → ProbOracleComp (netSpec netQ netR) outT}
      (hk : ∀ r, OracleComp.IsQueryBounded (k r) b) :
      OracleComp.IsQueryBounded (queryNet (NetR := netR) x >>= k) (1 + b) :=
    (OracleComp.IsCostBounded.query (spec := probOracleSpec _) (cost := fun _ => 1)
      (Sum.inr x)).bind hk
  have hs {k : Bool → ProbOracleComp (netSpec netQ netR) outT}
      (hk : ∀ b, OracleComp.IsQueryBounded (k b) 0) :
      OracleComp.IsQueryBounded (ProbOracleComp.sample unifBool >>= k) 2 :=
    ((Machine.isQueryBounded_sample unifBool_isQueryBounded).bind hk).mono (by omega)
  refine ⟨.pure _ 2, fun q s => ?_⟩
  rcases q with ⟨_, _⟩ | (q | ⟨_, _⟩)
  · exact .pure _ 2
  · dsimp only [multiHComSim, StateT.run]
    refine (OracleComp.IsCostBounded.bind (n := 2) (m := 0) ?_ fun _ => .pure _ 0).mono (by omega)
    cases q with
    | commitData _ _ =>
      dsimp only
      split_ifs <;> first | exact .pure _ 2 |
        exact (hq _ (b := 0) fun _ => by split_ifs <;> exact .pure _ 0).mono (by omega)
    | commitMask _ | ackMask _ =>
      dsimp only
      split_ifs <;> exact .pure _ 2
    | sampleChallenge _ _ =>
      dsimp only
      split_ifs <;> first | exact .pure _ 2 | exact hs fun _ => .pure _ 0
    | respondCheck ck _ =>
      dsimp only
      split_ifs <;> try exact .pure _ 2
      all_goals cases s.pub.challenge ck <;>
        first | exact .pure _ 2 | exact hs fun _ => .pure _ 0
    | verifyCheck vk =>
      dsimp only
      split_ifs <;> try exact .pure _ 2
      all_goals cases s.pub.challenge vk.check <;> cases s.pub.response vk.check <;> dsimp only <;>
        (try split_ifs) <;> exact .pure _ 2
    | deliverCommit _ _ _ =>
      dsimp only
      split_ifs <;> first | exact .pure _ 2 |
        exact (hq _ (b := 0) fun _ => .pure _ 0).mono (by omega) |
        exact hq _ (b := 1) fun _ => hq _ (b := 0) fun _ => .pure _ 0
    | execOpen _ _ =>
      dsimp only
      split_ifs
      · refine (hq _ (b := 0) fun r => ?_).mono (by omega)
        rcases r with _ | (_ | (_ | _)) <;> dsimp only <;>
          first | exact .pure _ 0 | (split_ifs <;> exact .pure _ 0)
      · exact .pure _ 2
    | deliverOpen _ _ _ =>
      dsimp only
      split_ifs with hne <;> try exact .pure _ 2
      all_goals cases extractPairOpened _ (pairSubQueryReply s.hm _ _ hne _) <;>
        first | exact .pure _ 2 | exact (hq _ (b := 0) fun _ => .pure _ 0).mono (by omega) |
          exact hq _ (b := 1) fun _ => hq _ (b := 0) fun _ => .pure _ 0
    | abort _ => exact (hq _ (b := 0) fun _ => .pure _ 0).mono (by omega)
  · exact .pure _ 2

private theorem multiHComInv_init {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) :
    MultiHComInv κ c C
      { hm := fun _ => HCom2State.init ((n * (κ + 1) + 1) * c) }
      (MultiHComState.init n c) where
  capF _ := rfl
  capHm _ _ := rfl
  hmCorruptOpen _ _ _ _ _ h := by cases h
  hmComDel _ _ _ h := by cases h
  hmOpenDel _ _ _ h := by cases h
  idealOpen _ _ _ h := by cases h
  idealComDel _ _ _ h := by cases h
  idealOpenDel _ _ _ h := by cases h
  abortedSync _ := rfl
  comDelSync _ _ _ _ := rfl
  openDelSync _ _ _ _ := rfl
  dataCom _ _ _ h := by cases h
  maskCom _ _ h := by cases h
  respHon _ _ _ h := by cases h
  openSent _ _ _ h := by cases h
  honBits _ _ _ _ := by simp [HCom2State.init, realBits]
  honOpened _ _ _ _ _ h := by cases h
  ackMaskInv _ _ _ h := by cases h
  verCheckInv _ _ _ h := by cases h
  chalAck _ h := by cases h
  corruptBitWitness _ _ _ _ h := by cases h
  corruptComMatch _ _ _ _ _ h := by cases h
  noBadEquiv _ _ _ _ heq := by
    rcases heq with ⟨_, _, _, _, _, _, _, _, hb, _, _⟩
    cases hb

private theorem multiHComTotalBudget_init_le {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) :
    multiHComTotalBudget κ c C
        ({ hm := fun _ => HCom2State.init ((n * (κ + 1) + 1) * c) }, MultiHComState.init n c) ≤
      if (Finset.univ \ C).card ≤ 1 then 0
      else ((C.card * c : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (κ + 1))⁻¹ := by
  dsimp only [multiHComTotalBudget]
  split_ifs
  · exact le_rfl
  · have hslot : ∀ sender ∈ C, ∀ id ∈ Finset.range c,
        slotBudget κ C { hm := fun _ => HCom2State.init ((n * (κ + 1) + 1) * c) } sender id ≤
          ((2 : ℝ≥0∞) ^ (κ + 1))⁻¹ := fun sender _ id _ => by
      dsimp only [slotBudget]
      have hne : ¬ equivocating κ C (fun _ => HCom2State.init ((n * (κ + 1) + 1) * c)) sender id :=
        fun ⟨_, _, _, _, _, _, _, _, hb, _, _⟩ => by cases hb
      simp only [hne, ↓reduceIte]
      split_ifs
      · rw [ENNReal.inv_pow]
      · exact zero_le
    calc
      ∑ sender ∈ C, ∑ id ∈ Finset.range c,
          slotBudget κ C { hm := fun _ => HCom2State.init ((n * (κ + 1) + 1) * c) } sender id
        ≤ ∑ _sender ∈ C, ∑ _id ∈ Finset.range c, ((2 : ℝ≥0∞) ^ (κ + 1))⁻¹ :=
          Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun id hid => hslot s hs id hid
      _ = ((C.card * c : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (κ + 1))⁻¹ := by
        simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

private theorem mkRealMultiHCom_init {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (ω : MaskCoins n κ (cap κ)) :
    let s₀ : MultiHComSimState n := { hm := fun _ => HCom2State.init (multiHComPairCap n cap κ) }
    mkRealMultiHCom κ (cap κ) C ω (s₀, MultiHComState.init n (cap κ)) =
      ({}, fun _ => HCom2State.init (multiHComPairCap n cap κ)) := by
  intro s₀
  refine Prod.ext (MultiHComHybridState.ext (funext fun i => ?_) rfl) (funext fun e => ?_)
  · dsimp only [mkRealMultiHCom, mkRealParty]
    split_ifs
    · rfl
    · refine MultiHComPartyState.ext rfl rfl rfl rfl
        (funext fun ⟨id, k, t⟩ => by simp [realMaskBit, s₀]) rfl rfl
        (funext fun ⟨s, ids⟩ => by simp [MultiHComState.init]) rfl
  · refine congrArg HCom2State.mk (funext fun role => ?_)
    dsimp only [mkRealMultiHCom, mkRealHm, mkRealBank]
    split_ifs
    · rfl
    · exact HComState.ext rfl (funext fun _ => by simp [realBits, s₀]) rfl rfl rfl rfl

private theorem eval_idealInit_eq {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    (execMachine (fMultiHCom n cap).toProtocol (multiHComSim n cap) κ C).init.eval =
      PMF.pure ({ hm := fun _ => HCom2State.init (multiHComPairCap n cap κ) },
        MultiHComState.init n (cap κ)) := by
  uc_norm! [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    IdealFunctionality.toProtocol, fMultiHCom, multiHComSim]

private theorem eval_realInit_eq {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    (corruptRouter C (multiHComProtocol n cap κ C)).init.eval =
      PMF.pure (({} : MultiHComHybridState n),
        fun _ => HCom2State.init (multiHComPairCap n cap κ)) := by
  change ((hetSessionRouter C (fun e => multiHComPairSubs n cap e κ C)).init >>= fun sP =>
    (pkgMultiHybridWrap (multiReplyPkg (pairCount n) HComOutput (Option HComOutput)).inj
      (multiHComHybrid n cap κ C)).init >>= fun sA => pure (sA, sP)).eval = _
  have hsub : (hetSessionRouter C (fun e => multiHComPairSubs n cap e κ C)).init.eval =
      PMF.pure (fun _ => HCom2State.init (multiHComPairCap n cap κ)) := by
    change ProbComp.eval (OracleComp.pi fun _ : Fin (pairCount n) =>
      (pure (HCom2State.init (multiHComPairCap n cap κ)) : ProbComp HCom2State)) = _
    rw [ProbComp.eval_pi_pure]
  uc_norm! [ProbComp.eval_bind, hsub, pkgMultiHybridWrap, multiHComHybrid]

private theorem multiHComKernel_init {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    (corruptRouter C (multiHComProtocol n cap κ C)).init.eval =
      (execMachine (fMultiHCom n cap).toProtocol (multiHComSim n cap) κ C).init.eval.bind
        (multiHComKernel κ (cap κ) C) := by
  uc_norm! [eval_realInit_eq, eval_idealInit_eq, multiHComKernel]
  rw [← PMF.map_const (PMF.uniformOfFintype (MaskCoins n κ (cap κ)))]
  exact congrArg (PMF.map · _) (funext fun ω => (mkRealMultiHCom_init cap κ C ω).symm)

/-- Statistical closeness of `multiHComProtocol n cap` against `(fMultiHCom n cap, multiHComSim)`
for arbitrary `C`, `Z`, `κ`, `z` under `dummyAdversary`. -/
theorem closeTo_exec_multiHCom_dummy {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComRealQ n) (MultiHComRealR n))
    (κ : ℕ) (z : List Bool) :
    CloseTo
      (exec (multiHComProtocol n cap) (dummyAdversary n _ _) C Z κ z).eval
      (exec (fMultiHCom n cap).toProtocol (multiHComSim n cap) C Z κ z).eval
      (multiHComErr n cap C κ) := by
  rw [exec_dummyAdversary]
  refine Machine.closeTo_eval_run_of_kernel
    (corruptRouter C (multiHComProtocol n cap κ C))
    (execMachine (fMultiHCom n cap).toProtocol (multiHComSim n cap) κ C)
    (fun st => MultiHComInv κ (cap κ) C st.1 st.2)
    (multiHComKernel κ (cap κ) C)
    (multiHComTotalBudget κ (cap κ) C)
    ((multiHComErr n cap C κ : ℝ≥0) : ℝ≥0∞)
    (Z κ z)
    (multiHComKernel_init cap κ C) ?_ fun q st k₁ k₂ hInv hk =>
      closeTo_step_multiHCom cap κ C q st hInv k₁ k₂ hk
  intro st hst
  rw [eval_idealInit_eq] at hst
  obtain rfl := (_root_.PMF.mem_support_pure_iff _ _).mp hst
  exact ⟨multiHComInv_init κ (cap κ) C,
    (coe_multiHComErr n cap C κ).symm ▸ multiHComTotalBudget_init_le κ (cap κ) C⟩

/-- Exact `0`-error execution equality whenever `multiHComErr n cap C κ = 0`. -/
theorem eval_exec_multiHCom_dummy_eq_of_err_zero {n : ℕ} (cap : ℕ → ℕ) {C : Finset (Fin n)}
    {κ : ℕ} (herr : multiHComErr n cap C κ = 0)
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComRealQ n) (MultiHComRealR n))
    (z : List Bool) :
    (exec (multiHComProtocol n cap) (dummyAdversary n _ _) C Z κ z).eval =
      (exec (fMultiHCom n cap).toProtocol (multiHComSim n cap) C Z κ z).eval := by
  have hclose := closeTo_exec_multiHCom_dummy cap C Z κ z
  rw [herr, ENNReal.coe_zero] at hclose
  have h1 := hclose {true}
  have h2 := hclose.symm {true}
  simp only [PMF.toOuterMeasure_apply_singleton, add_zero] at h1 h2
  exact Probability.PMF.ext_bool (le_antisymm h1 h2)

/-- Exact `0`-error execution equality when no party is corrupted (`C = ∅`). -/
theorem eval_exec_multiHCom_dummy_eq_of_empty {n : ℕ} (cap : ℕ → ℕ)
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComRealQ n) (MultiHComRealR n))
    (κ : ℕ) (z : List Bool) :
    (exec (multiHComProtocol n cap) (dummyAdversary n _ _) ∅ Z κ z).eval =
      (exec (fMultiHCom n cap).toProtocol (multiHComSim n cap) ∅ Z κ z).eval :=
  eval_exec_multiHCom_dummy_eq_of_err_zero cap (multiHComErr_empty n cap κ) Z z

/-- Exact `0`-error execution equality for `n ≤ 2` parties and every corruption set `C`. -/
theorem eval_exec_multiHCom_dummy_eq_of_le_two {n : ℕ} (hn : n ≤ 2) (cap : ℕ → ℕ)
    (C : Finset (Fin n))
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComRealQ n) (MultiHComRealR n))
    (κ : ℕ) (z : List Bool) :
    (exec (multiHComProtocol n cap) (dummyAdversary n _ _) C Z κ z).eval =
      (exec (fMultiHCom n cap).toProtocol (multiHComSim n cap) C Z κ z).eval :=
  eval_exec_multiHCom_dummy_eq_of_err_zero cap (multiHComErr_of_le_two hn cap C κ) Z z

/-- Concrete dummy-adversary distinguishing advantage bound `≤ multiHComErr n cap C κ`. -/
theorem advantage_multiHCom_dummy_le {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComRealQ n) (MultiHComRealR n))
    (κ : ℕ) (z : List Bool) :
    advantage (multiHComProtocol n cap) (fMultiHCom n cap).toProtocol
      (dummyAdversary n _ _) (multiHComSim n cap) C Z κ z ≤ multiHComErr n cap C κ :=
  Game.closeTo_iff_advantage_le.mp (closeTo_exec_multiHCom_dummy cap C Z κ z)

/-- Concrete dummy-adversary UC emulation of `fMultiHCom n cap` by `multiHComProtocol n cap`
for an arbitrary capacity schedule `cap : ℕ → ℕ`. -/
theorem emulatesDummyWithin_multiHCom (n : ℕ) (cap : ℕ → ℕ) :
    EmulatesDummyWithin (multiHComProtocol n cap) (fMultiHCom n cap).toProtocol (Polynomial.C 2)
      (fun _ κ => ((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  ⟨multiHComSim n cap, multiHComSim_polyBounded n cap, fun C Z _ _ κ z =>
    (advantage_multiHCom_dummy_le cap C Z κ z).trans (multiHComErr_le_global n cap C κ)⟩

/-- Concrete statistical UC realization of `fMultiHCom n cap` by `multiHComProtocol n cap` with
straight-line simulator overhead `compSimPoly (Polynomial.C 2)` for arbitrary `cap : ℕ → ℕ`. -/
theorem realizesWithin_multiHCom (n : ℕ) (cap : ℕ → ℕ) :
    RealizesWithin (multiHComProtocol n cap) (fMultiHCom n cap) (compSimPoly (Polynomial.C 2))
      (fun _ _ κ => ((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  (emulatesDummyWithin_multiHCom n cap).emulatesWithin

/-- Asymptotic statistical UC realization `Realizes (multiHComProtocol n cap) (fMultiHCom n cap)`
for every polynomially bounded capacity schedule `cap : ℕ → ℕ`. -/
theorem realizes_multiHCom {n : ℕ} {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap) :
    Realizes (multiHComProtocol n cap) (fMultiHCom n cap) := by
  refine (realizesWithin_multiHCom n cap).emulates fun _ _ => ?_
  have hpb : PolynomiallyBounded (fun κ => n * cap κ) := by fun_prop
  simpa only [pow_succ, inv_pow, ← mul_assoc] using
    Crypto.Negligible.mul_const hpb.negligible_mul_inv_two_pow (2 : ℝ≥0)⁻¹

/-- Composition step instantiating every pairwise `fHCom2 (multiHComPairCap n cap)` session in
`multiHComHybrid n cap` with any budgeted two-party protocol `π` realizing `fHCom2`. -/
theorem realizes_multiHCom_of_hCom2 {n : ℕ} {NQ NR : Type} {cap : ℕ → ℕ}
    (hcap : PolynomiallyBounded cap) (π : Protocol 2 HComInput HComOutput NQ NR)
    {pπ : Polynomial ℕ} (hπ : π.PolyBounded pπ)
    (hReal : Realizes π (fHCom2 (multiHComPairCap n cap))) :
    Realizes
      (composeFamily (multiHComHybrid n cap) fun e =>
        π.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e))
      (fMultiHCom n cap) :=
  Emulates.trans
    (Emulates.composeFamily (multiHComHybrid_polyBounded n cap)
      (fun e => hπ.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e))
      (multiHComPairSubs_polyBounded n cap)
      fun e => by
        simpa only [Realizes, multiHComPairSubs, IdealFunctionality.toProtocol_embedPair] using
          hReal.embedPair (pair0_ne_pair1 e))
    (realizes_multiHCom hcap)

/-! ### Honest-run completeness environment and proof -/

/-- Honest-execution completeness environment for `multiHComProtocol n cap`: at `C = ∅`, party
`sender` commits two distinct slots `(id₀, b₀)` and `(id₁, b₁)`, the adversary drives all
`(κ + 1)`-round pairwise consistency checks and commitment deliveries, `sender` linearly opens
`[id₀, id₁]`, and receiver `r ≠ sender` verifies both commitments and the XOR opening
`b₀ ^^ b₁`. -/
@[expose] def honestMultiHComEnv (n : ℕ) (sender r : Fin n) (id₀ id₁ : ℕ) (b₀ b₁ : Bool) :
    Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComRealQ n) (MultiHComRealR n) :=
  let qP (i : Fin n) (x : MultiHComInput n) :=
    queryParty (n := n) (In := MultiHComInput n) (Out := MultiHComOutput n)
      (AdvQ := MultiHComRealQ n) (AdvR := MultiHComRealR n) i x
  let qA (q : MultiHComRealQ n) :=
    queryAdv (n := n) (In := MultiHComInput n) (Out := MultiHComOutput n)
      (AdvQ := MultiHComRealQ n) (AdvR := MultiHComRealR n) q
  let deliverSub (cmd : HComBackdoor) :=
    (List.finRange n).forM fun j =>
      if h : j ≠ sender then
        qA (.inr (.sub (findPair sender j h.symm) (.inr ⟨pairRoleOf sender j, cmd⟩))) >>=
          fun _ => pure ()
      else pure ()
  let runChecks (κ id : ℕ) :=
    (List.finRange n).forM fun k =>
      if k ≠ sender then
        (List.range (κ + 1)).forM fun t => do
          let ck : CheckKey n := ⟨sender, id, k, t⟩
          let _ ← qA (.inr (.outer (.commitMask ck)))
          deliverSub (.deliverCommit (multiHComMaskSlot κ id k t))
          (List.finRange n).forM fun j =>
            qA (.inr (.outer (.ackMask ⟨j, ck⟩))) >>= fun _ => pure ()
          let rCh ← qA (.inr (.outer (.sampleChallenge ck false)))
          let ch := match rCh with | .inr (.inl (.pubBit (some b))) => b | _ => false
          let _ ← qA (.inr (.outer (.respondCheck ck false)))
          deliverSub (.deliverOpen (multiHComCheckIds κ id k t ch))
          (List.finRange n).forM fun j =>
            qA (.inr (.outer (.verifyCheck ⟨j, ck⟩))) >>= fun _ => pure ()
      else pure ()
  fun κ _ => do
    let _ ← qP sender (.commit id₀ b₀)
    let _ ← qP sender (.commit id₁ b₁)
    let _ ← qA (.inr (.outer (.commitData sender id₀)))
    deliverSub (.deliverCommit (multiHComDataSlot n κ id₀))
    let _ ← qA (.inr (.outer (.commitData sender id₁)))
    deliverSub (.deliverCommit (multiHComDataSlot n κ id₁))
    runChecks κ id₀
    runChecks κ id₁
    let _ ← qA (.inr (.outer (.deliverCommit r sender id₀)))
    let _ ← qA (.inr (.outer (.deliverCommit r sender id₁)))
    let out0 ← qP r (.queryCommit sender id₀)
    let out1 ← qP r (.queryCommit sender id₁)
    let _ ← qP sender (.openLin [id₀, id₁])
    let _ ← qA (.inr (.outer (.execOpen sender [id₀, id₁])))
    deliverSub (.deliverOpen [multiHComDataSlot n κ id₀, multiHComDataSlot n κ id₁])
    let _ ← qA (.inr (.outer (.deliverOpen r sender [id₀, id₁])))
    let outOpen ← qP r (.queryOpen sender [id₀, id₁])
    return decide (out0 = some (.committed sender id₀) ∧
      out1 = some (.committed sender id₁) ∧
      outOpen = some (.openedLin sender [id₀, id₁] (b₀ ^^ b₁)))

private abbrev MultiHComExecSpec (n : ℕ) :=
  execSpec n (MultiHComInput n) (MultiHComOutput n) (MultiHComRealQ n) (MultiHComRealR n)

private noncomputable abbrev idealRun {n : ℕ} {α : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (prog : ProbOracleComp (MultiHComExecSpec n) α)
    (s : MultiHComSimState n) (sF : MultiHComState n) : PMF α :=
  (Machine.closeEval
    ((execMachine (fMultiHCom n cap).toProtocol (multiHComSim n cap) κ ∅).runFrom
      prog (s, sF))).map Prod.fst

private theorem idealRun_bind {n : ℕ} {α : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (q : (Fin n × MultiHComInput n) ⊕ MultiHComRealQ n)
    (cont : MultiHComExecSpec n q → ProbOracleComp (MultiHComExecSpec n) α)
    (s : MultiHComSimState n) (sF : MultiHComState n) :
    idealRun cap κ (ProbOracleComp.query q >>= cont) s sF =
      (Machine.closeEval
        (((execMachine (fMultiHCom n cap).toProtocol (multiHComSim n cap) κ ∅).handle q).run
          (s, sF))).bind fun y => idealRun cap κ (cont y.1) y.2.1 y.2.2 := by
  uc_norm! [idealRun, Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]

private theorem idealRun_party {n : ℕ} {α : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (i : Fin n) (x : MultiHComInput n)
    (cont : Option (MultiHComOutput n) → ProbOracleComp (MultiHComExecSpec n) α)
    (s : MultiHComSimState n) (sF : MultiHComState n) :
    let res := sF.stepInput i x
    idealRun cap κ
        (queryParty (AdvQ := MultiHComRealQ n) (AdvR := MultiHComRealR n) i x >>= cont) s sF =
      idealRun cap κ (cont res.1) s res.2 := by
  uc_norm! [queryParty, idealRun_bind, closeEval_multiHComIdeal_party, Finset.notMem_empty,
    ↓reduceIte]

private theorem idealRun_subBack {n : ℕ} {α : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (e : Fin (pairCount n)) (bq : HCom2Backdoor)
    (cont : MultiHComRealR n → ProbOracleComp (MultiHComExecSpec n) α)
    (s : MultiHComSimState n) (sF : MultiHComState n) :
    let res := (s.hm e).stepBackdoor bq
    idealRun cap κ
        (queryAdv (In := MultiHComInput n) (Out := MultiHComOutput n)
          (.inr (.sub e (.inr bq))) >>= cont) s sF =
      idealRun cap κ (cont (.inr (.inr (.inr res.1))))
        { s with hm := Function.update s.hm e res.2 } sF := by
  uc_norm! [queryAdv, idealRun_bind, closeEval_multiHComIdeal_subNet, stepPairSubRouted]

private theorem idealRun_outer_pure {n : ℕ} {α : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (nq : MultiHComNetQ n) (cont : MultiHComRealR n → ProbOracleComp (MultiHComExecSpec n) α)
    {s s' : MultiHComSimState n} {sF sF' : MultiHComState n} {r : MultiHComNetR}
    (hq : multiHComIdealNetStep κ (cap κ) ∅ nq s sF = PMF.pure (r, (s', sF'))) :
    idealRun cap κ
        (queryAdv (In := MultiHComInput n) (Out := MultiHComOutput n)
          (.inr (.outer nq)) >>= cont) s sF =
      idealRun cap κ (cont (.inr (.inl r))) s' sF' := by
  uc_norm! [queryAdv, idealRun_bind, closeEval_multiHComIdeal_net, hq]

private theorem idealRun_outer_map_pure {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (nq : MultiHComNetQ n) (cont : MultiHComRealR n → ProbOracleComp (MultiHComExecSpec n) Bool)
    {s : MultiHComSimState n} {sF : MultiHComState n}
    {μ : PMF Bool} {f : Bool → MultiHComNetR × MultiHComIdealState n}
    (hq : multiHComIdealNetStep κ (cap κ) ∅ nq s sF = μ.map f)
    (hk : ∀ b, idealRun cap κ (cont (.inr (.inl (f b).1))) (f b).2.1 (f b).2.2 = PMF.pure true) :
    idealRun cap κ
        (queryAdv (In := MultiHComInput n) (Out := MultiHComOutput n)
          (.inr (.outer nq)) >>= cont) s sF = PMF.pure true := by
  uc_norm! [queryAdv, idealRun_bind, closeEval_multiHComIdeal_net, hq]
  exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun b _ => hk b

private theorem idealRun_forM {n : ℕ} {α : Type*} (cap : ℕ → ℕ) (κ : ℕ) (sF : MultiHComState n)
    (R : MultiHComSimState n → MultiHComSimState n → Prop)
    (hrefl : ∀ s, R s s) (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (F : List α → MultiHComSimState n → Prop) (P : α → MultiHComSimState n → Prop)
    (hmono : ∀ {a s s'}, R s s' → P a s → P a s')
    (body : α → ProbOracleComp (MultiHComExecSpec n) Unit)
    (hstep : ∀ a xs s, F (a :: xs) s →
      ∀ cont, (∀ s', R s s' → F xs s' → P a s' →
          idealRun cap κ (cont ()) s' sF = PMF.pure true) →
        idealRun cap κ (body a >>= cont) s sF = PMF.pure true)
    (cont : Unit → ProbOracleComp (MultiHComExecSpec n) Bool) :
    ∀ xs s, F xs s →
      (∀ s', R s s' → F [] s' → (∀ a ∈ xs, P a s') →
        idealRun cap κ (cont ()) s' sF = PMF.pure true) →
      idealRun cap κ (xs.forM body >>= cont) s sF = PMF.pure true
  | [], s, hF, hcont => by
    dsimp only [List.forM]
    rw [pure_bind]
    exact hcont s (hrefl s) hF fun _ h => by cases h
  | a :: xs, s, hF, hcont => by
    dsimp only [List.forM]
    rw [bind_assoc]
    exact hstep a xs s hF _ fun s₁ hR₁ hF₁ hPa =>
      idealRun_forM cap κ sF R hrefl htrans F P hmono body hstep cont xs s₁ hF₁
        fun s' hR₂ hF' hPxs => hcont s' (htrans hR₁ hR₂) hF' fun x hx =>
          (List.mem_cons.mp hx).elim (fun h => h ▸ hmono hR₂ hPa) (hPxs x)

private theorem pairSubQueryReply_queryCommit_eq {n : ℕ} (hm : MultiHComSubState n)
    {j sender : Fin n} (hne : j ≠ sender) (slot : ℕ)
    (hdel : ((hm (findPair sender j hne.symm)).bank (pairRoleOf sender j)).comDelivered slot =
      true) :
    pairSubQueryReply hm j sender hne (.queryCommit slot) = some (.committed slot) := by
  dsimp only [pairSubQueryReply, HCom2State.stepInput, HComState.stepReceiver]
  rw [findPair_comm hne.symm, ← pairRoleOf_comm hne, hdel]
  rfl

private theorem pairSubQueryReply_queryOpen_eq_some {n : ℕ} (hm : MultiHComSubState n)
    {j sender : Fin n} (hne : j ≠ sender) (ids : List ℕ) {z : Bool}
    (hop : ((hm (findPair sender j hne.symm)).bank (pairRoleOf sender j)).opened ids = some z)
    (hdel : ((hm (findPair sender j hne.symm)).bank (pairRoleOf sender j)).openDelivered ids =
      true) :
    pairSubQueryReply hm j sender hne (.queryOpen ids) = some (.openedLin ids z) := by
  dsimp only [pairSubQueryReply, HCom2State.stepInput, HComState.stepReceiver]
  rw [findPair_comm hne.symm, ← pairRoleOf_comm hne, hdel, hop]
  rfl

private theorem applySenderCommit_bank {n : ℕ} {κ c : ℕ} {sender : Fin n}
    {s : MultiHComSimState n} {e : Fin (pairCount n)} {role : Fin 2} {slot : ℕ}
    (he : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender)
    (hcap : ((s.hm e).bank role).cap = (n * (κ + 1) + 1) * c)
    (hab : ((s.hm e).bank role).aborted = false)
    (hsl : slot < (n * (κ + 1) + 1) * c)
    (hnone : ((s.hm e).bank role).bits slot = none) :
    ((applySenderAllPeers sender (.commit slot false) s.hm e).bank role) =
      { (s.hm e).bank role with
        bits := Function.update ((s.hm e).bank role).bits slot (some false) } := by
  rw [applySenderAllPeers_bank_of_eq sender _ s.hm e role he]
  simp [HComState.stepSender, hcap, hab, hsl, hnone]

/-- Transition relation for simulator steps that only deliver pairwise commitments/openings or set
public `pubAckMask` / `pubVer` flags. -/
private structure QuietStep {n : ℕ} (s s' : MultiHComSimState n) : Prop where
  dataCom : s'.dataCommitted = s.dataCommitted
  maskCom : s'.maskCommitted = s.maskCommitted
  openSent : s'.openSent = s.openSent
  comDel : s'.comDelivered = s.comDelivered
  openDel : s'.openDelivered = s.openDelivered
  aborted : s'.aborted = s.aborted
  chal : s'.pub.challenge = s.pub.challenge
  resp : s'.pub.response = s.pub.response
  ack : ∀ vk, s.pub.pubAckMask vk = true → s'.pub.pubAckMask vk = true
  ver : ∀ vk, s.pub.pubVer vk = true → s'.pub.pubVer vk = true
  cap : ∀ e role, ((s'.hm e).bank role).cap = ((s.hm e).bank role).cap
  bits : ∀ e role, ((s'.hm e).bank role).bits = ((s.hm e).bank role).bits
  opened : ∀ e role, ((s'.hm e).bank role).opened = ((s.hm e).bank role).opened
  hmAborted : ∀ e role, ((s'.hm e).bank role).aborted = ((s.hm e).bank role).aborted
  hmComDel : ∀ e role sl, ((s.hm e).bank role).comDelivered sl = true →
    ((s'.hm e).bank role).comDelivered sl = true
  hmOpenDel : ∀ e role ids, ((s.hm e).bank role).openDelivered ids = true →
    ((s'.hm e).bank role).openDelivered ids = true

private theorem QuietStep.refl {n : ℕ} (s : MultiHComSimState n) : QuietStep s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ h => h, fun _ _ _ h => h⟩

private theorem QuietStep.trans {n : ℕ} {a b c : MultiHComSimState n}
    (h₁ : QuietStep a b) (h₂ : QuietStep b c) : QuietStep a c :=
  ⟨h₂.dataCom.trans h₁.dataCom, h₂.maskCom.trans h₁.maskCom, h₂.openSent.trans h₁.openSent,
    h₂.comDel.trans h₁.comDel, h₂.openDel.trans h₁.openDel, h₂.aborted.trans h₁.aborted,
    h₂.chal.trans h₁.chal, h₂.resp.trans h₁.resp,
    fun vk h => h₂.ack vk (h₁.ack vk h), fun vk h => h₂.ver vk (h₁.ver vk h),
    fun e r => (h₂.cap e r).trans (h₁.cap e r), fun e r => (h₂.bits e r).trans (h₁.bits e r),
    fun e r => (h₂.opened e r).trans (h₁.opened e r),
    fun e r => (h₂.hmAborted e r).trans (h₁.hmAborted e r),
    fun e r sl h => h₂.hmComDel e r sl (h₁.hmComDel e r sl h),
    fun e r ids h => h₂.hmOpenDel e r ids (h₁.hmOpenDel e r ids h)⟩

private theorem quietStep_of_hm {n : ℕ} (s : MultiHComSimState n) (e0 : Fin (pairCount n))
    (r0 : Fin 2) (st' : HCom2State) (bk' : HComState)
    (hupd : ∀ e role, ((Function.update s.hm e0 st' e).bank role) =
      if e = e0 ∧ role = r0 then bk' else (s.hm e).bank role)
    (hcap : bk'.cap = ((s.hm e0).bank r0).cap) (hbits : bk'.bits = ((s.hm e0).bank r0).bits)
    (hop : bk'.opened = ((s.hm e0).bank r0).opened)
    (hab : bk'.aborted = ((s.hm e0).bank r0).aborted)
    (hcd : ∀ sl, ((s.hm e0).bank r0).comDelivered sl = true → bk'.comDelivered sl = true)
    (hod : ∀ ids, ((s.hm e0).bank r0).openDelivered ids = true → bk'.openDelivered ids = true) :
    QuietStep s { s with hm := Function.update s.hm e0 st' } := by
  have heq : ∀ {α : Type} (f : HComState → α), f bk' = f ((s.hm e0).bank r0) →
      ∀ e r, f ((Function.update s.hm e0 st' e).bank r) = f ((s.hm e).bank r) :=
    fun {_} f hf e r => by
    rw [hupd]
    split_ifs with h
    · exact h.1 ▸ h.2 ▸ hf
    · rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h,
    heq HComState.cap hcap, heq HComState.bits hbits, heq HComState.opened hop,
    heq HComState.aborted hab, fun e r sl h => ?_, fun e r ids h => ?_⟩
  · rw [hupd]
    split_ifs with hc
    · exact hcd sl (hc.1 ▸ hc.2 ▸ h)
    · exact h
  · rw [hupd]
    split_ifs with hc
    · exact hod ids (hc.1 ▸ hc.2 ▸ h)
    · exact h

private theorem quietStep_deliverCommit {n : ℕ} (s : MultiHComSimState n)
    (e0 : Fin (pairCount n)) (r0 : Fin 2) (slot : ℕ)
    (hab : ((s.hm e0).bank r0).aborted = false)
    (hbit : (((s.hm e0).bank r0).bits slot).isSome = true) :
    QuietStep s { s with
      hm := Function.update s.hm e0 ((s.hm e0).stepBackdoor ⟨r0, .deliverCommit slot⟩).2 } := by
  refine quietStep_of_hm s e0 r0 _
    { (s.hm e0).bank r0 with
      comDelivered := Function.update ((s.hm e0).bank r0).comDelivered slot true }
    (fun e r => ?_) rfl rfl rfl rfl
    (fun sl h => by by_cases hsl : sl = slot <;> simp [hsl, h]) fun _ h => h
  by_cases he : e = e0
  · subst he
    by_cases hr : r = r0 <;>
      simp [HCom2State.stepBackdoor, HComState.stepBackdoor, hab, hbit, hr]
  · simp [he]

private theorem quietStep_deliverOpen {n : ℕ} (s : MultiHComSimState n)
    (e0 : Fin (pairCount n)) (r0 : Fin 2) (ids : List ℕ)
    (hab : ((s.hm e0).bank r0).aborted = false)
    (hop : (((s.hm e0).bank r0).opened ids).isSome = true) :
    QuietStep s { s with
      hm := Function.update s.hm e0 ((s.hm e0).stepBackdoor ⟨r0, .deliverOpen ids⟩).2 } := by
  refine quietStep_of_hm s e0 r0 _
    { (s.hm e0).bank r0 with
      openDelivered := Function.update ((s.hm e0).bank r0).openDelivered ids true }
    (fun e r => ?_) rfl rfl rfl rfl (fun _ h => h)
    fun ids' h => by by_cases hi : ids' = ids <;> simp [hi, h]
  by_cases he : e = e0
  · subst he
    by_cases hr : r = r0 <;>
      simp [HCom2State.stepBackdoor, HComState.stepBackdoor, hab, hop, hr]
  · simp [he]

private theorem idealRun_deliverSub {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (sender : Fin n) (cmd : HComBackdoor) (s : MultiHComSimState n) (sF : MultiHComState n)
    (P : HComState → Prop)
    (hmono : ∀ {a b : MultiHComSimState n} {e : Fin (pairCount n)} {r : Fin 2},
      QuietStep a b → P ((a.hm e).bank r) → P ((b.hm e).bank r))
    (hstep : ∀ s₁ e r, QuietStep s s₁ →
      pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) r = sender →
      let s₂ := { s₁ with hm := Function.update s₁.hm e ((s₁.hm e).stepBackdoor ⟨r, cmd⟩).2 }
      QuietStep s₁ s₂ ∧ P ((s₂.hm e).bank r))
    (cont : Unit → ProbOracleComp (MultiHComExecSpec n) Bool)
    (hcont : ∀ s', QuietStep s s' →
      (∀ j : Fin n, ∀ h : j ≠ sender,
        P ((s'.hm (findPair sender j h.symm)).bank (pairRoleOf sender j))) →
      idealRun cap κ (cont ()) s' sF = PMF.pure true) :
    idealRun cap κ
        (((List.finRange n).forM fun j =>
          if h : j ≠ sender then
            queryAdv (In := MultiHComInput n) (Out := MultiHComOutput n)
              (.inr (.sub (findPair sender j h.symm)
                (.inr ⟨pairRoleOf sender j, cmd⟩))) >>= fun _ => pure ()
          else pure ()) >>= cont) s sF = PMF.pure true := by
  refine idealRun_forM cap κ sF QuietStep QuietStep.refl QuietStep.trans
    (fun _ s₁ => QuietStep s s₁)
    (fun j s₁ => ∀ h : j ≠ sender,
      P ((s₁.hm (findPair sender j h.symm)).bank (pairRoleOf sender j)))
    (fun hR hP h => hmono hR (hP h)) _ (fun j _ s₁ hq c hc => ?_) cont (List.finRange n) s
    (QuietStep.refl s) fun s' hq _ hP => hcont s' hq fun j => hP j (List.mem_finRange j)
  by_cases hjs : j ≠ sender
  · simp only [dite_eq_left hjs, bind_assoc, idealRun_subBack, pure_bind]
    obtain ⟨hq12, hP⟩ := hstep s₁ _ _ hq (pairEmb_findPair_self hjs.symm)
    exact hc _ hq12 (hq.trans hq12) fun _ => hP
  · simp only [dite_eq_right hjs, pure_bind]
    exact hc s₁ (QuietStep.refl s₁) hq fun h => absurd h hjs

private theorem idealRun_deliverSub_commit {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (sender : Fin n) (slot : ℕ) (s : MultiHComSimState n) (sF : MultiHComState n)
    (hpre : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender →
      ((s.hm e).bank role).aborted = false ∧ (((s.hm e).bank role).bits slot).isSome = true)
    (cont : Unit → ProbOracleComp (MultiHComExecSpec n) Bool)
    (hcont : ∀ s', QuietStep s s' →
      (∀ j : Fin n, ∀ h : j ≠ sender,
        ((s'.hm (findPair sender j h.symm)).bank (pairRoleOf sender j)).comDelivered slot = true) →
      idealRun cap κ (cont ()) s' sF = PMF.pure true) :
    idealRun cap κ
        (((List.finRange n).forM fun j =>
          if h : j ≠ sender then
            queryAdv (In := MultiHComInput n) (Out := MultiHComOutput n)
              (.inr (.sub (findPair sender j h.symm)
                (.inr ⟨pairRoleOf sender j, .deliverCommit slot⟩))) >>= fun _ => pure ()
          else pure ()) >>= cont) s sF = PMF.pure true :=
  idealRun_deliverSub cap κ sender (.deliverCommit slot) s sF
    (fun bk => bk.comDelivered slot = true)
    (fun hR => hR.hmComDel _ _ _)
    (fun s₁ e r hq he =>
      let ⟨hab, hb⟩ := hpre e r he
      ⟨quietStep_deliverCommit s₁ e r slot ((hq.hmAborted e r).trans hab) ((hq.bits e r).symm ▸ hb),
        by simp [HCom2State.stepBackdoor, HComState.stepBackdoor, (hq.hmAborted e r).trans hab,
          (hq.bits e r).symm ▸ hb]⟩) cont hcont

private theorem idealRun_deliverSub_open {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (sender : Fin n) (ids : List ℕ) (s : MultiHComSimState n) (sF : MultiHComState n)
    (hpre : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender →
      ((s.hm e).bank role).aborted = false ∧ (((s.hm e).bank role).opened ids).isSome = true)
    (cont : Unit → ProbOracleComp (MultiHComExecSpec n) Bool)
    (hcont : ∀ s', QuietStep s s' →
      (∀ j : Fin n, ∀ h : j ≠ sender,
        ((s'.hm (findPair sender j h.symm)).bank (pairRoleOf sender j)).openDelivered ids = true) →
      idealRun cap κ (cont ()) s' sF = PMF.pure true) :
    idealRun cap κ
        (((List.finRange n).forM fun j =>
          if h : j ≠ sender then
            queryAdv (In := MultiHComInput n) (Out := MultiHComOutput n)
              (.inr (.sub (findPair sender j h.symm)
                (.inr ⟨pairRoleOf sender j, .deliverOpen ids⟩))) >>= fun _ => pure ()
          else pure ()) >>= cont) s sF = PMF.pure true :=
  idealRun_deliverSub cap κ sender (.deliverOpen ids) s sF (fun bk => bk.openDelivered ids = true)
    (fun hR => hR.hmOpenDel _ _ _)
    (fun s₁ e r hq he =>
      let ⟨hab, ho⟩ := hpre e r he
      ⟨quietStep_deliverOpen s₁ e r ids ((hq.hmAborted e r).trans hab) ((hq.opened e r).symm ▸ ho),
        by simp [HCom2State.stepBackdoor, HComState.stepBackdoor, (hq.hmAborted e r).trans hab,
          (hq.opened e r).symm ▸ ho]⟩) cont hcont

private theorem idealRun_outerFlagLoop {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (sender : Fin n) (s : MultiHComSimState n) (sF : MultiHComState n)
    (q : Fin n → MultiHComNetQ n) (P : Fin n → MultiHComSimState n → Prop)
    (hmono : ∀ {j a b}, QuietStep a b → P j a → P j b)
    (hstep : ∀ j s₁, QuietStep s s₁ →
      ∃ s₂, multiHComIdealNetStep κ (cap κ) ∅ (q j) s₁ sF = PMF.pure (.ack, (s₂, sF)) ∧
        QuietStep s₁ s₂ ∧ (j ≠ sender → P j s₂))
    (cont : Unit → ProbOracleComp (MultiHComExecSpec n) Bool)
    (hcont : ∀ s', QuietStep s s' → (∀ j : Fin n, j ≠ sender → P j s') →
      idealRun cap κ (cont ()) s' sF = PMF.pure true) :
    idealRun cap κ
        (((List.finRange n).forM fun j =>
          queryAdv (In := MultiHComInput n) (Out := MultiHComOutput n)
            (.inr (.outer (q j))) >>= fun _ => pure ()) >>= cont) s sF = PMF.pure true := by
  refine idealRun_forM cap κ sF QuietStep QuietStep.refl QuietStep.trans
    (fun _ s₁ => QuietStep s s₁) (fun j s₁ => j ≠ sender → P j s₁)
    (fun hR hP hj => hmono hR (hP hj)) _
    (fun j _ s₁ hq c hc => ?_) cont (List.finRange n) s (QuietStep.refl s)
    fun s' hq _ hP => hcont s' hq fun j => hP j (List.mem_finRange j)
  obtain ⟨s₂, hnq, hq12, hP2⟩ := hstep j s₁ hq
  rw [bind_assoc, idealRun_outer_pure cap κ (q j) _ hnq, pure_bind]
  exact hc s₂ hq12 (hq.trans hq12) hP2

private structure HonestLoopInv {n : ℕ} (κ c : ℕ) (sender : Fin n) (s : MultiHComSimState n) :
    Prop where
  abortedFalse : s.aborted sender = false
  hmAborted : ∀ e role, ((s.hm e).bank role).aborted = false
  hmCap : ∀ e role, ((s.hm e).bank role).cap = (n * (κ + 1) + 1) * c
  dataCom : ∀ id, s.dataCommitted (sender, id) = true →
    ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender →
      ((s.hm e).bank role).bits (multiHComDataSlot n κ id) = some false ∧
      ((s.hm e).bank role).comDelivered (multiHComDataSlot n κ id) = true
  maskFree : ∀ ck : CheckKey n, ck.valid κ c = true → ck.sender = sender →
    s.maskCommitted ck = false →
    s.pub.challenge ck = none ∧ s.pub.response ck = none ∧
    ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender →
      ((s.hm e).bank role).bits (multiHComMaskSlot κ ck.id ck.challenger ck.round) = none

private theorem HonestLoopInv.of_quiet {n κ c : ℕ} {sender : Fin n}
    {s s' : MultiHComSimState n} (hI : HonestLoopInv κ c sender s) (hq : QuietStep s s') :
    HonestLoopInv κ c sender s' where
  abortedFalse := hq.aborted.symm ▸ hI.abortedFalse
  hmAborted e r := (hq.hmAborted e r).symm ▸ hI.hmAborted e r
  hmCap e r := (hq.cap e r).symm ▸ hI.hmCap e r
  dataCom id hid e r he := by
    obtain ⟨hb, hd⟩ := hI.dataCom id (hq.dataCom ▸ hid) e r he
    exact ⟨(hq.bits e r).symm ▸ hb, hq.hmComDel e r _ hd⟩
  maskFree ck' hv hs hnf := by
    obtain ⟨hc, hr, hb⟩ := hI.maskFree ck' hv hs (hq.maskCom ▸ hnf)
    exact ⟨hq.chal.symm ▸ hc, hq.resp.symm ▸ hr, fun e r he => (hq.bits e r).symm ▸ hb e r he⟩

private structure CheckPost {n : ℕ} (S : CheckKey n → Prop)
    (s s' : MultiHComSimState n) : Prop where
  dataCom : s'.dataCommitted = s.dataCommitted
  openSent : s'.openSent = s.openSent
  comDel : s'.comDelivered = s.comDelivered
  openDel : s'.openDelivered = s.openDelivered
  aborted : s'.aborted = s.aborted
  maskKeep : ∀ ck', S ck' → s'.maskCommitted ck' = s.maskCommitted ck'
  ack : ∀ vk, s.pub.pubAckMask vk = true → s'.pub.pubAckMask vk = true
  ver : ∀ vk, s.pub.pubVer vk = true → s'.pub.pubVer vk = true

private theorem CheckPost.refl {n : ℕ} {S : CheckKey n → Prop} (s : MultiHComSimState n) :
    CheckPost S s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => h, fun _ h => h⟩

private theorem CheckPost.trans {n : ℕ} {S : CheckKey n → Prop}
    {a b d : MultiHComSimState n} (h₁ : CheckPost S a b) (h₂ : CheckPost S b d) :
    CheckPost S a d :=
  ⟨h₂.dataCom.trans h₁.dataCom, h₂.openSent.trans h₁.openSent, h₂.comDel.trans h₁.comDel,
    h₂.openDel.trans h₁.openDel, h₂.aborted.trans h₁.aborted,
    fun ck' hS => (h₂.maskKeep ck' hS).trans (h₁.maskKeep ck' hS),
    fun vk h => h₂.ack vk (h₁.ack vk h), fun vk h => h₂.ver vk (h₁.ver vk h)⟩

private theorem CheckPost.mono {n : ℕ} {S T : CheckKey n → Prop}
    {a b : MultiHComSimState n} (h : CheckPost S a b) (hST : ∀ ck, T ck → S ck) :
    CheckPost T a b :=
  ⟨h.dataCom, h.openSent, h.comDel, h.openDel, h.aborted,
    fun ck' hT => h.maskKeep ck' (hST ck' hT), h.ack, h.ver⟩

private theorem applySenderCommit_meta {n κ c : ℕ} {sender : Fin n} (slot : ℕ)
    {s : MultiHComSimState n} (hI : HonestLoopInv κ c sender s)
    (hsl : slot < (n * (κ + 1) + 1) * c)
    (hnone : ∀ e r, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) r = sender →
      ((s.hm e).bank r).bits slot = none) :
    (∀ e r, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) r = sender →
      (applySenderAllPeers sender (.commit slot false) s.hm e).bank r =
        { (s.hm e).bank r with bits := Function.update ((s.hm e).bank r).bits slot (some false) }) ∧
    (∀ e r, ((applySenderAllPeers sender (.commit slot false) s.hm e).bank r).aborted = false ∧
      ((applySenderAllPeers sender (.commit slot false) s.hm e).bank r).cap =
        (n * (κ + 1) + 1) * c) := by
  have hbk : ∀ e r, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) r = sender →
      (applySenderAllPeers sender (.commit slot false) s.hm e).bank r =
        { (s.hm e).bank r with bits := Function.update ((s.hm e).bank r).bits slot (some false) } :=
    fun e r he => applySenderCommit_bank he (hI.hmCap e r) (hI.hmAborted e r) hsl (hnone e r he)
  refine ⟨hbk, fun e r => ?_⟩
  by_cases he : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) r = sender
  · simp [hbk e r he, hI.hmAborted e r, hI.hmCap e r]
  · simp [applySenderAllPeers_bank_of_ne sender _ s.hm e r he, hI.hmAborted e r, hI.hmCap e r]

private theorem checkKey_valid_lt {n κ c : ℕ} {ck : CheckKey n} (h : ck.valid κ c = true) :
    ck.id < c ∧ ck.round < κ + 1 :=
  ⟨decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1,
    decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp h).2⟩

private theorem applySenderCommit_bits_ne {n : ℕ} {sender : Fin n} {hm : MultiHComSubState n}
    {e : Fin (pairCount n)} {r : Fin 2} {sl sl' : ℕ} {v : Option Bool}
    (hbk : (applySenderAllPeers sender (.commit sl false) hm e).bank r =
      { (hm e).bank r with bits := Function.update ((hm e).bank r).bits sl (some false) })
    (hne : sl' ≠ sl) (hv : ((hm e).bank r).bits sl' = v) :
    ((applySenderAllPeers sender (.commit sl false) hm e).bank r).bits sl' = v := by
  rw [hbk]
  exact (Function.update_of_ne hne _ _).trans hv

private theorem idealRun_commitData {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (sender : Fin n) (id : ℕ) {b : Bool} (s : MultiHComSimState n) (sF : MultiHComState n)
    (hI : HonestLoopInv κ (cap κ) sender s) (hidLt : id < cap κ)
    (hdc : s.dataCommitted (sender, id) = false) (hb : (sF.bank sender).bits id = some b)
    (hnone : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender →
      ((s.hm e).bank role).bits (multiHComDataSlot n κ id) = none)
    (cont : Unit → ProbOracleComp (MultiHComExecSpec n) Bool)
    (hcont : ∀ s', HonestLoopInv κ (cap κ) sender s' →
      s'.dataCommitted = Function.update s.dataCommitted (sender, id) true →
      s'.maskCommitted = s.maskCommitted → s'.openSent = s.openSent →
      s'.comDelivered = s.comDelivered → s'.openDelivered = s.openDelivered →
      (∀ id', id' ≠ id → ∀ e role,
        pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender →
        ((s'.hm e).bank role).bits (multiHComDataSlot n κ id') =
          ((s.hm e).bank role).bits (multiHComDataSlot n κ id')) →
      idealRun cap κ (cont ()) s' sF = PMF.pure true) :
    idealRun cap κ
        ((queryAdv (In := MultiHComInput n) (Out := MultiHComOutput n)
            (.inr (.outer (.commitData sender id))) >>= fun _ =>
          (List.finRange n).forM fun j =>
            if h : j ≠ sender then
              queryAdv (In := MultiHComInput n) (Out := MultiHComOutput n)
                (.inr (.sub (findPair sender j h.symm)
                  (.inr ⟨pairRoleOf sender j, .deliverCommit (multiHComDataSlot n κ id)⟩))) >>=
                fun _ => pure ()
            else pure ()) >>= cont) s sF = PMF.pure true := by
  let ds := multiHComDataSlot n κ id
  let s1 : MultiHComSimState n :=
    { s with
      dataCommitted := Function.update s.dataCommitted (sender, id) true
      hm := applySenderAllPeers sender (.commit ds false) s.hm }
  obtain ⟨hbk1, hmeta⟩ := applySenderCommit_meta ds hI (multiHComDataSlot_lt hidLt) hnone
  rw [bind_assoc, idealRun_outer_pure cap κ (.commitData sender id) _ (r := .ack) (s' := s1)
    (sF' := sF) (by simp [multiHComIdealNetStep, s1, ds, hidLt, hdc,
      MultiHComState.stepBackdoor, hb])]
  refine idealRun_deliverSub_commit cap κ sender ds s1 sF
    (fun e r he => by simp [s1, hbk1 e r he, hI.hmAborted e r]) cont fun s' hq hdel => ?_
  have hI' : HonestLoopInv κ (cap κ) sender s' := by
    refine ⟨hq.aborted.symm ▸ hI.abortedFalse, fun e r => (hq.hmAborted e r).trans (hmeta e r).1,
      fun e r => (hq.cap e r).trans (hmeta e r).2, fun id' hid' e r he => ?_,
      fun ck' hv hs hnf => ?_⟩
    · by_cases heq : id' = id
      · subst heq
        obtain ⟨hne, hfp, hpr⟩ := findPair_of_pairEmb e r
        cases he
        exact ⟨by simp [hq.bits, s1, hbk1 e r rfl, ds], by simpa [hfp, hpr] using hdel _ hne.symm⟩
      · obtain ⟨hb0, hd0⟩ := hI.dataCom id' (by simpa [hq.dataCom, s1, heq] using hid') e r he
        exact ⟨hq.bits e r ▸ applySenderCommit_bits_ne (hbk1 e r he)
            (fun h => heq (multiHComDataSlot_inj h)) hb0,
          hq.hmComDel e r _ (by simp [s1, hbk1 e r he, hd0])⟩
    · obtain ⟨hc0, hr0, hb0⟩ := hI.maskFree ck' hv hs (hq.maskCom ▸ hnf)
      exact ⟨hq.chal.symm ▸ hc0, hq.resp.symm ▸ hr0, fun e r he =>
        hq.bits e r ▸ applySenderCommit_bits_ne (hbk1 e r he)
          (multiHComDataSlot_ne_maskSlot ck'.challenger (checkKey_valid_lt hv).2).symm
          (hb0 e r he)⟩
  exact hcont s' hI' hq.dataCom hq.maskCom hq.openSent hq.comDel hq.openDel
    fun id' hne' e r he => hq.bits e r ▸ applySenderCommit_bits_ne (hbk1 e r he)
      (fun h => hne' (multiHComDataSlot_inj h)) rfl

private theorem maskSlot_ne_of_ne {n κ c : ℕ} {ck ck' : CheckKey n}
    (hv : ck.valid κ c = true) (hv' : ck'.valid κ c = true) (hs : ck'.sender = ck.sender)
    (hne : ck' ≠ ck) :
    multiHComMaskSlot κ ck'.id ck'.challenger ck'.round ≠
      multiHComMaskSlot κ ck.id ck.challenger ck.round := fun h => by
  obtain ⟨h1, h2, h3⟩ := multiHComMaskSlot_inj (checkKey_valid_lt hv').2 (checkKey_valid_lt hv).2 h
  cases ck'
  cases ck
  cases hs
  cases h1
  cases h2
  cases h3
  exact hne rfl

private theorem honestLoopInv_commitMask {n κ c : ℕ} (ck : CheckKey n)
    {s : MultiHComSimState n} (hI : HonestLoopInv κ c ck.sender s) (hval : ck.valid κ c = true)
    (hmc : s.maskCommitted ck = false) :
    let ms := multiHComMaskSlot κ ck.id ck.challenger ck.round
    let s1 : MultiHComSimState n :=
      { s with
        maskCommitted := Function.update s.maskCommitted ck true
        hm := applySenderAllPeers ck.sender (.commit ms false) s.hm }
    HonestLoopInv κ c ck.sender s1 ∧
      ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = ck.sender →
        ((s1.hm e).bank role).aborted = false ∧ (((s1.hm e).bank role).bits ms).isSome = true :=
  let ⟨hidLt, hrtLt⟩ := checkKey_valid_lt hval
  let ⟨hbk, hmeta⟩ := applySenderCommit_meta _ hI
    (multiHComMaskSlot_lt hidLt ck.challenger hrtLt) (hI.maskFree ck hval rfl hmc).2.2
  ⟨⟨hI.abortedFalse, fun e r => (hmeta e r).1, fun e r => (hmeta e r).2,
      fun id hid e r he =>
        ⟨applySenderCommit_bits_ne (hbk e r he) (multiHComDataSlot_ne_maskSlot _ hrtLt)
            (hI.dataCom id hid e r he).1,
          by simp [hbk e r he, (hI.dataCom id hid e r he).2]⟩,
      fun ck' hv hs hnf =>
        have hne : ck' ≠ ck := fun h => by simp [h] at hnf
        let ⟨hc0, hr0, hb0⟩ := hI.maskFree ck' hv hs (by simpa [hne] using hnf)
        ⟨hc0, hr0, fun e r he => applySenderCommit_bits_ne (hbk e r he)
          (maskSlot_ne_of_ne hval hv hs hne) (hb0 e r he)⟩⟩,
    fun e r he => by simp [hbk e r he, hI.hmAborted e r]⟩

private theorem quietStep_setPub {n : ℕ} (s : MultiHComSimState n) (p : MultiHComPubState n)
    (hch : p.challenge = s.pub.challenge) (hre : p.response = s.pub.response)
    (ha : ∀ vk, s.pub.pubAckMask vk = true → p.pubAckMask vk = true)
    (hv : ∀ vk, s.pub.pubVer vk = true → p.pubVer vk = true) :
    QuietStep s { s with pub := p } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, hch, hre, ha, hv,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ h => h, fun _ _ _ h => h⟩

private theorem ackMask_quietStep {n κ c : ℕ} (ck : CheckKey n) (j : Fin n)
    (sj : MultiHComSimState n) (sF : MultiHComState n) (hval : ck.valid κ c = true)
    (hdel : ∀ h : j ≠ ck.sender,
      ((sj.hm (findPair ck.sender j h.symm)).bank (pairRoleOf ck.sender j)).comDelivered
          (multiHComDataSlot n κ ck.id) = true ∧
      ((sj.hm (findPair ck.sender j h.symm)).bank (pairRoleOf ck.sender j)).comDelivered
          (multiHComMaskSlot κ ck.id ck.challenger ck.round) = true) :
    ∃ s₂, multiHComIdealNetStep κ c ∅ (.ackMask ⟨j, ck⟩) sj sF = PMF.pure (.ack, (s₂, sF)) ∧
      QuietStep sj s₂ ∧ (j ≠ ck.sender → s₂.pub.pubAckMask ⟨j, ck⟩ = true) := by
  by_cases hjs : j ≠ ck.sender
  · by_cases ha : sj.pub.pubAckMask ⟨j, ck⟩ = true
    · exact ⟨sj, by simp [multiHComIdealNetStep, hjs, hval, ha], QuietStep.refl sj, fun _ => ha⟩
    · have hr1 := pairSubQueryReply_queryCommit_eq sj.hm hjs _ (hdel hjs).1
      have hr2 := pairSubQueryReply_queryCommit_eq sj.hm hjs _ (hdel hjs).2
      exact ⟨{ sj with pub := sj.pub.setAckMask ⟨j, ck⟩ },
        by simp [multiHComIdealNetStep, hjs, hval, Bool.eq_false_iff.mpr ha, hr1, hr2],
        quietStep_setPub sj _ rfl rfl (fun vk hv => by
          by_cases hvk : vk = ⟨j, ck⟩ <;> simp [MultiHComPubState.setAckMask, hvk, hv])
          fun _ h => h,
        fun _ => by simp [MultiHComPubState.setAckMask]⟩
  · exact ⟨sj, by simp [multiHComIdealNetStep, hjs], QuietStep.refl sj, fun h => absurd h hjs⟩

private theorem verifyCheck_quietStep {n κ c : ℕ} (ck : CheckKey n) (ch z : Bool) (j : Fin n)
    (sj : MultiHComSimState n) (sF : MultiHComState n) (hval : ck.valid κ c = true)
    (hch : sj.pub.challenge ck = some ch) (hz : sj.pub.response ck = some z)
    (hop : ∀ h : j ≠ ck.sender,
      ((sj.hm (findPair ck.sender j h.symm)).bank (pairRoleOf ck.sender j)).opened
          (multiHComCheckIds κ ck.id ck.challenger ck.round ch) = some z ∧
      ((sj.hm (findPair ck.sender j h.symm)).bank (pairRoleOf ck.sender j)).openDelivered
          (multiHComCheckIds κ ck.id ck.challenger ck.round ch) = true) :
    ∃ s₂, multiHComIdealNetStep κ c ∅ (.verifyCheck ⟨j, ck⟩) sj sF = PMF.pure (.ack, (s₂, sF)) ∧
      QuietStep sj s₂ ∧ (j ≠ ck.sender → s₂.pub.pubVer ⟨j, ck⟩ = true) := by
  by_cases hjs : j ≠ ck.sender
  · by_cases hv : sj.pub.pubVer ⟨j, ck⟩ = true
    · exact ⟨sj, by simp [multiHComIdealNetStep, hjs, hval, hv], QuietStep.refl sj, fun _ => hv⟩
    · have hr := pairSubQueryReply_queryOpen_eq_some sj.hm hjs _ (hop hjs).1 (hop hjs).2
      exact ⟨{ sj with pub := sj.pub.setVer ⟨j, ck⟩ },
        by simp [multiHComIdealNetStep, hjs, hval, Bool.eq_false_iff.mpr hv, hch, hz, hr],
        quietStep_setPub sj _ rfl rfl (fun _ h => h) fun vk hv' => by
          by_cases hvk : vk = ⟨j, ck⟩ <;> simp [MultiHComPubState.setVer, hvk, hv'],
        fun _ => by simp [MultiHComPubState.setVer]⟩
  · exact ⟨sj, by simp [multiHComIdealNetStep, hjs], QuietStep.refl sj, fun h => absurd h hjs⟩

private theorem setOpenedAllPeers_meta {n : ℕ} (sender : Fin n) (ids : List ℕ) (v : Bool)
    (hm : MultiHComSubState n) (e : Fin (pairCount n)) (r : Fin 2) :
    ((setOpenedAllPeers sender ids v hm e).bank r).aborted = ((hm e).bank r).aborted ∧
      ((setOpenedAllPeers sender ids v hm e).bank r).cap = ((hm e).bank r).cap := by
  by_cases he : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) r = sender <;>
    simp [setOpenedAllPeers_bank_of_eq, setOpenedAllPeers_bank_of_ne, he]

private theorem honestLoopInv_respondCheck {n κ c : ℕ} (ck : CheckKey n) (ch z : Bool)
    {s3 : MultiHComSimState n} (hI3 : HonestLoopInv κ c ck.sender s3)
    (hmc3 : s3.maskCommitted ck = true) :
    HonestLoopInv κ c ck.sender
      { s3 with
        pub := (s3.pub.setChallenge ck ch).setResponse ck z
        hm := setOpenedAllPeers ck.sender
          (multiHComCheckIds κ ck.id ck.challenger ck.round ch) z s3.hm } :=
  ⟨hI3.abortedFalse, fun e r => (setOpenedAllPeers_meta _ _ _ _ e r).1.trans (hI3.hmAborted e r),
    fun e r => (setOpenedAllPeers_meta _ _ _ _ e r).2.trans (hI3.hmCap e r),
    fun _ hid e r he => by simpa [setOpenedAllPeers_bank_of_eq, he] using hI3.dataCom _ hid e r he,
    fun ck' hv hs hnf =>
      have hne : ck' ≠ ck := fun h => Bool.false_ne_true (hnf.symm.trans (h ▸ hmc3))
      let ⟨hc0, hr0, hb0⟩ := hI3.maskFree ck' hv hs hnf
      ⟨by simp [MultiHComPubState.setResponse, MultiHComPubState.setChallenge, hne, hc0],
        by simp [MultiHComPubState.setResponse, MultiHComPubState.setChallenge, hne, hr0],
        fun e r he => by simpa [setOpenedAllPeers_bank_of_eq, he] using hb0 e r he⟩⟩

private theorem checkPost_of_round {n : ℕ} {ck : CheckKey n} {s s1 s3 s5 s7 : MultiHComSimState n}
    (hs1 : s1.dataCommitted = s.dataCommitted ∧ s1.openSent = s.openSent ∧
      s1.comDelivered = s.comDelivered ∧ s1.openDelivered = s.openDelivered ∧
      s1.aborted = s.aborted ∧ s1.pub = s.pub ∧
      s1.maskCommitted = Function.update s.maskCommitted ck true)
    (hs5 : s5.dataCommitted = s3.dataCommitted ∧ s5.maskCommitted = s3.maskCommitted ∧
      s5.openSent = s3.openSent ∧ s5.comDelivered = s3.comDelivered ∧
      s5.openDelivered = s3.openDelivered ∧ s5.aborted = s3.aborted ∧
      s5.pub.pubAckMask = s3.pub.pubAckMask ∧ s5.pub.pubVer = s3.pub.pubVer)
    (hq13 : QuietStep s1 s3) (hq57 : QuietStep s5 s7) :
    CheckPost (· ≠ ck) s s7 :=
  ⟨by rw [hq57.dataCom, hs5.1, hq13.dataCom, hs1.1],
    by rw [hq57.openSent, hs5.2.2.1, hq13.openSent, hs1.2.1],
    by rw [hq57.comDel, hs5.2.2.2.1, hq13.comDel, hs1.2.2.1],
    by rw [hq57.openDel, hs5.2.2.2.2.1, hq13.openDel, hs1.2.2.2.1],
    by rw [hq57.aborted, hs5.2.2.2.2.2.1, hq13.aborted, hs1.2.2.2.2.1],
    fun _ hne => by simp [hq57.maskCom, hs5.2.1, hq13.maskCom, hs1.2.2.2.2.2.2, hne],
    fun vk hv => hq57.ack vk (hs5.2.2.2.2.2.2.1.symm ▸ hq13.ack vk (hs1.2.2.2.2.2.1 ▸ hv)),
    fun vk hv => hq57.ver vk (hs5.2.2.2.2.2.2.2.symm ▸ hq13.ver vk (hs1.2.2.2.2.2.1 ▸ hv))⟩

private theorem idealRun_honestCheckRound {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (ck : CheckKey n) (s : MultiHComSimState n) (sF : MultiHComState n)
    (hI : HonestLoopInv κ (cap κ) ck.sender s) (hval : ck.valid κ (cap κ) = true)
    (hdc : s.dataCommitted (ck.sender, ck.id) = true) (hmc : s.maskCommitted ck = false)
    (cont : Unit → ProbOracleComp (MultiHComExecSpec n) Bool)
    (hcont : ∀ s', HonestLoopInv κ (cap κ) ck.sender s' → CheckPost (· ≠ ck) s s' →
      (∀ j : Fin n, j ≠ ck.sender →
        s'.pub.pubAckMask ⟨j, ck⟩ = true ∧ s'.pub.pubVer ⟨j, ck⟩ = true) →
      idealRun cap κ (cont ()) s' sF = PMF.pure true) :
    let qA (q : MultiHComRealQ n) :=
      queryAdv (n := n) (In := MultiHComInput n) (Out := MultiHComOutput n)
        (AdvQ := MultiHComRealQ n) (AdvR := MultiHComRealR n) q
    idealRun cap κ
        ((do
          let _ ← qA (.inr (.outer (.commitMask ck)))
          (List.finRange n).forM fun j =>
            if h : j ≠ ck.sender then
              qA (.inr (.sub (findPair ck.sender j h.symm)
                (.inr ⟨pairRoleOf ck.sender j,
                  .deliverCommit (multiHComMaskSlot κ ck.id ck.challenger ck.round)⟩))) >>=
                fun _ => pure ()
            else pure ()
          (List.finRange n).forM fun j =>
            qA (.inr (.outer (.ackMask ⟨j, ck⟩))) >>= fun _ => pure ()
          let rCh ← qA (.inr (.outer (.sampleChallenge ck false)))
          let ch := match rCh with | .inr (.inl (.pubBit (some b))) => b | _ => false
          let _ ← qA (.inr (.outer (.respondCheck ck false)))
          (List.finRange n).forM fun j =>
            if h : j ≠ ck.sender then
              qA (.inr (.sub (findPair ck.sender j h.symm)
                (.inr ⟨pairRoleOf ck.sender j,
                  .deliverOpen (multiHComCheckIds κ ck.id ck.challenger ck.round ch)⟩))) >>=
                fun _ => pure ()
            else pure ()
          (List.finRange n).forM fun j =>
            qA (.inr (.outer (.verifyCheck ⟨j, ck⟩))) >>= fun _ => pure ()) >>= cont)
        s sF = PMF.pure true := by
  intro qA
  obtain ⟨hch0, hre0, _⟩ := hI.maskFree ck hval rfl hmc
  obtain ⟨hI1, hms1⟩ := honestLoopInv_commitMask ck hI hval hmc
  let ms := multiHComMaskSlot κ ck.id ck.challenger ck.round
  let s1 := { s with maskCommitted := Function.update s.maskCommitted ck true,
                     hm := applySenderAllPeers ck.sender (.commit ms false) s.hm }
  rw [bind_assoc, idealRun_outer_pure cap κ (.commitMask ck) _ (r := .ack) (s' := s1) (sF' := sF)
    (by simp [multiHComIdealNetStep, s1, ms, hval, hdc, hmc]), bind_assoc]
  refine idealRun_deliverSub_commit cap κ ck.sender ms s1 sF hms1 _ fun s2 hq12 hdelMs => ?_
  have hI2 := hI1.of_quiet hq12
  rw [bind_assoc]
  refine idealRun_outerFlagLoop cap κ ck.sender s2 sF (fun j => .ackMask ⟨j, ck⟩)
    (fun j st => st.pub.pubAckMask ⟨j, ck⟩ = true) (fun hR => hR.ack _)
    (fun j sj hq => ackMask_quietStep ck j sj sF hval fun hjs =>
      ⟨hq.hmComDel _ _ _ (hI2.dataCom ck.id (hq12.dataCom ▸ hdc) _ _
          (pairEmb_findPair_self hjs.symm)).2, hq.hmComDel _ _ _ (hdelMs j hjs)⟩)
    _ fun s3 hq23 hack3 => ?_
  have hq13 := hq12.trans hq23
  rw [bind_assoc]
  refine idealRun_outer_map_pure cap κ (.sampleChallenge ck false) _ (μ := unifBool.eval)
    (f := fun ch => (.pubBit (some ch), ({ s3 with pub := s3.pub.setChallenge ck ch }, sF)))
    (by simp [multiHComIdealNetStep, hval, hq13.chal, s1, hch0,
      (allAckMask_eq_true_iff s3.pub ck).mpr hack3]) fun ch => ?_
  let s4 := { s3 with pub := s3.pub.setChallenge ck ch }
  let ids := multiHComCheckIds κ ck.id ck.challenger ck.round ch
  rw [bind_assoc]
  refine idealRun_outer_map_pure cap κ (.respondCheck ck false) _ (μ := unifBool.eval)
    (f := fun z => (.pubBit (some z),
      ({ s4 with pub := s4.pub.setResponse ck z, hm := setOpenedAllPeers ck.sender ids z s4.hm },
        sF)))
    (by simp [multiHComIdealNetStep, s4, ids, hval, MultiHComPubState.setChallenge, hq13.resp, hre0,
      hq13.dataCom, s1, hdc, hq13.maskCom]) fun z => ?_
  let s5 : MultiHComSimState n :=
    { s4 with pub := s4.pub.setResponse ck z, hm := setOpenedAllPeers ck.sender ids z s4.hm }
  rw [bind_assoc]
  refine idealRun_deliverSub_open cap κ ck.sender ids s5 sF
    (fun e r he => by simp [s5, s4, setOpenedAllPeers_bank_of_eq, he,
      (hI2.of_quiet hq23).hmAborted e r]) _ fun s6 hq56 hdelIds => ?_
  refine idealRun_outerFlagLoop cap κ ck.sender s6 sF (fun j => .verifyCheck ⟨j, ck⟩)
    (fun j st => st.pub.pubVer ⟨j, ck⟩ = true) (fun hR => hR.ver _)
    (fun j sj hq => verifyCheck_quietStep ck ch z j sj sF hval
      (by simp [(hq56.trans hq).chal, s5, s4, MultiHComPubState.setResponse,
        MultiHComPubState.setChallenge])
      (by simp [(hq56.trans hq).resp, s5, MultiHComPubState.setResponse]) fun hjs =>
      ⟨by simp [(hq56.trans hq).opened, s5, s4, ids,
          setOpenedAllPeers_bank_of_eq ck.sender _ z s3.hm _ _ (pairEmb_findPair_self hjs.symm)],
        hq.hmOpenDel _ _ _ (hdelIds j hjs)⟩)
    cont fun s7 hq67 hver7 =>
      let hq57 := hq56.trans hq67
      hcont s7 ((honestLoopInv_respondCheck ck ch z (hI2.of_quiet hq23)
          (by simp [hq13.maskCom, s1])).of_quiet hq57)
        (checkPost_of_round (s1 := s1) (s3 := s3) (s5 := s5) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hq13 hq57)
        fun j hjs => ⟨hq57.ack ⟨j, ck⟩ (hack3 j hjs), hver7 j hjs⟩

private theorem idealRun_honestCheckId {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (sender : Fin n) (id : ℕ) (s : MultiHComSimState n) (sF : MultiHComState n)
    (hI : HonestLoopInv κ (cap κ) sender s) (hidLt : id < cap κ)
    (hdc : s.dataCommitted (sender, id) = true)
    (hmc : ∀ k : Fin n, ∀ t < κ + 1, s.maskCommitted ⟨sender, id, k, t⟩ = false)
    (cont : Unit → ProbOracleComp (MultiHComExecSpec n) Bool)
    (hcont : ∀ s', HonestLoopInv κ (cap κ) sender s' → CheckPost (fun ck => ck.id ≠ id) s s' →
      canDeliverCommit κ s'.pub sender id = true →
      idealRun cap κ (cont ()) s' sF = PMF.pure true) :
    let qA (q : MultiHComRealQ n) :=
      queryAdv (n := n) (In := MultiHComInput n) (Out := MultiHComOutput n)
        (AdvQ := MultiHComRealQ n) (AdvR := MultiHComRealR n) q
    idealRun cap κ
        (((List.finRange n).forM fun k =>
          if k ≠ sender then
            (List.range (κ + 1)).forM fun t => do
              let ck : CheckKey n := ⟨sender, id, k, t⟩
              let _ ← qA (.inr (.outer (.commitMask ck)))
              (List.finRange n).forM fun j =>
                if h : j ≠ sender then
                  qA (.inr (.sub (findPair sender j h.symm)
                    (.inr ⟨pairRoleOf sender j, .deliverCommit (multiHComMaskSlot κ id k t)⟩))) >>=
                    fun _ => pure ()
                else pure ()
              (List.finRange n).forM fun j =>
                qA (.inr (.outer (.ackMask ⟨j, ck⟩))) >>= fun _ => pure ()
              let rCh ← qA (.inr (.outer (.sampleChallenge ck false)))
              let ch := match rCh with | .inr (.inl (.pubBit (some b))) => b | _ => false
              let _ ← qA (.inr (.outer (.respondCheck ck false)))
              (List.finRange n).forM fun j =>
                if h : j ≠ sender then
                  qA (.inr (.sub (findPair sender j h.symm)
                    (.inr ⟨pairRoleOf sender j,
                      .deliverOpen (multiHComCheckIds κ id k t ch)⟩))) >>=
                    fun _ => pure ()
                else pure ()
              (List.finRange n).forM fun j =>
                qA (.inr (.outer (.verifyCheck ⟨j, ck⟩))) >>= fun _ => pure ()
          else pure ()) >>= cont) s sF = PMF.pure true := by
  intro qA
  let done (k : Fin n) (t : ℕ) (st : MultiHComSimState n) :=
    ∀ j ≠ sender, st.pub.pubAckMask ⟨j, ⟨sender, id, k, t⟩⟩ = true ∧
      st.pub.pubVer ⟨j, ⟨sender, id, k, t⟩⟩ = true
  refine idealRun_forM cap κ sF (CheckPost fun ck => ck.id ≠ id) CheckPost.refl CheckPost.trans
    (fun ks sk => ks.Nodup ∧ HonestLoopInv κ (cap κ) sender sk ∧
      sk.dataCommitted (sender, id) = true ∧
      ∀ k ∈ ks, ∀ t < κ + 1, sk.maskCommitted ⟨sender, id, k, t⟩ = false)
    (fun k sk => k ≠ sender → ∀ t < κ + 1, done k t sk)
    (fun hR hP hk t ht j hj => ⟨hR.ack _ (hP hk t ht j hj).1, hR.ver _ (hP hk t ht j hj).2⟩) _
    (fun k ks sk ⟨hnd, hIk, hdck, hmck⟩ c hc => ?_) cont (List.finRange n) s
    ⟨List.nodup_finRange n, hI, hdc, fun k _ => hmc k⟩
    fun s' hp ⟨_, hI', _, _⟩ hdone => hcont s' hI' hp
      ((canDeliverCommit_eq_true_iff κ s'.pub sender id).mpr fun j hj k hk t ht =>
        hdone k (List.mem_finRange k) hk t ht j hj)
  rw [List.nodup_cons] at hnd
  by_cases hks : k ≠ sender
  · simp only [ite_eq_left hks]
    refine idealRun_forM cap κ sF (CheckPost fun ck => ck.id ≠ id ∨ ck.challenger ≠ k)
      CheckPost.refl CheckPost.trans
      (fun ts st => ts.Nodup ∧ (∀ t ∈ ts, t < κ + 1) ∧ HonestLoopInv κ (cap κ) sender st ∧
        st.dataCommitted (sender, id) = true ∧
        ∀ t ∈ ts, st.maskCommitted ⟨sender, id, k, t⟩ = false)
      (done k) (fun hR hP j hj => ⟨hR.ack _ (hP j hj).1, hR.ver _ (hP j hj).2⟩) _ ?_ c
      (List.range (κ + 1)) sk
      ⟨List.nodup_range, fun _ => List.mem_range.mp, hIk, hdck,
        fun t ht => hmck k List.mem_cons_self t (List.mem_range.mp ht)⟩
      fun sk' hp ⟨_, _, hIk', _, _⟩ hdone => hc sk' (hp.mono fun _ => Or.inl)
        ⟨hnd.2, hIk', hp.dataCom ▸ hdck, fun k' hk' t ht =>
          (hp.maskKeep ⟨sender, id, k', t⟩ (Or.inr fun h => hnd.1 (h ▸ hk'))).trans
            (hmck k' (List.mem_cons_of_mem k hk') t ht)⟩
        fun _ t ht => hdone t (List.mem_range.mpr ht)
    intro t ts st ⟨hndt, hltt, hIt, hdct, hmct⟩ ct hct
    rw [List.nodup_cons] at hndt
    have hval : (⟨sender, id, k, t⟩ : CheckKey n).valid κ (cap κ) = true := by
      simp [CheckKey.valid, hidLt, hks, hltt t List.mem_cons_self]
    exact idealRun_honestCheckRound cap κ ⟨sender, id, k, t⟩ st sF hIt hval hdct
      (hmct t List.mem_cons_self) ct fun st' hIt' hp' hd' => hct st'
        (hp'.mono fun _ hS hEq => hEq ▸ hS |>.elim (· rfl) (· rfl))
        ⟨hndt.2, fun t' ht' => hltt t' (List.mem_cons_of_mem t ht'), hIt', hp'.dataCom ▸ hdct,
          fun t' ht' => (hp'.maskKeep _ fun h => hndt.1 ((CheckKey.mk.inj h).2.2.2 ▸ ht')).trans
            (hmct t' (List.mem_cons_of_mem t ht'))⟩ hd'
  · simp only [ite_eq_right hks, pure_bind]
    exact hc sk (CheckPost.refl sk)
      ⟨hnd.2, hIk, hdck, fun k' hk' => hmck k' (List.mem_cons_of_mem k hk')⟩ fun h => absurd h hks

private theorem idealRun_honestFinish {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (sender r : Fin n) (id₀ id₁ : ℕ) (b₀ b₁ : Bool) (hne : sender ≠ r) (hid : id₀ ≠ id₁)
    (hid₀ : id₀ < cap κ) (hid₁ : id₁ < cap κ) (s : MultiHComSimState n) (sF : MultiHComState n)
    (hI : HonestLoopInv κ (cap κ) sender s)
    (hdc₀ : s.dataCommitted (sender, id₀) = true) (hdc₁ : s.dataCommitted (sender, id₁) = true)
    (hos : s.openSent (sender, [id₀, id₁]) = false)
    (hcd₀ : s.comDelivered (r, sender, id₀) = false)
    (hcd₁ : s.comDelivered (r, sender, id₁) = false)
    (hod : s.openDelivered (r, sender, [id₀, id₁]) = false)
    (hcan₀ : canDeliverCommit κ s.pub sender id₀ = true)
    (hcan₁ : canDeliverCommit κ s.pub sender id₁ = true)
    (hb₀ : (sF.bank sender).bits id₀ = some b₀) (hb₁ : (sF.bank sender).bits id₁ = some b₁)
    (habF : (sF.bank sender).aborted = false) :
    let qP (i : Fin n) (x : MultiHComInput n) :=
      queryParty (n := n) (In := MultiHComInput n) (Out := MultiHComOutput n)
        (AdvQ := MultiHComRealQ n) (AdvR := MultiHComRealR n) i x
    let qA (q : MultiHComRealQ n) :=
      queryAdv (n := n) (In := MultiHComInput n) (Out := MultiHComOutput n)
        (AdvQ := MultiHComRealQ n) (AdvR := MultiHComRealR n) q
    idealRun cap κ
      (do
        let _ ← qA (.inr (.outer (.deliverCommit r sender id₀)))
        let _ ← qA (.inr (.outer (.deliverCommit r sender id₁)))
        let out0 ← qP r (.queryCommit sender id₀)
        let out1 ← qP r (.queryCommit sender id₁)
        let _ ← qP sender (.openLin [id₀, id₁])
        let _ ← qA (.inr (.outer (.execOpen sender [id₀, id₁])))
        (List.finRange n).forM fun j =>
          if h : j ≠ sender then
            qA (.inr (.sub (findPair sender j h.symm)
              (.inr ⟨pairRoleOf sender j,
                .deliverOpen [multiHComDataSlot n κ id₀, multiHComDataSlot n κ id₁]⟩))) >>=
              fun _ => pure ()
          else pure ()
        let _ ← qA (.inr (.outer (.deliverOpen r sender [id₀, id₁])))
        let outOpen ← qP r (.queryOpen sender [id₀, id₁])
        return decide (out0 = some (.committed sender id₀) ∧
          out1 = some (.committed sender id₁) ∧
          outOpen = some (.openedLin sender [id₀, id₁] (b₀ ^^ b₁))))
      s sF = PMF.pure true := by
  intro qP qA
  let s1 := { s with comDelivered := Function.update s.comDelivered (r, sender, id₀) true }
  let sF1 := (sF.stepBackdoor (.deliverCommit sender id₀ r)).2
  let s2 := { s1 with comDelivered := Function.update s1.comDelivered (r, sender, id₁) true }
  let sF2 := (sF1.stepBackdoor (.deliverCommit sender id₁ r)).2
  let sF3 := (sF2.stepInput sender (.openLin [id₀, id₁])).2
  let slots := [multiHComDataSlot n κ id₀, multiHComDataSlot n κ id₁]
  let s3 := { s2 with openSent := Function.update s2.openSent (sender, [id₀, id₁]) true,
                      hm := setOpenedAllPeers sender slots (b₀ ^^ b₁) s2.hm }
  have hF2 : (sF2.bank sender).bits id₀ = some b₀ ∧ (sF2.bank sender).bits id₁ = some b₁ ∧
      (sF2.bank sender).aborted = false := by
    simp [sF2, sF1, MultiHComState.stepBackdoor, hne.symm, habF, hb₀, hb₁]
  have hopF3 : ((sF2.stepInput sender (.openLin [id₀, id₁])).2.bank sender).opened [id₀, id₁] =
      some (b₀ ^^ b₁) := by
    simp [MultiHComState.stepInput, MultiHComBank.allCommitted, xorBits, hF2.1, hF2.2.1]
  have hq0 : sF2.stepInput r (.queryCommit sender id₀) = (some (.committed sender id₀), sF2) := by
    simp [sF2, sF1, MultiHComState.stepInput, MultiHComState.stepBackdoor, hne.symm, habF, hb₀, hb₁,
      hid]
  have hq1 : sF2.stepInput r (.queryCommit sender id₁) = (some (.committed sender id₁), sF2) := by
    simp [sF2, sF1, MultiHComState.stepInput, MultiHComState.stepBackdoor, hne.symm, habF, hb₀, hb₁]
  rw [idealRun_outer_pure cap κ (.deliverCommit r sender id₀) _ (r := .ack) (s' := s1) (sF' := sF1)
      (by simp [multiHComIdealNetStep, s1, sF1, hne.symm, hid₀, hI.abortedFalse, hcd₀, hcan₀]),
    idealRun_outer_pure cap κ (.deliverCommit r sender id₁) _ (r := .ack) (s' := s2) (sF' := sF2)
      (by simp [multiHComIdealNetStep, s2, s1, sF2, hne.symm, hid₁, hI.abortedFalse, hcd₁, hcan₁,
        hid.symm]),
    idealRun_party cap κ r (.queryCommit sender id₀), hq0,
    idealRun_party cap κ r (.queryCommit sender id₁), hq1,
    idealRun_party cap κ sender (.openLin [id₀, id₁]),
    idealRun_outer_pure cap κ (.execOpen sender [id₀, id₁]) _ (r := .ack) (s' := s3) (sF' := sF3)
      (by simp [multiHComIdealNetStep, s3, s2, s1, sF3, slots, hos, hdc₀, hdc₁,
        MultiHComState.stepBackdoor, hopF3])]
  refine idealRun_deliverSub_open cap κ sender slots s3 sF3
    (fun e role he => by
      simp [s3, s2, s1, setOpenedAllPeers_bank_of_eq, he, hI.hmAborted e role])
    _ fun s4 hq34 hdel4 => ?_
  have hrep4 := pairSubQueryReply_queryOpen_eq_some s4.hm hne.symm slots (z := b₀ ^^ b₁)
    (by simp [hq34.opened, s3, s2, s1, setOpenedAllPeers_bank_of_eq, pairEmb_findPair_self hne])
    (hdel4 r hne.symm)
  let s5 :=
    { s4 with openDelivered := Function.update s4.openDelivered (r, sender, [id₀, id₁]) true }
  let sF4 := (sF3.stepBackdoor (.deliverOpen sender [id₀, id₁] r)).2
  rw [idealRun_outer_pure cap κ (.deliverOpen r sender [id₀, id₁]) _ (r := .ack) (s' := s5)
      (sF' := sF4) (by simp [multiHComIdealNetStep, s5, sF4, slots, hne.symm, hq34.aborted,
        hq34.openDel, hq34.comDel, s3, s2, s1, hI.abortedFalse, hod, hid, hrep4,
        extractPairOpened]),
    idealRun_party cap κ r (.queryOpen sender [id₀, id₁]),
    show (sF4.stepInput r (.queryOpen sender [id₀, id₁])).1 =
        some (.openedLin sender [id₀, id₁] (b₀ ^^ b₁)) by
      have habF3 : (sF3.bank sender).aborted = false := by
        dsimp only [sF3, MultiHComState.stepInput]
        split_ifs <;> simp [hF2.2.2]
      simp [sF4, MultiHComState.stepInput, MultiHComState.stepBackdoor, hne.symm, habF3,
        show (sF3.bank sender).opened [id₀, id₁] = some (b₀ ^^ b₁) from hopF3]]
  uc_norm! [idealRun, Machine.runFrom_pure, Machine.closeEval_pure]

/-- Honest-run completeness: at `C = ∅`, `multiHComProtocol n cap` commits `(id₀, b₀)` and
`(id₁, b₁)` (`id₀ ≠ id₁`, both `< cap κ`), executes all cross-verifier checks, delivers
commitments and the linear opening `[id₀, id₁]`, and outputs `b₀ ^^ b₁` with probability `1`. -/
theorem eval_exec_multiHCom_honest_complete {n : ℕ} (cap : ℕ → ℕ) (sender r : Fin n)
    (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool) {id₀ id₁ : ℕ} (hne : sender ≠ r)
    (hid₀ : id₀ < cap κ) (hid₁ : id₁ < cap κ) (hid : id₀ ≠ id₁) :
    (exec (multiHComProtocol n cap) (dummyAdversary n _ _) ∅
      (honestMultiHComEnv n sender r id₀ id₁ b₀ b₁) κ z).eval = PMF.pure true := by
  let s₀ : MultiHComSimState n := { hm := fun _ => HCom2State.init (multiHComPairCap n cap κ) }
  let sF₀ := MultiHComState.init n (cap κ)
  rw [eval_exec_multiHCom_dummy_eq_of_empty]
  uc_norm! [exec, Machine.eval_run_eq_bind_closeEval, eval_idealInit_eq]
  change idealRun cap κ (honestMultiHComEnv n sender r id₀ id₁ b₀ b₁ κ z) s₀ sF₀ = PMF.pure true
  let sF₂ := ((sF₀.stepInput sender (.commit id₀ b₀)).2.stepInput sender (.commit id₁ b₁)).2
  have hb₀ : (sF₂.bank sender).bits id₀ = some b₀ := by
    simp [sF₂, sF₀, MultiHComState.stepInput, MultiHComState.init, hid₀, hid₁, hid, hid.symm]
  have hb₁ : (sF₂.bank sender).bits id₁ = some b₁ := by
    simp [sF₂, sF₀, MultiHComState.stepInput, MultiHComState.init, hid₀, hid₁, hid.symm]
  have hI₀ : HonestLoopInv κ (cap κ) sender s₀ :=
    ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, (fun _ h => by cases h),
      fun _ _ _ _ => ⟨rfl, rfl, fun _ _ _ => rfl⟩⟩
  dsimp only [honestMultiHComEnv]
  rw [idealRun_party, idealRun_party, ← bind_assoc]
  refine idealRun_commitData cap κ sender id₀ s₀ sF₂ hI₀ hid₀ rfl hb₀ (fun _ _ _ => rfl) _
    fun s₁ hI₁ hdc₁ hmc₁ hos₁ hcd₁ hod₁ hbits₁ => ?_
  rw [← bind_assoc]
  refine idealRun_commitData cap κ sender id₁ s₁ sF₂ hI₁ hid₁
    (by simp [hdc₁, s₀, hid.symm]) hb₁
    (fun e role he => by simpa [s₀, HCom2State.init] using hbits₁ id₁ hid.symm e role he) _
    fun s₂ hI₂ hdc₂ hmc₂ hos₂ hcd₂ hod₂ _ => ?_
  refine idealRun_honestCheckId cap κ sender id₀ s₂ sF₂ hI₂ hid₀
    (by simp [hdc₂, hdc₁, hid]) (fun _ _ _ => by simp [hmc₂, hmc₁, s₀]) _
    fun s₃ hI₃ hp₃ hcan₃ => ?_
  refine idealRun_honestCheckId cap κ sender id₁ s₃ sF₂ hI₃ hid₁
    (hp₃.dataCom ▸ by simp [hdc₂])
    (fun k t _ => by simp [hp₃.maskKeep ⟨sender, id₁, k, t⟩ hid.symm, hmc₂, hmc₁, s₀]) _
    fun s₄ hI₄ hp₄ hcan₄ => ?_
  refine idealRun_honestFinish cap κ sender r id₀ id₁ b₀ b₁ hne hid hid₀ hid₁ s₄ sF₂ hI₄
    (hp₄.dataCom ▸ hp₃.dataCom ▸ by simp [hdc₂, hdc₁, hid])
    (hp₄.dataCom ▸ hp₃.dataCom ▸ by simp [hdc₂])
    (by simp [hp₄.openSent, hp₃.openSent, hos₂, hos₁, s₀])
    (by simp [hp₄.comDel, hp₃.comDel, hcd₂, hcd₁, s₀])
    (by simp [hp₄.comDel, hp₃.comDel, hcd₂, hcd₁, s₀])
    (by simp [hp₄.openDel, hp₃.openDel, hod₂, hod₁, s₀])
    ((canDeliverCommit_eq_true_iff κ s₄.pub sender id₀).mpr fun j hj k hk t ht =>
      let ⟨ha, hv⟩ := (canDeliverCommit_eq_true_iff κ s₃.pub sender id₀).mp hcan₃ j hj k hk t ht
      ⟨hp₄.ack _ ha, hp₄.ver _ hv⟩)
    hcan₄ hb₀ hb₁ ?_
  dsimp only [sF₂, sF₀, MultiHComState.stepInput, MultiHComState.init]
  split_ifs <;> simp

end Cslib.Crypto.Protocols.UC

end
