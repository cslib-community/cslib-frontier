/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.NaorReingold.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete `(q, ε)` security bounds for the Naor–Reingold pseudorandom function

This module lifts the certified lazy-sampling DDH reduction
`Cslib.Crypto.PrimeOrderGroupFamily.naorReingoldToDDHDistinguisher` and quantitative bounds of
`CslibFrontier/Crypto/Computational/NaorReingold/Security.lean` into the concrete resource-indexed
framework of `CslibFrontier/Crypto/Game/Concrete.lean` (`Game.IndistinguishableWithin`).

## Scope and honest caveats

* **Query budgets and expected inverse order (`WithinPRFQueries`, `expectedInvOrder`):**
  bounds are indexed by oracle query count `q` on `(setup n).support` and use either the
  setup-averaged inverse group order `expectedInvOrder F setup n` or a concrete prime-order lower
  bound `qMin n ≤ F.order d`. (The DDH-based `Negligible` bound on expected inverse order resides
  in `CslibFrontier/Crypto/Computational/DiffieHellman/Order.lean` as
  `DDH.negligible_expected_inv_order`.)
* **Pointwise single-reduction hybrid bounds:** `advantage_wordRealGame_le_of_ddh`,
  `advantage_probRealGame_le_of_ddh`, and `advantage_probRealGame_le_two_mul_inLen` state exact
  concrete bounds in terms of `F.naorReingoldToDDHDistinguisher inLen adversary`, together with
  zero-width (`inLen n = 0`) and zero-query (`q = 0`) boundary identities.
* **Conditional `Game.IndistinguishableWithin` transfer steps (`#4088`, `#5285`):**
  `indistinguishableWithin_wordRealGame_of_ddh_transfer`,
  `indistinguishableWithin_probRealGame_of_ddh_transfer`, and
  `indistinguishableWithin_probRealGame_qMin_transfer` are conditional algebraic helper steps taking
  caller-supplied `mapRes`, `qOf`, and admissibility assumption `hwithin` rather than self-contained
  concrete DDH reductions. Subject to `#5285`, resource predicates omitting finite-control state
  count, work-tape count, transition-table size, or description-size bounds permit per-parameter
  table-lookup witnesses, so computational instantiations must restrict machine/circuit
  descriptions alongside runtime budgets.
* **Concrete Leftover Hash Lemma hop:** `indistinguishableWithin_hashedGroupIdeal_ideal` lifts
  `advantage_naorReingoldHashedIdeal_le` into `Game.IndistinguishableWithin` with pointwise
  per-parameter group-order and encoding-length guards inside the resource predicate.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.WithinPRFQueries`: concrete query-budget
  predicate on Naor–Reingold PRF distinguishers.
* `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.expectedInvOrder`: setup-averaged inverse
  group order `(∑' d, setup n d * (F.order d)⁻¹).toNNReal`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.expectedInvOrder_le_of_order_ge`,
  `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.expectedInvOrder_pure`: concrete upper bound
  and deterministic-setup simplification for `expectedInvOrder`.
* `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.advantage_wordRealGame_eq_zero_of_inLen_eq_zero`,
  `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.advantage_wordRealGame_eq_zero_of_zero_queries`:
  degenerate zero-width and zero-query boundary identities.
* `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.advantage_wordRealGame_le_of_ddh`,
  `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.advantage_probRealGame_le_of_ddh`,
  `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.advantage_wordRealGame_le_two_mul_inLen`,
  `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.advantage_probRealGame_le_two_mul_inLen`:
  concrete single-reduction hybrid bounds with `dyadicSize (inLen n)` and `2 * inLen n` loss
  factors.
* `PrimeOrderGroupFamily.NaorReingold.indistinguishableWithin_wordRealGame_of_ddh_transfer`,
  `PrimeOrderGroupFamily.NaorReingold.indistinguishableWithin_probRealGame_of_ddh_transfer`,
  `PrimeOrderGroupFamily.NaorReingold.indistinguishableWithin_probRealGame_qMin_transfer`:
  conditional resource-parametric `Game.IndistinguishableWithin` DDH-to-PRF transfer steps.
* `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.indistinguishableWithin_hashedGroupIdeal_ideal`:
  concrete multi-query Leftover Hash Lemma `Game.IndistinguishableWithin` bound.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 8.10.4 (Theorem 8.11, p. 334), Section 10.5
  (Attack Game 10.6, Definition 10.8), and Section 10.11 (Exercises 10.4, 10.8, and 10.11,
  pp. 424–426).
* [M. Naor, O. Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
  Functions*][NaorReingold2004], Section 4.1 (Construction 4.1, Theorem 4.1, and Lemma 4.2).
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold

open Probability Probability.PMF Turing.MultiTapeTM
open scoped NNReal ENNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Concrete query-budget predicate and expected inverse group order -/

/-- Concrete query-budget predicate on a Naor–Reingold PRF adversary: on every group description
`d ∈ (setup n).support`, `adversary n (F.encDesc d)` makes at most `q` oracle queries. -/
@[expose] def WithinPRFQueries (setup : ℕ → PMF F.Desc) (n q : ℕ)
    (adversary : OracleDistinguisher) : Prop :=
  ∀ d ∈ (setup n).support, (adversary n (F.encDesc d)).IsQueryBounded q

/-- Setup-averaged inverse group order `(∑' d, setup n d * (F.order d)⁻¹).toNNReal`. -/
@[expose] noncomputable def expectedInvOrder (setup : ℕ → PMF F.Desc) (n : ℕ) : ℝ≥0 :=
  (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal

/-- If every group description supported by `setup n` has order at least `qMin > 0`, then
`expectedInvOrder F setup n ≤ (qMin : ℝ≥0)⁻¹`. -/
theorem expectedInvOrder_le_of_order_ge (setup : ℕ → PMF F.Desc) (n qMin : ℕ)
    (hq0 : 0 < qMin) (hq : ∀ d ∈ (setup n).support, qMin ≤ F.order d) :
    expectedInvOrder F setup n ≤ (qMin : ℝ≥0)⁻¹ := by
  unfold expectedInvOrder
  have hle : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≤ (qMin : ℝ≥0∞)⁻¹ := by
    calc ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹
        ≤ ∑' d, setup n d * (qMin : ℝ≥0∞)⁻¹ := by
          refine tsum_le_tsum fun d => ?_
          by_cases hd : setup n d = 0
          · simp [hd]
          · have hsupp : d ∈ (setup n).support := (PMF.mem_support_iff _ _).mpr hd
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hq d hsupp)
      _ = (qMin : ℝ≥0∞)⁻¹ := by rw [ENNReal.tsum_mul_right, (setup n).tsum_coe, one_mul]
  have htop : (qMin : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast hq0.ne')
  simpa only [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] using ENNReal.toNNReal_mono htop hle

/-- For a deterministic group schedule `setup k = PMF.pure (desc k)`,
`expectedInvOrder` equals `(F.order (desc n) : ℝ≥0)⁻¹`. -/
@[simp] theorem expectedInvOrder_pure (desc : ℕ → F.Desc) (n : ℕ) :
    expectedInvOrder F (fun k => PMF.pure (desc k)) n = (F.order (desc n) : ℝ≥0)⁻¹ := by
  simp [expectedInvOrder, PMF.pure_apply]

/-! ### Zero-width and zero-query boundary identities -/

private theorem naorReingoldWord_eq_ideal_at_zero (F : PrimeOrderGroupFamily)
    (d : F.Desc) (prog : WordOracleComp Unit Bool) {m : ℕ} (hm : m = 0) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α₀ =>
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun α =>
        OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle fun request =>
            PMF.pure (F.naorReingoldWordOracle d (F.naorReingoldEval d α₀ α) request.2)) prog) =
    ((PMF.uniformOfFintype (BitString m → ZMod (F.order d))).bind fun fn =>
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun request =>
          PMF.pure (F.naorReingoldWordOracle d (fun x => fn x • F.generator d) request.2))
        prog) := by
  subst hm
  let e : ZMod (F.order d) ≃ (BitString 0 → ZMod (F.order d)) :=
    (Equiv.funUnique (BitString 0) (ZMod (F.order d))).symm
  rw [← PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
  congr 1
  funext α₀
  have hfn (α : Fin 0 → ZMod (F.order d)) :
      F.naorReingoldEval d α₀ α = fun x => e α₀ x • F.generator d := by
    funext x
    simp [naorReingoldEval, e]
  simp_rw [hfn, PMF.bind_const]
  rfl

/-- When `inLen n = 0`, `naorReingoldWordRealGame` and `naorReingoldWordIdealGame` are identically
distributed, so the distinguishing advantage is `0`. -/
theorem advantage_wordRealGame_eq_zero_of_inLen_eq_zero (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) {n : ℕ} (h0 : inLen n = 0) :
    Game.advantage (F.naorReingoldWordRealGame setup inLen adversary n)
      (F.naorReingoldWordIdealGame setup inLen adversary n) = 0 := by
  suffices h : F.naorReingoldWordRealGame setup inLen adversary n =
      F.naorReingoldWordIdealGame setup inLen adversary n by rw [h, Game.advantage_self]
  unfold naorReingoldWordRealGame naorReingoldWordIdealGame
  simp only [PMF.monad_bind_eq_bind]
  congr 1
  funext d
  exact naorReingoldWord_eq_ideal_at_zero F d (adversary n (F.encDesc d)) h0

private theorem interpret_sumHandler_eq_of_isQueryBounded_zero {Operation α : Type}
    (h₁ h₂ : Operation × List Bool → PMF (List Bool))
    {prog : WordOracleComp Operation α} (h0 : prog.IsQueryBounded 0) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle h₁) prog =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle h₂) prog := by
  generalize hk : (0 : ℕ) = k at h0
  induction h0 with
  | pure a _ => simp [OracleComp.interpret_pure]
  | liftBind q cont rem _ ih =>
    cases q with
    | inl r =>
      simp only [Sum.elim_inl, Nat.add_zero] at hk
      change (ProbComp.unifOracle r).bind (fun x =>
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle h₁) (cont x)) =
        (ProbComp.unifOracle r).bind (fun x =>
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle h₂) (cont x))
      exact congrArg (PMF.bind (ProbComp.unifOracle r)) (funext fun x => ih x hk)
    | inr req =>
      simp only [Sum.elim_inr] at hk
      omega

/-- A zero-query adversary has exact distinguishing advantage `0` between
`naorReingoldWordRealGame` and `naorReingoldWordIdealGame`. -/
theorem advantage_wordRealGame_eq_zero_of_zero_queries (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ)
    (h0 : WithinPRFQueries F setup n 0 adversary) :
    Game.advantage (F.naorReingoldWordRealGame setup inLen adversary n)
      (F.naorReingoldWordIdealGame setup inLen adversary n) = 0 := by
  suffices h : F.naorReingoldWordRealGame setup inLen adversary n =
      F.naorReingoldWordIdealGame setup inLen adversary n by rw [h, Game.advantage_self]
  unfold naorReingoldWordRealGame naorReingoldWordIdealGame
  simp only [PMF.monad_bind_eq_bind]
  refine PMF.bind_congr_on_support _ _ _ fun d hd => ?_
  have hq := h0 d hd
  have hconst (fn : BitString (inLen n) → F.Carrier d) :
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun request =>
          PMF.pure (F.naorReingoldWordOracle d fn request.2)) (adversary n (F.encDesc d)) =
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun _ => PMF.pure [])
        (adversary n (F.encDesc d)) :=
    interpret_sumHandler_eq_of_isQueryBounded_zero _ _ hq
  simp_rw [hconst, PMF.bind_const]

/-! ### Concrete hybrid advantage bounds via `naorReingoldToDDHDistinguisher` -/

private theorem dyadic_le_two_mul {m : ℕ} (hm : 0 < m) : dyadicSize m ≤ 2 * m := by
  unfold dyadicSize
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hm.ne')

/-- **Concrete Naor–Reingold group-PRF advantage bound (ideal uniform keys)**: for any query count
`q` bounding `adversary` on `(setup n).support`, the PRF advantage is bounded by
`dyadicSize (inLen n) * (Adv_DDH + 2 * (inLen n + 2 * q) / 2 ^ n + expectedInvOrder F setup n)`. -/
theorem advantage_wordRealGame_le_of_ddh (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n q : ℕ)
    (hQ : WithinPRFQueries F setup n q adversary) :
    Game.advantage (F.naorReingoldWordRealGame setup inLen adversary n)
      (F.naorReingoldWordIdealGame setup inLen adversary n) ≤
      (dyadicSize (inLen n) : ℝ≥0) *
        (Game.advantage
          (F.ddhRealGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n)
          (F.ddhRandomGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n) +
          2 * (((inLen n + 2 * q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) +
          expectedInvOrder F setup n) := by
  refine F.advantage_naorReingoldWordGame_le_ideal setup inLen adversary n (fun _ => q) hQ
    fun d _ => ?_
  exact div_le_div_of_nonneg_left zero_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right n _))

/-- **Concrete Naor–Reingold group-PRF advantage bound (executable fair-coin keys)**: adds the
explicit key-sampling slack `(inLen n + 1) / 2 ^ n` for `naorReingoldProbRealGame`. -/
theorem advantage_probRealGame_le_of_ddh (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n q : ℕ)
    (hQ : WithinPRFQueries F setup n q adversary) :
    Game.advantage (F.naorReingoldProbRealGame setup inLen adversary n)
      (F.naorReingoldWordIdealGame setup inLen adversary n) ≤
      ((inLen n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n +
        (dyadicSize (inLen n) : ℝ≥0) *
          (Game.advantage
            (F.ddhRealGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n)
            (F.ddhRandomGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n) +
            2 * (((inLen n + 2 * q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) +
            expectedInvOrder F setup n) :=
  (Game.advantage_triangle _ (F.naorReingoldWordRealGame setup inLen adversary n) _).trans
    (add_le_add (F.advantage_naorReingoldProbRealGame_wordRealGame_le setup inLen adversary n)
      (advantage_wordRealGame_le_of_ddh F setup inLen adversary n q hQ))

/-- **Linear-in-`inLen n` concrete bound for `0 < inLen n` (ideal keys)**: replaces
`dyadicSize (inLen n)` by `2 * inLen n` for `naorReingoldWordRealGame`. -/
theorem advantage_wordRealGame_le_two_mul_inLen (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n q : ℕ) (hm : 0 < inLen n)
    (hQ : WithinPRFQueries F setup n q adversary) :
    Game.advantage (F.naorReingoldWordRealGame setup inLen adversary n)
      (F.naorReingoldWordIdealGame setup inLen adversary n) ≤
      (2 * inLen n : ℝ≥0) *
        (Game.advantage
          (F.ddhRealGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n)
          (F.ddhRandomGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n) +
          2 * (((inLen n + 2 * q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) +
          expectedInvOrder F setup n) := by
  refine (advantage_wordRealGame_le_of_ddh F setup inLen adversary n q hQ).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  exact_mod_cast dyadic_le_two_mul hm

/-- **Linear-in-`inLen n` concrete bound for `0 < inLen n` (executable fair-coin keys)**:
replaces `dyadicSize (inLen n)` by `2 * inLen n` for `naorReingoldProbRealGame`. -/
theorem advantage_probRealGame_le_two_mul_inLen (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n q : ℕ) (hm : 0 < inLen n)
    (hQ : WithinPRFQueries F setup n q adversary) :
    Game.advantage (F.naorReingoldProbRealGame setup inLen adversary n)
      (F.naorReingoldWordIdealGame setup inLen adversary n) ≤
      ((inLen n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n +
        (2 * inLen n : ℝ≥0) *
          (Game.advantage
            (F.ddhRealGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n)
            (F.ddhRandomGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n) +
            2 * (((inLen n + 2 * q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) +
            expectedInvOrder F setup n) := by
  refine (advantage_probRealGame_le_of_ddh F setup inLen adversary n q hQ).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ zero_le)
  exact_mod_cast dyadic_le_two_mul hm

/-! ### Conditional `Game.IndistinguishableWithin` transfers and LHL hop -/

/-- Conditional resource-parametric `Game.IndistinguishableWithin` DDH-to-PRF transfer step for
`naorReingoldWordRealGame` along caller-supplied `mapRes`, `qOf`, and admissibility assumption
`hwithin` — not a self-contained concrete security reduction (`#4088`, `#5285`). Under
`hwithin n r adv : WithinPRF n r adv → WithinPRFQueries F setup n (qOf n r) adv ∧
WithinDDH n (mapRes n r) (F.naorReingoldToDDHDistinguisher inLen adv)`, distinguishing
`naorReingoldWordRealGame` from `naorReingoldWordIdealGame` has advantage at most
`dyadicSize (inLen n) * (εDDH n (mapRes n r) + 2 * (inLen n + 2 * qOf n r) / 2 ^ n +
expectedInvOrder F setup n)`. -/
theorem indistinguishableWithin_wordRealGame_of_ddh_transfer
    {DDHResource PRFResource : Type*}
    (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    {WithinDDH : ℕ → DDHResource → F.DDHDistinguisher → Prop}
    {WithinPRF : ℕ → PRFResource → OracleDistinguisher → Prop}
    {εDDH : ℕ → DDHResource → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      WithinDDH εDDH)
    (mapRes : ℕ → PRFResource → DDHResource) (qOf : ℕ → PRFResource → ℕ)
    (hwithin : ∀ n r (adv : OracleDistinguisher), WithinPRF n r adv →
      WithinPRFQueries F setup n (qOf n r) adv ∧
        WithinDDH n (mapRes n r) (F.naorReingoldToDDHDistinguisher inLen adv)) :
    Game.IndistinguishableWithin
      (F.naorReingoldWordRealGame setup inLen)
      (F.naorReingoldWordIdealGame setup inLen)
      WithinPRF
      (fun n r => (dyadicSize (inLen n) : ℝ≥0) *
        (εDDH n (mapRes n r) +
          2 * (((inLen n + 2 * qOf n r : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) +
          expectedInvOrder F setup n)) := by
  intro n r adv hw
  obtain ⟨hq, hred⟩ := hwithin n r adv hw
  refine (advantage_wordRealGame_le_of_ddh F setup inLen adv n (qOf n r) hq).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact add_le_add (add_le_add (hDDH n (mapRes n r) _ hred) le_rfl) le_rfl

/-- Conditional resource-parametric `Game.IndistinguishableWithin` DDH-to-PRF transfer step for
`naorReingoldProbRealGame` along caller-supplied `mapRes`, `qOf`, and admissibility assumption
`hwithin` (`#4088`, `#5285`). -/
theorem indistinguishableWithin_probRealGame_of_ddh_transfer
    {DDHResource PRFResource : Type*}
    (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    {WithinDDH : ℕ → DDHResource → F.DDHDistinguisher → Prop}
    {WithinPRF : ℕ → PRFResource → OracleDistinguisher → Prop}
    {εDDH : ℕ → DDHResource → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      WithinDDH εDDH)
    (mapRes : ℕ → PRFResource → DDHResource) (qOf : ℕ → PRFResource → ℕ)
    (hwithin : ∀ n r (adv : OracleDistinguisher), WithinPRF n r adv →
      WithinPRFQueries F setup n (qOf n r) adv ∧
        WithinDDH n (mapRes n r) (F.naorReingoldToDDHDistinguisher inLen adv)) :
    Game.IndistinguishableWithin
      (F.naorReingoldProbRealGame setup inLen)
      (F.naorReingoldWordIdealGame setup inLen)
      WithinPRF
      (fun n r => ((inLen n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n +
        (dyadicSize (inLen n) : ℝ≥0) *
          (εDDH n (mapRes n r) +
            2 * (((inLen n + 2 * qOf n r : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) +
            expectedInvOrder F setup n)) := by
  intro n r adv hw
  obtain ⟨hq, hred⟩ := hwithin n r adv hw
  refine (advantage_probRealGame_le_of_ddh F setup inLen adv n (qOf n r) hq).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le)
  exact add_le_add (add_le_add (hDDH n (mapRes n r) _ hred) le_rfl) le_rfl

/-- Conditional resource-parametric `Game.IndistinguishableWithin` DDH-to-PRF transfer step for
`naorReingoldProbRealGame` with explicit `2 * inLen n` factor and prime-order lower bound
`qMin n` (`#4088`, `#5285`), enforcing `0 < inLen n`, `0 < qMin n`, and `qMin n ≤ F.order d` on
`(setup n).support` pointwise at each `n`. -/
theorem indistinguishableWithin_probRealGame_qMin_transfer
    {DDHResource PRFResource : Type*}
    (setup : ℕ → PMF F.Desc) (inLen qMin : ℕ → ℕ)
    {WithinDDH : ℕ → DDHResource → F.DDHDistinguisher → Prop}
    {WithinPRF : ℕ → PRFResource → OracleDistinguisher → Prop}
    {εDDH : ℕ → DDHResource → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      WithinDDH εDDH)
    (mapRes : ℕ → PRFResource → DDHResource) (qOf : ℕ → PRFResource → ℕ)
    (hwithin : ∀ n r (adv : OracleDistinguisher), WithinPRF n r adv →
      0 < inLen n ∧ 0 < qMin n ∧ (∀ d ∈ (setup n).support, qMin n ≤ F.order d) ∧
        WithinPRFQueries F setup n (qOf n r) adv ∧
        WithinDDH n (mapRes n r) (F.naorReingoldToDDHDistinguisher inLen adv)) :
    Game.IndistinguishableWithin
      (F.naorReingoldProbRealGame setup inLen)
      (F.naorReingoldWordIdealGame setup inLen)
      WithinPRF
      (fun n r => ((inLen n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n +
        (2 * inLen n : ℝ≥0) *
          (εDDH n (mapRes n r) +
            2 * (((inLen n + 2 * qOf n r : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) +
            (qMin n : ℝ≥0)⁻¹)) := by
  intro n r adv hw
  obtain ⟨hm, hq0, hq, hqAdv, hred⟩ := hwithin n r adv hw
  refine (advantage_probRealGame_le_two_mul_inLen F setup inLen adv n (qOf n r) hm hqAdv).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le)
  exact add_le_add (add_le_add (hDDH n (mapRes n r) _ hred) le_rfl)
    (expectedInvOrder_le_of_order_ge F setup n (qMin n) hq0 hq)

/-- **Concrete multi-query Leftover Hash Lemma hop (`Game.IndistinguishableWithin`)**: replacing
hashed random group elements (`naorReingoldHashedGroupIdealGame`) by a uniform random bit-string
function (`naorReingoldHashedIdealGame`) incurs advantage at most
`q * (√(2 ^ (outLen n) / qMin n) / 2)`, with per-parameter positivity, encoding-length, and
group-order guards verified pointwise at `n`. -/
theorem indistinguishableWithin_hashedGroupIdeal_ideal
    (setup : ℕ → PMF F.Desc) (inLen outLen qMin : ℕ → ℕ) (bound : F.Desc → ℕ) :
    Game.IndistinguishableWithin
      (F.naorReingoldHashedGroupIdealGame setup inLen outLen bound)
      (F.naorReingoldHashedIdealGame setup inLen outLen bound)
      (fun n q adv =>
        0 < qMin n ∧
        (∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d) ∧
        (∀ d ∈ (setup n).support, qMin n ≤ F.order d) ∧
        ∀ d ∈ (setup n).support, ∀ seed : BitString (outLen n * (2 * bound d + 1)),
          (adv n (F.withSeed.encDesc (d, List.ofFn seed))).IsQueryBounded q)
      (fun n q => (q : ℝ≥0) * (NNReal.sqrt ((2 : ℝ≥0) ^ (outLen n) / (qMin n : ℝ≥0)) / 2)) :=
  fun n q adv ⟨hq0, hbound, hq, hQ⟩ =>
    F.advantage_naorReingoldHashedIdeal_le setup inLen outLen bound adv n q (qMin n)
      hq0 hbound hq hQ

end Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold
