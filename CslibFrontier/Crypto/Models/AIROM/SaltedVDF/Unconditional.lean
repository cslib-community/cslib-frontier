/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Bool
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Unconditional `BF-ROM` Prime-Divisor and Zero-Query Soundness Bounds for Salted VDF

Proves unconditional `(P, T)`-`BF-ROM` upper bounds for salted Wesolowski VDFs by combining
`OracleComp.latchHandler` (`CslibFrontier.Languages.Probabilistic.Oracle.Latch`),
`ProbOracleComp.simulateState` (`CslibFrontier.Languages.Probabilistic.Oracle.SimulateState`),
`Cslib.Probability.PMF.map_true_mono` (`CslibFrontier.Probability.PMF.Bool`), and cylinder
acceptance induction (`cylinderAcc` / `SaltedSlice.cylinderAcc_sample_unif_eq`):

* Any `T`-query program running against a `P`-bit-fixing oracle triggers a `<= D`-bad salt-`a`
  challenge on some query (`saltedVdfAnyBadExperiment`) with probability at most
  `P / |Salt| + T * D / |Chall|`.
* Consequently, any `T`-query prover hits a prime challenge `l = lOf (H (a, s))` dividing
  `orderOf (y * (x ^ (2 ^ t))^-1)` (`saltedVdfDivisorHitExperiment`) with probability at most
  `P / |Salt| + (T + 1) * Nat.log 2 |G| / |Chall|` (tightening to `P / |Salt| + (T + 1) / |Chall|`
  when `|G|` is prime).
* For zero-RO-query (`T = 0`) provers under `2 ^ (steps time) < lOf c < orderOf g` (`g != 1`),
  adaptive group soundness (`saltedVdfSoundnessExperiment`) holds unconditionally with error at
  most `P / |Salt| + 1 / |Chall|`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfAnyBadCheck`,
  `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfAnyBadExperiment`: sticky-latch experiment recording
  whether any salt-`a` random-oracle query satisfies `bad`.

## Main results

* `Cslib.Crypto.AIROM.SaltedVDF.bfrom_saltedVdfAnyBad_le`: generic unconditional `BF-ROM`
  bad-challenge latching bound `P / |Salt| + T * D / |Chall|`.
* `Cslib.Crypto.AIROM.SaltedVDF.bfrom_saltedVdfDivisorHit_le`,
  `Cslib.Crypto.AIROM.SaltedVDF.bfrom_saltedVdfDivisorHit_le_of_prime_card`: unconditional
  `BF-ROM` prime-challenge order-divisor bounds.
* `Cslib.Crypto.AIROM.SaltedVDF.bfrom_saltedVdfSoundness_zero_queries_le`,
  `Cslib.Crypto.AIROM.SaltedVDF.bfrom_saltedVdfSoundness_zero_queries_le_of_prime_card`:
  unconditional `BF-ROM` zero-RO-query group soundness bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedVDF

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Sticky-Latch Bad-Challenge Hitting Engine -/

section LatchBad

variable {Salt G Time Chall : Type}

/-- Run `p` while latching `true` via `OracleComp.latchHandler` and `ProbOracleComp.simulateState`
whenever any salt-`a` oracle query `(a, s)` receives a reply `c` with `bad s c = true`. -/
@[expose] public def saltedVdfAnyBadCheck [DecidableEq Salt]
    (bad : VdfStatement G Time → Chall → Bool) (a : Salt) {α : Type}
    (p : ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) α) :
    ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) Bool :=
  Prod.snd <$>
    (ProbOracleComp.simulateState
      (OracleComp.latchHandler
        (ProbOracleComp.query (spec := fun _ : SaltedVdfDomain Salt G Time => Chall))
        (fun q c => decide (q.1 = a) && bad q.2 c))
      p).run false

/-- Uniform-salt `BF-ROM` experiment checking whether `B a` makes any salt-`a` query satisfying
`bad`. -/
@[expose] public noncomputable def saltedVdfAnyBadExperiment
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] {α : Type}
    (bad : VdfStatement G Time → Chall → Bool)
    (B : Salt → ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) α) :
    ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedVdfAnyBadCheck bad a (B a)

private def NoBad (a : Salt) (bad : VdfStatement G Time → Chall → Bool)
    (J : Finset (SaltedVdfDomain Salt G Time)) (z : SaltedVdfDomain Salt G Time → Chall) : Prop :=
  ∀ u ∈ J, u.1 = a → bad u.2 (z u) = false

private theorem noBad_insert [DecidableEq Salt] [DecidableEq G] [DecidableEq Time]
    {a : Salt} {bad : VdfStatement G Time → Chall → Bool}
    {J : Finset (SaltedVdfDomain Salt G Time)} {z : SaltedVdfDomain Salt G Time → Chall}
    (hz : NoBad a bad J z) {q : SaltedVdfDomain Salt G Time} (hqJ : q ∉ J) {c : Chall}
    (hc : q.1 = a → bad q.2 c = false) :
    NoBad a bad (insert q J) (Function.update z q c) := by
  intro u hu hua
  rcases Finset.mem_insert.mp hu with rfl | huJ
  · simpa using hc hua
  · have hne : u ≠ q := fun h => hqJ (h ▸ huJ)
    simpa [Function.update_of_ne hne] using hz u huJ hua

private theorem saltedVdfAnyBadCheck_inl [DecidableEq Salt] {α : Type}
    (bad : VdfStatement G Time → Chall → Bool) (a : Salt) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) α) :
    saltedVdfAnyBadCheck bad a (OracleComp.query (Sum.inl m) >>= cont) =
      OracleComp.query (Sum.inl m) >>= fun i => saltedVdfAnyBadCheck bad a (cont i) := by
  have hsample : ProbOracleComp.sample (spec := fun _ : SaltedVdfDomain Salt G Time => Chall)
      (ProbComp.unifFin m) = OracleComp.query (Sum.inl m) := by
    simp [ProbOracleComp.sample, ProbComp.unifFin, OracleComp.substitute_query]
  rw [← hsample]
  simp only [saltedVdfAnyBadCheck, simulateState_bind, simulateState_sample, StateT.run_bind,
    StateT.run_lift, map_eq_pure_bind, bind_assoc, pure_bind]

private theorem saltedVdfAnyBadCheck_inr [DecidableEq Salt] {α : Type}
    (bad : VdfStatement G Time → Chall → Bool) (a : Salt) (q : SaltedVdfDomain Salt G Time)
    (cont : Chall → ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) α) :
    saltedVdfAnyBadCheck bad a (OracleComp.query (Sum.inr q) >>= cont) =
      OracleComp.query (Sum.inr q) >>= fun c =>
        Prod.snd <$> (simulateState
          (OracleComp.latchHandler
            (ProbOracleComp.query (spec := fun _ : SaltedVdfDomain Salt G Time => Chall))
            (fun q c => decide (q.1 = a) && bad q.2 c))
          (cont c)).run (decide (q.1 = a) && bad q.2 c) := by
  change Prod.snd <$> (simulateState _
    (ProbOracleComp.query (spec := fun _ : SaltedVdfDomain Salt G Time => Chall) q >>= cont)).run
      false = _
  simp only [simulateState_bind, simulateState_query, StateT.run_bind, map_eq_pure_bind,
    bind_assoc]
  rfl

private theorem cylinderAcc_query_noBad_le
    [Fintype Salt] [DecidableEq Salt] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time] [Fintype Chall] [Nonempty Chall] [DecidableEq Chall]
    {P D m : ℕ} {α : Type}
    (O : BitFixingOracle (SaltedVdfDomain Salt G Time) Chall P) {a : Salt}
    {bad : VdfStatement G Time → Chall → Bool}
    (hbad : ∀ s, (Finset.univ.filter fun c : Chall => bad s c = true).card ≤ D)
    {J : Finset (SaltedVdfDomain Salt G Time)} (hJI : Disjoint J O.fixed)
    {z : SaltedVdfDomain Salt G Time → Chall} (hz : NoBad a bad J z)
    {q : SaltedVdfDomain Salt G Time} (hqI : q ∉ O.fixed)
    (cont : Chall → ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) α)
    (ih : ∀ c, ∀ J' : Finset (SaltedVdfDomain Salt G Time), Disjoint J' O.fixed →
      ∀ z', NoBad a bad J' z' →
      cylinderAcc O.toPMF J' z' (saltedVdfAnyBadCheck bad a (cont c)) ≤
        ((m * D : ℕ) : ℝ) / (Fintype.card Chall : ℝ) ^ (J'.card + 1)) :
    cylinderAcc O.toPMF J z
        (saltedVdfAnyBadCheck bad a (OracleComp.query (Sum.inr q) >>= cont)) ≤
      (((m + 1) * D : ℕ) : ℝ) / (Fintype.card Chall : ℝ) ^ (J.card + 1) := by
  have hN : (0 : ℝ) < Fintype.card Chall := by exact_mod_cast Fintype.card_pos (α := Chall)
  rw [saltedVdfAnyBadCheck_inr]
  by_cases hqJ : q ∈ J
  · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
    have hbf : (decide (q.1 = a) && bad q.2 (z q)) = false := by
      by_cases hqa : q.1 = a
      · simp [hqa, hz q hqJ hqa]
      · simp [hqa]
    rw [hbf]
    exact (ih (z q) J hJI z hz).trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.mul_le_mul_right D (Nat.le_succ m)) (by positivity))
  · have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
    have hcard : (insert q J).card = J.card + 1 := Finset.card_insert_of_notMem hqJ
    set Bad := Finset.univ.filter fun c : Chall => (decide (q.1 = a) && bad q.2 c) = true
    have hBad : (Bad.card : ℝ) ≤ (D : ℝ) := by
      by_cases hqa : q.1 = a
      · exact_mod_cast (by simpa only [Bad, hqa, decide_true, Bool.true_and] using hbad q.2 :
          Bad.card ≤ D)
      · simp [Bad, hqa]
    rw [cylinderAcc_split_coord O.toPMF z hqJ]
    refine (Finset.sum_le_sum (g := fun c =>
        (if c ∈ Bad then 1 / (Fintype.card Chall : ℝ) ^ (J.card + 1) else 0) +
          ((m * D : ℕ) : ℝ) / (Fintype.card Chall : ℝ) ^ (J.card + 1 + 1)) fun c _ => ?_).trans ?_
    · by_cases hc : c ∈ Bad
      · rw [ite_eq_left hc]
        refine (cylinderAcc_le_cylinder O.toPMF (insert q J) (Function.update z q c) _).trans ?_
        rw [O.toPMF_cylinder_toReal hJI', hcard]
        exact le_add_of_le_of_nonneg le_rfl (by positivity)
      · have hbf : (decide (q.1 = a) && bad q.2 c) = false :=
          Bool.eq_false_iff.mpr fun h => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [ite_eq_right hc, zero_add, hbf]
        simpa only [hcard, saltedVdfAnyBadCheck] using ih c (insert q J) hJI' _
          (noBad_insert hz hqJ fun hqa => by simpa [hqa] using hbf)
    · rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul,
        show (Bad.card : ℝ) * (1 / (Fintype.card Chall : ℝ) ^ (J.card + 1)) +
          (Fintype.card Chall : ℝ) *
            (((m * D : ℕ) : ℝ) / (Fintype.card Chall : ℝ) ^ (J.card + 1 + 1)) =
          ((Bad.card : ℝ) + ((m * D : ℕ) : ℝ)) / (Fintype.card Chall : ℝ) ^ (J.card + 1) by
            rw [pow_succ _ (J.card + 1)]
            field_simp [hN.ne'],
        Nat.add_mul, one_mul, Nat.cast_add, add_comm ((m * D : ℕ) : ℝ)]
      gcongr

private theorem cylinderAcc_saltedVdfAnyBadCheck_le
    [Fintype Salt] [DecidableEq Salt] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time] [Fintype Chall] [Nonempty Chall] [DecidableEq Chall]
    {P D k : ℕ} {α : Type}
    (O : BitFixingOracle (SaltedVdfDomain Salt G Time) Chall P) {a : Salt}
    (hfa : ∀ u ∈ O.fixed, u.1 ≠ a)
    {bad : VdfStatement G Time → Chall → Bool}
    (hbad : ∀ s, (Finset.univ.filter fun c : Chall => bad s c = true).card ≤ D)
    {p : ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) α}
    (hp : p.IsQueryBounded k) :
    ∀ J : Finset (SaltedVdfDomain Salt G Time), Disjoint J O.fixed →
      ∀ z : SaltedVdfDomain Salt G Time → Chall, NoBad a bad J z →
        cylinderAcc O.toPMF J z (saltedVdfAnyBadCheck bad a p) ≤
          ((k * D : ℕ) : ℝ) / (Fintype.card Chall : ℝ) ^ (J.card + 1) := by
  induction hp with
  | pure v _ =>
    intro J _ z _
    simp only [saltedVdfAnyBadCheck, simulateState_pure, StateT.run_pure, map_pure,
      cylinderAcc_pure_false]
    positivity
  | liftBind q cont m _ ih =>
    intro J hJI z hz
    cases q with
    | inl n =>
      rw [saltedVdfAnyBadCheck_inl, cylinderAcc_query_inl]
      simp only [Sum.elim_inl, add_zero]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ih i J hJI z hz)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    | inr q =>
      simp only [Sum.elim_inr]
      by_cases hqI : q ∈ O.fixed
      · rw [saltedVdfAnyBadCheck_inr, cylinderAcc_query_inr_fixed O.toPMF J z
          (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI]
        simp only [hfa q hqI, decide_false, Bool.false_and]
        exact (ih _ J hJI z hz).trans (div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.mul_le_mul_right D (Nat.le_succ m)) (by positivity))
      · exact cylinderAcc_query_noBad_le O hbad hJI hz hqI cont ih

/-- **Generic `BF-ROM` Bad-Challenge Latching Bound.** Against any `P`-bit-fixing oracle `O`, a
`T`-query program `B a` given a uniform salt `a <- Salt` makes any salt-`a` query satisfying a
`<= D`-dense predicate `bad` with probability at most `P / |Salt| + T * D / |Chall|`. Valid for
all `P, T, D : Nat` and `|Salt| >= 1`. -/
public theorem bfrom_saltedVdfAnyBad_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] [Fintype Time] [DecidableEq Time]
    [Fintype Chall] [Nonempty Chall] {P T D : ℕ} {α : Type}
    (O : BitFixingOracle (SaltedVdfDomain Salt G Time) Chall P)
    (bad : VdfStatement G Time → Chall → Bool)
    (hbad : ∀ s, (Finset.univ.filter fun c : Chall => bad s c = true).card ≤ D)
    (B : Salt → ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) α)
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedVdfAnyBadExperiment bad) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T * D : ℕ) : ℝ) / (Fintype.card Chall : ℝ) := by
  classical
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  rw [Game.coe_succProbability, bfromGame, ← cylinderAcc_empty O.toPMF O.vals,
    saltedVdfAnyBadExperiment, cylinderAcc_sample_unif_eq]
  have hterm (a : Salt) :
      cylinderAcc O.toPMF ∅ O.vals (saltedVdfAnyBadCheck bad a (B a)) ≤
        (if a ∈ badSalts then (1 : ℝ) else 0) + ((T * D : ℕ) : ℝ) / (Fintype.card Chall : ℝ) := by
    by_cases ha : a ∈ badSalts
    · rw [ite_eq_left ha, cylinderAcc_empty]
      exact (Probability.PMF.toReal_apply_le_one _ _).trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right ha, zero_add]
      have hfa : ∀ u ∈ O.fixed, u.1 ≠ a := fun u hu h => ha (Finset.mem_image.mpr ⟨u, hu, h⟩)
      simpa using cylinderAcc_saltedVdfAnyBadCheck_le O hfa hbad (hB a) ∅
        (Finset.disjoint_empty_left _) O.vals (by simp [NoBad])
  have hS_ne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a) (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_add,
    inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hS_ne, one_mul]
  gcongr
  exact_mod_cast Finset.card_image_le.trans O.card_le

private theorem prob_queryCheck_le_anyBad [DecidableEq Salt]
    (bad : VdfStatement G Time → Chall → Bool) (a : Salt)
    (H : SaltedVdfDomain Salt G Time → Chall)
    (p : ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) (VdfClaim G Time)) :
    Pr[(p >>= fun claim => ProbOracleComp.query (a, claim.stmt) >>= fun c =>
        pure (bad claim.stmt c)).run fun q => pure (H q)] ≤
      Pr[(saltedVdfAnyBadCheck bad a (p >>= fun claim =>
          ProbOracleComp.query (a, claim.stmt) >>= fun c =>
            pure (bad claim.stmt c))).run fun q => pure (H q)] := by
  let prog := p >>= fun claim =>
    ProbOracleComp.query (a, claim.stmt) >>= fun c => pure (bad claim.stmt c)
  let hdet : SaltedVdfDomain Salt G Time → PMF Chall := fun q => PMF.pure (H q)
  let bpred : SaltedVdfDomain Salt G Time → Chall → Bool := fun q c => decide (q.1 = a) && bad q.2 c
  let μ := ProbOracleComp.runWith (OracleComp.latchHandler hdet bpred) prog false
  have hrun_latch : ProbComp.eval ((saltedVdfAnyBadCheck bad a prog).run fun q => pure (H q)) =
      μ.map Prod.snd := by
    unfold saltedVdfAnyBadCheck
    rw [run_map, ProbComp.eval_map, run_simulateState, eval_runState]
    congr 1
    refine congrArg (fun f => ProbOracleComp.runWith f prog false) ?_
    funext q b
    simp [hdet, bpred, OracleComp.latchHandler_apply, StateT.run, run_map, run_query,
      ProbComp.eval_pure]
  have hrun_fst : ProbComp.eval (prog.run fun q => pure (H q)) = μ.map Prod.fst := by
    rw [runWith_latchHandler_map_fst, eval_run]
    simp [OracleComp.interpret, hdet]
  rw [hrun_fst, hrun_latch]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    (Probability.PMF.map_true_mono μ fun x hx hfst => ?_)
  rcases x with ⟨res, flg⟩
  dsimp only at hfst ⊢
  subst hfst
  have hstep : μ = (ProbOracleComp.runWith (OracleComp.latchHandler hdet bpred) p false).bind
      fun (claim, b1) => PMF.pure (bad claim.stmt (H (a, claim.stmt)),
        b1 || (decide (a = a) && bad claim.stmt (H (a, claim.stmt)))) := by
    dsimp only [μ, prog]
    simp only [runWith_bind, runWith_query, runWith_pure, OracleComp.latchHandler_apply, hdet,
      bpred, PMF.monad_map_eq_map, PMF.pure_map, PMF.pure_bind]
  rw [hstep, PMF.mem_support_bind_iff] at hx
  obtain ⟨⟨claim, b1⟩, _, hmem⟩ := hx
  rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨hbad, hflg⟩
  rw [hflg, ← hbad]
  simp

/-! ### Unconditional Prime-Challenge Order-Divisor Bounds -/

/-- **Unconditional `BF-ROM` Prime-Challenge Non-Divisor Bound.** For an injective prime-challenge
map `lOf : Chall -> Nat`, any `T`-query adversary in `(P, T)`-`BF-ROM` outputs a cheating statement
`(x, y, time)` with `y != vdfEval x (steps time)` whose Fiat-Shamir prime challenge
`lOf (H (a, (x, y, time)))` divides `orderOf (y * (vdfEval x (steps time))^-1)` with probability at
most `P / |Salt| + (T + 1) * Nat.log 2 |G| / |Chall|`. Valid for all `P, T` and `|Salt| >= 1`. -/
public theorem bfrom_saltedVdfDivisorHit_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time] [Fintype Chall] [Nonempty Chall] {P T : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    (hinj : Function.Injective lOf) (hprime : ∀ c, (lOf c).Prime)
    (O : BitFixingOracle (SaltedVdfDomain Salt G Time) Chall P)
    (B : SaltedVdfOnline Salt G Time Chall) (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedVdfDivisorHitExperiment steps lOf) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (((T + 1) * Nat.log 2 (Fintype.card G) : ℕ) : ℝ) / (Fintype.card Chall : ℝ) := by
  let bad : VdfStatement G Time → Chall → Bool := fun s c =>
    let t := steps s.time
    decide (s.y ≠ vdfEval s.x t ∧ lOf c ∣ orderOf (s.y * (vdfEval s.x t)⁻¹))
  have hbad (s : VdfStatement G Time) :
      (Finset.univ.filter fun c : Chall => bad s c = true).card ≤ Nat.log 2 (Fintype.card G) := by
    by_cases hne : s.y ≠ vdfEval s.x (steps s.time)
    · have hsub : (Finset.univ.filter fun c : Chall => bad s c = true) ⊆
          Finset.univ.filter fun c : Chall =>
            lOf c ∣ orderOf (s.y * (vdfEval s.x (steps s.time))⁻¹) := fun c hc => by
        have hbc := (Finset.mem_filter.mp hc).2
        simp only [bad, decide_eq_true_eq] at hbc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc.2⟩
      have hord_pos : 1 ≤ orderOf (s.y * (vdfEval s.x (steps s.time))⁻¹) := orderOf_pos _
      have hord_le : orderOf (s.y * (vdfEval s.x (steps s.time))⁻¹) ≤ Fintype.card G :=
        Nat.le_of_dvd Fintype.card_pos orderOf_dvd_card
      exact (Finset.card_le_card hsub).trans
        ((card_prime_divisors_le_log2 lOf hinj hprime hord_pos).trans (Nat.log_mono_right hord_le))
    · have hempty : (Finset.univ.filter fun c : Chall => bad s c = true) = ∅ := by
        ext c
        simp [bad, hne]
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  let B' : Salt → ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) Bool :=
    fun a => saltedVdfDivisorHitCheck steps lOf a (B a)
  have hB' (a : Salt) : (B' a).IsQueryBounded (T + 1) :=
    ((hB a).bind fun claim =>
      (IsQueryBounded.query (a, claim.stmt)).bind fun _ => .pure _ 0).mono (by omega)
  have hle : (Game.succProbability (bfromGame O (saltedVdfDivisorHitExperiment steps lOf) B) : ℝ) ≤
      (Game.succProbability (bfromGame O (saltedVdfAnyBadExperiment bad) B') : ℝ) := by
    rw [Game.coe_succProbability, Game.coe_succProbability, bfromGame, bfromGame, evalAgainstOracle,
      evalAgainstOracle, Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal]
    refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    simp only [saltedVdfDivisorHitExperiment, saltedVdfAnyBadExperiment, run_bind, run_sample,
      ProbComp.probability_bind, ProbComp.eval_uniform]
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact prob_queryCheck_le_anyBad bad a H (B a)
  exact hle.trans (bfrom_saltedVdfAnyBad_le O bad hbad B' hB')

/-- **Prime-Order Specialization.** When `|G|` is prime, every nontrivial `u != 1` has `orderOf u =
|G|`, so at most one injective prime challenge divides `orderOf u`, tightening the unconditional
`BF-ROM` bound to `P / |Salt| + (T + 1) / |Chall|`. -/
public theorem bfrom_saltedVdfDivisorHit_le_of_prime_card
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time] [Fintype Chall] [Nonempty Chall] {P T : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    (hinj : Function.Injective lOf) (hprime : ∀ c, (lOf c).Prime)
    (hpG : Nat.Prime (Fintype.card G))
    (O : BitFixingOracle (SaltedVdfDomain Salt G Time) Chall P)
    (B : SaltedVdfOnline Salt G Time Chall) (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedVdfDivisorHitExperiment steps lOf) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card Chall : ℝ) := by
  let bad : VdfStatement G Time → Chall → Bool := fun s c =>
    let t := steps s.time
    decide (s.y ≠ vdfEval s.x t ∧ lOf c ∣ orderOf (s.y * (vdfEval s.x t)⁻¹))
  have hbad (s : VdfStatement G Time) :
      (Finset.univ.filter fun c : Chall => bad s c = true).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => hinj ?_
    have h₁ : s.y ≠ vdfEval s.x (steps s.time) ∧
        lOf c₁ ∣ orderOf (s.y * (vdfEval s.x (steps s.time))⁻¹) := by
      simpa [bad] using (Finset.mem_filter.mp hc₁).2
    have h₂ : s.y ≠ vdfEval s.x (steps s.time) ∧
        lOf c₂ ∣ orderOf (s.y * (vdfEval s.x (steps s.time))⁻¹) := by
      simpa [bad] using (Finset.mem_filter.mp hc₂).2
    have hu : s.y * (vdfEval s.x (steps s.time))⁻¹ ≠ 1 := fun h => h₁.1 (mul_inv_eq_one.mp h)
    have hord := orderOf_eq_card_of_prime hpG hu
    have heq₁ : lOf c₁ = Fintype.card G :=
      (hpG.eq_one_or_self_of_dvd _ (hord ▸ h₁.2)).resolve_left (hprime c₁).ne_one
    have heq₂ : lOf c₂ = Fintype.card G :=
      (hpG.eq_one_or_self_of_dvd _ (hord ▸ h₂.2)).resolve_left (hprime c₂).ne_one
    exact heq₁.trans heq₂.symm
  let B' : Salt → ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) Bool :=
    fun a => saltedVdfDivisorHitCheck steps lOf a (B a)
  have hB' (a : Salt) : (B' a).IsQueryBounded (T + 1) :=
    ((hB a).bind fun claim =>
      (IsQueryBounded.query (a, claim.stmt)).bind fun _ => .pure _ 0).mono (by omega)
  have hle : (Game.succProbability (bfromGame O (saltedVdfDivisorHitExperiment steps lOf) B) : ℝ) ≤
      (Game.succProbability (bfromGame O (saltedVdfAnyBadExperiment bad) B') : ℝ) := by
    rw [Game.coe_succProbability, Game.coe_succProbability, bfromGame, bfromGame, evalAgainstOracle,
      evalAgainstOracle, Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal]
    refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    simp only [saltedVdfDivisorHitExperiment, saltedVdfAnyBadExperiment, run_bind, run_sample,
      ProbComp.probability_bind, ProbComp.eval_uniform]
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact prob_queryCheck_le_anyBad bad a H (B a)
  simpa only [mul_one] using hle.trans (bfrom_saltedVdfAnyBad_le O bad hbad B' hB')

/-! ### Unconditional Zero-Query (`T = 0`) Group Soundness Bounds -/

private theorem cylinderAcc_zero_query_soundness_le
    [Fintype Salt] [DecidableEq Salt] [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time] [Fintype Chall] [Nonempty Chall] [DecidableEq Chall] {P : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ) (hinj : Function.Injective lOf)
    (hgt : ∀ time : Time, ∀ c : Chall, 2 ^ steps time < lOf c)
    (hlt : ∀ g : G, g ≠ 1 → ∀ c : Chall, lOf c < orderOf g)
    (O : BitFixingOracle (SaltedVdfDomain Salt G Time) Chall P) {a : Salt}
    (hfa : ∀ u ∈ O.fixed, u.1 ≠ a)
    {p : ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) (VdfClaim G Time)}
    {k : ℕ} (hp : p.IsQueryBounded k) (hk : k = 0) :
    cylinderAcc O.toPMF ∅ O.vals (saltedVdfSoundnessCheck steps lOf a p) ≤
      1 / (Fintype.card Chall : ℝ) := by
  induction hp with
  | pure claim _ =>
    let q : SaltedVdfDomain Salt G Time := (a, claim.stmt)
    have hqI : q ∉ O.fixed := fun h => hfa q h rfl
    have hrew : saltedVdfSoundnessCheck steps lOf a (pure claim) =
        OracleComp.query (Sum.inr q) >>= fun c =>
          pure (decide (claim.stmt.y ≠ vdfEval claim.stmt.x (steps claim.stmt.time) ∧
            vdfVerify claim.stmt.x (steps claim.stmt.time) claim.stmt.y claim.proof (lOf c) =
              true)) := by
      simp [saltedVdfSoundnessCheck, ProbOracleComp.query, q]
    rw [hrew, cylinderAcc_split_coord O.toPMF O.vals (Finset.notMem_empty q)]
    have hJI' : Disjoint (insert q (∅ : Finset (SaltedVdfDomain Salt G Time))) O.fixed :=
      Finset.disjoint_insert_left.mpr ⟨hqI, Finset.disjoint_empty_left _⟩
    have hcyl (c : Chall) :
        Pr[O.toPMF, {H | ∀ x ∈ insert q (∅ : Finset (SaltedVdfDomain Salt G Time)),
            H x = Function.update O.vals q c x}] =
          1 / (Fintype.card Chall : ℝ) := by
      simpa using O.toPMF_cylinder_toReal hJI' (Function.update O.vals q c)
    by_cases hne : claim.stmt.y ≠ vdfEval claim.stmt.x (steps claim.stmt.time)
    · have hterm (c : Chall) :
          cylinderAcc O.toPMF (insert q ∅) (Function.update O.vals q c)
            (pure (decide (claim.stmt.y ≠ vdfEval claim.stmt.x (steps claim.stmt.time) ∧
              vdfVerify claim.stmt.x (steps claim.stmt.time) claim.stmt.y claim.proof (lOf c) =
                true))) =
            if vdfVerify claim.stmt.x (steps claim.stmt.time) claim.stmt.y claim.proof (lOf c) =
                true then 1 / (Fintype.card Chall : ℝ) else 0 := by
        by_cases hv : vdfVerify claim.stmt.x (steps claim.stmt.time) claim.stmt.y claim.proof
            (lOf c) = true
        · rw [decide_eq_true ⟨hne, hv⟩, ite_eq_left hv, cylinderAcc_pure_true]
          exact hcyl c
        · simp [hne, hv, cylinderAcc_pure_false]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter fun c : Chall =>
          vdfVerify claim.stmt.x (steps claim.stmt.time) claim.stmt.y claim.proof (lOf c) =
            true).card : ℝ) ≤ 1 := by
        exact_mod_cast card_vdfVerify_le_one_of_lt_orderOf lOf hinj hne (hgt claim.stmt.time) hlt
      exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (one_mul _)
    · simp only [hne, false_and, decide_false, cylinderAcc_pure_false, Finset.sum_const_zero]
      positivity
  | liftBind q cont m _ ih =>
    cases q with
    | inl n =>
      have hm0 : m = 0 := by simpa [Sum.elim_inl] using hk
      have hbind : saltedVdfSoundnessCheck steps lOf a (OracleComp.query (Sum.inl n) >>= cont) =
          OracleComp.query (Sum.inl n) >>= fun i =>
            saltedVdfSoundnessCheck steps lOf a (cont i) := by
        simp [saltedVdfSoundnessCheck, bind_assoc]
      rw [hbind, cylinderAcc_query_inl]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ih i hm0)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    | inr _ =>
      simp only [Sum.elim_inr] at hk
      omega

/-- **Unconditional `BF-ROM` Zero-RO-Query Group Soundness Bound.** Under `2 ^ (steps time) <
lOf c < orderOf g` (`g != 1`) and injective `lOf`, any zero-RO-query prover in `(P, 0)`-`BF-ROM`
cheats in `saltedVdfSoundnessExperiment` with probability at most `P / |Salt| + 1 / |Chall|`. -/
public theorem bfrom_saltedVdfSoundness_zero_queries_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time] [Fintype Chall] [Nonempty Chall] {P : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ) (hinj : Function.Injective lOf)
    (hgt : ∀ time : Time, ∀ c : Chall, 2 ^ steps time < lOf c)
    (hlt : ∀ g : G, g ≠ 1 → ∀ c : Chall, lOf c < orderOf g)
    (O : BitFixingOracle (SaltedVdfDomain Salt G Time) Chall P)
    (B : SaltedVdfOnline Salt G Time Chall) (hB : ∀ a, (B a).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (saltedVdfSoundnessExperiment steps lOf) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card Chall : ℝ) := by
  classical
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  rw [Game.coe_succProbability, bfromGame, ← cylinderAcc_empty O.toPMF O.vals,
    saltedVdfSoundnessExperiment, cylinderAcc_sample_unif_eq]
  have hterm (a : Salt) :
      cylinderAcc O.toPMF ∅ O.vals (saltedVdfSoundnessCheck steps lOf a (B a)) ≤
        (if a ∈ badSalts then (1 : ℝ) else 0) + 1 / (Fintype.card Chall : ℝ) := by
    by_cases ha : a ∈ badSalts
    · rw [ite_eq_left ha, cylinderAcc_empty]
      exact (Probability.PMF.toReal_apply_le_one _ _).trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right ha, zero_add]
      have hfa : ∀ u ∈ O.fixed, u.1 ≠ a := fun u hu h => ha (Finset.mem_image.mpr ⟨u, hu, h⟩)
      exact cylinderAcc_zero_query_soundness_le steps lOf hinj hgt hlt O hfa (hB a) rfl
  have hS_ne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a) (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_add,
    inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hS_ne, one_mul]
  gcongr
  exact_mod_cast Finset.card_image_le.trans O.card_le

/-- Prime-order specialization of `bfrom_saltedVdfSoundness_zero_queries_le`: when `|G|` is prime
and `2 ^ (steps time) < lOf c < |G|`, any `(P, 0)`-`BF-ROM` prover cheats with probability at most
`P / |Salt| + 1 / |Chall|`. -/
public theorem bfrom_saltedVdfSoundness_zero_queries_le_of_prime_card
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time] [Fintype Chall] [Nonempty Chall] {P : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ) (hinj : Function.Injective lOf)
    (hpG : Nat.Prime (Fintype.card G))
    (hgt : ∀ time : Time, ∀ c : Chall, 2 ^ steps time < lOf c)
    (hlt : ∀ c : Chall, lOf c < Fintype.card G)
    (O : BitFixingOracle (SaltedVdfDomain Salt G Time) Chall P)
    (B : SaltedVdfOnline Salt G Time Chall) (hB : ∀ a, (B a).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (saltedVdfSoundnessExperiment steps lOf) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card Chall : ℝ) :=
  bfrom_saltedVdfSoundness_zero_queries_le steps lOf hinj hgt
    (fun _ hg c => (orderOf_eq_card_of_prime hpG hg).symm ▸ hlt c) O B hB

end LatchBad

end Cslib.Crypto.AIROM.SaltedVDF
