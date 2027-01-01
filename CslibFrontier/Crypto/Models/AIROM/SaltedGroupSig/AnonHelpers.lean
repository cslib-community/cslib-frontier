/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Games
public import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Cylinder Reprogramming and Hit-Latch Helpers for Salted Group Signatures

This module provides reusable `ProbOracleComp` and `cylinderAcc` lemmas used to prove concrete
`BF-ROM` signer-anonymity bounds for salted random-oracle group signatures:

* `Cslib.Crypto.AIROM.SaltedGroupSig.NeverQueries`: structural predicate asserting that an oracle
  program never queries a given domain point `target`.
* `Cslib.Crypto.AIROM.SaltedGroupSig.cylinderAcc_insert_eq_of_neverQueries`: exact scaling of
  `cylinderAcc` when adding an unqueried, unfixed coordinate to the cylinder.
* `Cslib.Crypto.AIROM.SaltedGroupSig.cylinderAcc_sample_congr`,
  `Cslib.Crypto.AIROM.SaltedGroupSig.cylinderAcc_sample_map`: `ProbComp.eval`-extensionality
  under `cylinderAcc` (used to apply exact HVZK `spec.hvzk` inside a cylinder).
* `Cslib.Crypto.AIROM.SaltedGroupSig.abs_cylinderAcc_bind_le_of_queryBounded`: lifts a
  cylinder-proportional continuation difference bound across a `T`-query prefix program.
* `Cslib.Crypto.AIROM.SaltedGroupSig.runWithHitFlag`: runs a program while latching a Boolean hit
  flag on queries to `target`, bridging `IdenticalUntilBad` (`latchHandler`), `overrideHandler`,
  and `runLog`.
-/

namespace Cslib.Crypto.AIROM.SaltedGroupSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section CylinderHelpers

variable {D R : Type}

/-- Structural predicate stating that an oracle program never queries `target`. -/
public inductive NeverQueries {α : Type} (target : D) :
    ProbOracleComp (fun _ : D => R) α → Prop
  | pure (a : α) : NeverQueries target (PFunctor.FreeM.pure a)
  | liftBind_inl (m : ℕ)
      (cont : probOracleSpec (fun _ : D => R) (Sum.inl m) → ProbOracleComp (fun _ : D => R) α)
      (h : ∀ c, NeverQueries target (cont c)) :
      NeverQueries target (PFunctor.FreeM.liftBind (Sum.inl m) cont)
  | liftBind_inr (q : D) (hne : q ≠ target)
      (cont : probOracleSpec (fun _ : D => R) (Sum.inr q) → ProbOracleComp (fun _ : D => R) α)
      (h : ∀ r, NeverQueries target (cont r)) :
      NeverQueries target (PFunctor.FreeM.liftBind (Sum.inr q) cont)

/-- `NeverQueries` is preserved by monadic bind. -/
public theorem neverQueries_bind {α β : Type} {target : D}
    {p : ProbOracleComp (fun _ : D => R) α} {k : α → ProbOracleComp (fun _ : D => R) β}
    (hp : NeverQueries target p) (hk : ∀ a, NeverQueries target (k a)) :
    NeverQueries target (p >>= k) := by
  induction hp with
  | pure a => exact hk a
  | liftBind_inl m cont _ ih => exact NeverQueries.liftBind_inl m _ ih
  | liftBind_inr q hne cont _ ih => exact NeverQueries.liftBind_inr q hne _ ih

/-- Any program simulated through `overrideHandler target val` never queries `target`. -/
public theorem neverQueries_simulate_overrideHandler {α : Type} [DecidableEq D]
    (target : D) (val : R) (p : ProbOracleComp (fun _ : D => R) α) :
    NeverQueries target (ProbOracleComp.simulate (overrideHandler target val) p) := by
  induction p with
  | pure a => exact NeverQueries.pure a
  | liftBind q cont ih =>
    cases q with
    | inl m => exact NeverQueries.liftBind_inl m _ ih
    | inr d =>
      change NeverQueries target
        (overrideHandler target val d >>= fun r =>
          ProbOracleComp.simulate (overrideHandler target val) (cont r))
      unfold overrideHandler
      by_cases hd : d = target
      · simp only [hd, ↓reduceIte, pure_bind]
        exact ih val
      · simp only [hd, ↓reduceIte]
        exact NeverQueries.liftBind_inr d hd _ ih

/-- Adding a fresh, unfixed, never-queried coordinate `x` to the cylinder scales `cylinderAcc`
by exactly `1 / |R|`. -/
public theorem cylinderAcc_insert_eq_of_neverQueries
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]
    {P : ℕ} (O : BitFixingOracle D R P) {x : D} (hxI : x ∉ O.fixed) (c : R)
    {p : ProbOracleComp (fun _ : D => R) Bool} (hp : NeverQueries x p) :
    ∀ {J : Finset D}, Disjoint J O.fixed → x ∉ J → ∀ (z : D → R),
      cylinderAcc O.toPMF (insert x J) (Function.update z x c) p =
        (Fintype.card R : ℝ)⁻¹ * cylinderAcc O.toPMF J z p := by
  have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := R)
  induction hp with
  | pure b =>
    intro J hJI hxJ z
    cases b with
    | false =>
      change cylinderAcc _ _ _ (pure false) = _ * cylinderAcc _ _ _ (pure false)
      rw [cylinderAcc_pure_false, cylinderAcc_pure_false, mul_zero]
    | true =>
      change cylinderAcc _ _ _ (pure true) = _ * cylinderAcc _ _ _ (pure true)
      have hJI' : Disjoint (insert x J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hxI, hJI⟩
      rw [cylinderAcc_pure_true, cylinderAcc_pure_true, O.toPMF_cylinder_toReal hJI',
        O.toPMF_cylinder_toReal hJI, Finset.card_insert_of_notMem hxJ, pow_succ]
      field_simp [hR]
  | liftBind_inl m cont _ ih =>
    intro J hJI hxJ z
    change cylinderAcc _ _ _ (OracleComp.query (Sum.inl m) >>= cont) =
      _ * cylinderAcc _ _ _ (OracleComp.query (Sum.inl m) >>= cont)
    rw [cylinderAcc_query_inl, cylinderAcc_query_inl]
    simp_rw [ih _ hJI hxJ z, ← Finset.mul_sum]
    ring
  | liftBind_inr q hne cont _ ih =>
    intro J hJI hxJ z
    change cylinderAcc _ _ _ (OracleComp.query (Sum.inr q) >>= cont) =
      _ * cylinderAcc _ _ _ (OracleComp.query (Sum.inr q) >>= cont)
    by_cases hqI : q ∈ O.fixed
    · rw [cylinderAcc_query_inr_fixed O.toPMF _ _
          (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI,
        cylinderAcc_query_inr_fixed O.toPMF _ _
          (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI]
      exact ih (O.vals q) hJI hxJ z
    · by_cases hqJ : q ∈ J
      · rw [cylinderAcc_query_inr_mem O.toPMF _ (Finset.mem_insert_of_mem hqJ),
          cylinderAcc_query_inr_mem O.toPMF z hqJ, Function.update_of_ne hne]
        exact ih (z q) hJI hxJ z
      · have hqIns : q ∉ insert x J := by simp [hqJ, hne]
        have hxIns : x ∉ insert q J := by simp [hxJ, Ne.symm hne]
        have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
        rw [cylinderAcc_split_coord O.toPMF _ hqIns, cylinderAcc_split_coord O.toPMF z hqJ,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.insert_comm q x J, Function.update_comm (Ne.symm hne)]
        exact ih r hJI' hxIns (Function.update z q r)

/-- `cylinderAcc` depends on a private `ProbComp` sample only through its evaluated `PMF`. -/
public theorem cylinderAcc_sample_congr {α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (μ : PMF (D → R)) (J : Finset D) (z : D → R) {p₁ p₂ : ProbComp α}
    (hp : ProbComp.eval p₁ = ProbComp.eval p₂)
    (cont : α → ProbOracleComp (fun _ : D => R) Bool) :
    cylinderAcc μ J z (ProbOracleComp.sample p₁ >>= cont) =
      cylinderAcc μ J z (ProbOracleComp.sample p₂ >>= cont) := by
  unfold cylinderAcc
  refine Finset.sum_congr rfl fun H _ => ?_
  by_cases hJ : ∀ x ∈ J, H x = z x
  · rw [ite_eq_left hJ, ite_eq_left hJ]
    refine congrArg ((μ H).toReal * ·) ?_
    change ((ProbComp.eval ((ProbOracleComp.sample p₁ >>= cont).run fun x => pure (H x)))
        true).toReal =
      ((ProbComp.eval ((ProbOracleComp.sample p₂ >>= cont).run fun x => pure (H x))) true).toReal
    simp only [run_bind, run_sample, ProbComp.eval_bind, hp]
  · rw [ite_eq_right hJ, ite_eq_right hJ]

/-- Mapping a private `ProbComp` sample pushes into the continuation inside `cylinderAcc`. -/
public theorem cylinderAcc_sample_map {α β : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (μ : PMF (D → R)) (J : Finset D) (z : D → R) (p : ProbComp α) (f : α → β)
    (cont : β → ProbOracleComp (fun _ : D => R) Bool) :
    cylinderAcc μ J z (ProbOracleComp.sample (f <$> p) >>= cont) =
      cylinderAcc μ J z (ProbOracleComp.sample p >>= fun a => cont (f a)) := by
  unfold cylinderAcc
  refine Finset.sum_congr rfl fun H _ => ?_
  by_cases hJ : ∀ x ∈ J, H x = z x
  · rw [ite_eq_left hJ, ite_eq_left hJ]
    refine congrArg ((μ H).toReal * ·) ?_
    change ((ProbComp.eval ((ProbOracleComp.sample (f <$> p) >>= cont).run fun x => pure (H x)))
        true).toReal =
      ((ProbComp.eval ((ProbOracleComp.sample p >>= fun a => cont (f a)).run fun x => pure (H x)))
        true).toReal
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
      Function.comp_def]
  · rw [ite_eq_right hJ, ite_eq_right hJ]

/-- Lift a cylinder-proportional continuation difference bound across a `k`-query prefix program. -/
public theorem abs_cylinderAcc_bind_le_of_queryBounded {α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]
    {P k : ℕ} (O : BitFixingOracle D R P) {p : ProbOracleComp (fun _ : D => R) α}
    (hp : p.IsQueryBounded k) (f g : α → ProbOracleComp (fun _ : D => R) Bool) {C : ℝ} :
    ∀ {J : Finset D} (z : D → R), Disjoint J O.fixed →
      (∀ (a : α) (J' : Finset D) (z' : D → R), Disjoint J' O.fixed → J'.card ≤ J.card + k →
        |cylinderAcc O.toPMF J' z' (f a) - cylinderAcc O.toPMF J' z' (g a)| ≤
          C * Pr[O.toPMF, {H | ∀ x ∈ J', H x = z' x}]) →
      |cylinderAcc O.toPMF J z (p >>= f) - cylinderAcc O.toPMF J z (p >>= g)| ≤
        C * Pr[O.toPMF, {H | ∀ x ∈ J, H x = z x}] := by
  have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := R)
  induction hp with
  | pure a m =>
    intro J z hJI hcont
    simpa only [pure_bind] using hcont a J z hJI (Nat.le_add_right _ _)
  | liftBind q cont m _ ih =>
    intro J z hJI hcont
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero] at hcont
      change |cylinderAcc _ J z (OracleComp.query (Sum.inl d) >>= fun c => cont c >>= f) -
          cylinderAcc _ J z (OracleComp.query (Sum.inl d) >>= fun c => cont c >>= g)| ≤ _
      rw [cylinderAcc_query_inl, cylinderAcc_query_inl, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun c _ => ih c z hJI hcont)) (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    | inr d =>
      simp only [Sum.elim_inr] at hcont
      change |cylinderAcc _ J z (OracleComp.query (Sum.inr d) >>= fun r => cont r >>= f) -
          cylinderAcc _ J z (OracleComp.query (Sum.inr d) >>= fun r => cont r >>= g)| ≤ _
      by_cases hdI : d ∈ O.fixed
      · rw [cylinderAcc_query_inr_fixed O.toPMF J z
            (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hdI,
          cylinderAcc_query_inr_fixed O.toPMF J z
            (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hdI]
        exact ih (O.vals d) z hJI fun a J' z' hJI' hcard => hcont a J' z' hJI' (by omega)
      · by_cases hdJ : d ∈ J
        · rw [cylinderAcc_query_inr_mem O.toPMF z hdJ, cylinderAcc_query_inr_mem O.toPMF z hdJ]
          exact ih (z d) z hJI fun a J' z' hJI' hcard => hcont a J' z' hJI' (by omega)
        · have hJI' : Disjoint (insert d J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hdI, hJI⟩
          rw [cylinderAcc_split_coord O.toPMF z hdJ, cylinderAcc_split_coord O.toPMF z hdJ,
            ← Finset.sum_sub_distrib]
          refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ =>
            ih r (Function.update z d r) hJI' fun a J' z' hJI'' hcard =>
              hcont a J' z' hJI'' (by
                rw [Finset.card_insert_of_notMem hdJ] at hcard
                omega))).trans_eq ?_
          simp only [O.toPMF_cylinder_toReal hJI', O.toPMF_cylinder_toReal hJI,
            Finset.card_insert_of_notMem hdJ, pow_succ, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          field_simp [hR]

end CylinderHelpers

/-! ### Sticky Single-Target Hit-Flag Wrapper -/

section HitFlag

variable {D R : Type}

/-- Run `prog` while latching a sticky Boolean hit flag whenever a query equals `target`, then
pass the result and final flag to `k`. -/
@[expose] public def runWithHitFlag {α β : Type} [DecidableEq D] (target : D)
    (prog : ProbOracleComp (fun _ : D => R) α) (flag : Bool)
    (k : α → Bool → ProbOracleComp (fun _ : D => R) β) :
    ProbOracleComp (fun _ : D => R) β :=
  match prog with
  | .pure v => k v flag
  | .liftBind (.inl m) cont =>
    OracleComp.query (Sum.inl m) >>= fun c => runWithHitFlag target (cont c) flag k
  | .liftBind (.inr q) cont =>
    OracleComp.query (Sum.inr q) >>= fun r =>
      runWithHitFlag target (cont r) (flag || decide (q = target)) k

/-- `runWithHitFlag` associates across monadic bind. -/
public theorem runWithHitFlag_bind {α β γ : Type} [DecidableEq D] (target : D)
    (p : ProbOracleComp (fun _ : D => R) α)
    (q : α → ProbOracleComp (fun _ : D => R) β) (flag : Bool)
    (k : β → Bool → ProbOracleComp (fun _ : D => R) γ) :
    runWithHitFlag target (p >>= q) flag k =
      runWithHitFlag target p flag fun v flag' => runWithHitFlag target (q v) flag' k := by
  induction p generalizing flag with
  | pure v => rfl
  | liftBind d cont ih =>
    cases d with
    | inl m =>
      change OracleComp.query (Sum.inl m) >>= (fun c =>
          runWithHitFlag target (cont c >>= q) flag k) =
        OracleComp.query (Sum.inl m) >>= fun c =>
          runWithHitFlag target (cont c) flag fun v flag' => runWithHitFlag target (q v) flag' k
      exact congrArg (_ >>= ·) (funext fun c => ih c flag)
    | inr x =>
      change OracleComp.query (Sum.inr x) >>= (fun r =>
          runWithHitFlag target (cont r >>= q) (flag || decide (x = target)) k) =
        OracleComp.query (Sum.inr x) >>= fun r =>
          runWithHitFlag target (cont r) (flag || decide (x = target))
            fun v flag' => runWithHitFlag target (q v) flag' k
      exact congrArg (_ >>= ·) (funext fun r => ih r (flag || decide (x = target)))

/-- `runWithHitFlag` passes through private `ProbComp` samples without altering `flag`. -/
public theorem runWithHitFlag_sample {α β : Type} [DecidableEq D] (target : D)
    (p : ProbComp α) (flag : Bool) (k : α → Bool → ProbOracleComp (fun _ : D => R) β) :
    runWithHitFlag target (ProbOracleComp.sample p) flag k =
      ProbOracleComp.sample p >>= fun v => k v flag := by
  induction p using OracleComp.induction with
  | pure v => rfl
  | query_bind m cont ih =>
    change OracleComp.query (Sum.inl m) >>= (fun c =>
        runWithHitFlag target (ProbOracleComp.sample (cont c)) flag k) =
      OracleComp.query (Sum.inl m) >>= fun c =>
        ProbOracleComp.sample (cont c) >>= fun v => k v flag
    exact congrArg (_ >>= ·) (funext fun c => ih c)

/-- Querying a coordinate `d != target` leaves `flag` unchanged in `runWithHitFlag`. -/
public theorem runWithHitFlag_query_ne {β : Type} [DecidableEq D] {target d : D}
    (hne : d ≠ target) (flag : Bool) (k : R → Bool → ProbOracleComp (fun _ : D => R) β) :
    runWithHitFlag target (ProbOracleComp.query d) flag k =
      ProbOracleComp.query d >>= fun r => k r flag := by
  change OracleComp.query (Sum.inr d) >>= (fun r => k r (flag || decide (d = target))) =
    OracleComp.query (Sum.inr d) >>= fun r => k r flag
  simp [hne]

/-- `runWithHitFlag` preserves `NeverQueries x`. -/
public theorem neverQueries_runWithHitFlag {α β : Type} [DecidableEq D] {x target : D}
    {prog : ProbOracleComp (fun _ : D => R) α}
    {k : α → Bool → ProbOracleComp (fun _ : D => R) β}
    (hp : NeverQueries x prog) (hk : ∀ v b, NeverQueries x (k v b)) :
    ∀ flag : Bool, NeverQueries x (runWithHitFlag target prog flag k) := by
  induction hp with
  | pure v => exact fun flag => hk v flag
  | liftBind_inl m cont _ ih => exact fun flag => NeverQueries.liftBind_inl m _ fun c => ih c flag
  | liftBind_inr q hne cont _ ih =>
    exact fun flag => NeverQueries.liftBind_inr q hne _ fun r => ih r (flag || decide (q = target))

/-- On an oracle `H` with `H xSig = c` and `xSig != target`, `overrideHandler xSig c` is invisible
inside `runWithHitFlag target`. -/
public theorem run_runWithHitFlag_simulate_overrideHandler {α β : Type} [DecidableEq D]
    (target xSig : D) (hne : xSig ≠ target) (c : R) (H : D → R) (hH : H xSig = c)
    (prog : ProbOracleComp (fun _ : D => R) α) (flag : Bool)
    (k : α → Bool → ProbOracleComp (fun _ : D => R) β) :
    (runWithHitFlag target (ProbOracleComp.simulate (overrideHandler xSig c) prog) flag k).run
        (fun q => pure (H q)) =
      (runWithHitFlag target prog flag k).run fun q => pure (H q) := by
  induction prog generalizing flag with
  | pure v => rfl
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      change ProbComp.unifFin m >>= (fun a => ProbOracleComp.run
          (runWithHitFlag target (ProbOracleComp.simulate (overrideHandler xSig c) (cont a)) flag k)
          fun x => pure (H x)) =
        ProbComp.unifFin m >>= fun a => ProbOracleComp.run
          (runWithHitFlag target (cont a) flag k) fun x => pure (H x)
      exact congrArg (ProbComp.unifFin m >>= ·) (funext fun a => ih a flag)
    | inr d =>
      change ProbOracleComp.run (runWithHitFlag target
          (overrideHandler xSig c d >>= fun r =>
            ProbOracleComp.simulate (overrideHandler xSig c) (cont r)) flag k)
          (fun x => pure (H x)) =
        ProbOracleComp.run (runWithHitFlag target (cont (H d)) (flag || decide (d = target)) k)
          fun x => pure (H x)
      unfold overrideHandler
      by_cases hd : d = xSig
      · subst hd
        simp only [↓reduceIte, pure_bind, hne, decide_false, Bool.or_false, hH]
        exact ih c flag
      · simp only [hd, ↓reduceIte, runWithHitFlag_bind]
        change ProbOracleComp.run
          (runWithHitFlag target (ProbOracleComp.simulate (overrideHandler xSig c) (cont (H d)))
            (flag || decide (d = target)) k) (fun x => pure (H x)) = _
        exact ih (H d) (flag || decide (d = target))

private theorem run_runWithHitFlag_eq_runState {α β : Type} [DecidableEq D]
    (target : D) (H : D → R) (prog : ProbOracleComp (fun _ : D => R) α) (flag : Bool)
    (post : α → Bool → β) :
    (runWithHitFlag target prog flag fun v b => pure (post v b)).run (fun q => pure (H q)) =
      (fun vb => post vb.1 vb.2) <$>
        ((prog.runState fun q b => pure (H q, b || decide (q = target))).run flag) := by
  induction prog generalizing flag with
  | pure v =>
    simp [runWithHitFlag, run_pure, runState_pure, StateT.run_pure]
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      change ProbComp.unifFin m >>= (fun a =>
          (runWithHitFlag target (cont a) flag fun v b => pure (post v b)).run
            fun x => pure (H x)) =
        (fun vb : α × Bool => post vb.1 vb.2) <$> (ProbComp.unifFin m >>= fun a =>
          (ProbOracleComp.runState (cont a)
            fun x b => pure (H x, b || decide (x = target))).run flag)
      rw [map_bind]
      exact congrArg (ProbComp.unifFin m >>= ·) (funext fun a => ih a flag)
    | inr d =>
      change (runWithHitFlag target (cont (H d)) (flag || decide (d = target))
          fun v b => pure (post v b)).run (fun x => pure (H x)) =
        (fun vb : α × Bool => post vb.1 vb.2) <$>
          ((ProbOracleComp.runState (cont (H d))
            fun x b => pure (H x, b || decide (x = target))).run
            (flag || decide (d = target)))
      exact ih (H d) (flag || decide (d = target))

/-- Evaluating `runWithHitFlag` against deterministic oracle `H` equals mapping `post` over
`ProbOracleComp.runWith (latchHandler ...)`. -/
public theorem eval_run_runWithHitFlag_eq_latchHandler {α β : Type} [DecidableEq D]
    (target : D) (H : D → R) (prog : ProbOracleComp (fun _ : D => R) α) (flag : Bool)
    (post : α → Bool → β) :
    ProbComp.eval ((runWithHitFlag target prog flag fun v b => pure (post v b)).run
        fun q => pure (H q)) =
      (ProbOracleComp.runWith
        (OracleComp.latchHandler (fun q => PMF.pure (H q)) (fun q _ => decide (q = target)))
        prog flag).map fun vb => post vb.1 vb.2 := by
  rw [run_runWithHitFlag_eq_runState, ProbComp.eval_map, ProbOracleComp.eval_runState]
  refine congrArg (fun h => (ProbOracleComp.runWith h prog flag).map fun vb => post vb.1 vb.2) ?_
  funext q b
  simp [OracleComp.latchHandler_apply, ProbComp.eval_pure]

/-- Updating a deterministic oracle `H0` at `target` is sandwiched between the unhit-accept and
hit-or-accept probabilities of `runWithHitFlag target` under `H0`. -/
public theorem run_update_bounds_via_hitFlag [DecidableEq D]
    (H₀ : D → R) (target : D) (val : R) (prog : ProbOracleComp (fun _ : D => R) Bool) :
    Pr[ProbComp.eval ((runWithHitFlag target prog false fun b h => pure (b && !h)).run
          fun q => pure (H₀ q))] ≤
        Pr[ProbComp.eval (prog.run fun q => pure (Function.update H₀ target val q))] ∧
      Pr[ProbComp.eval (prog.run fun q => pure (Function.update H₀ target val q))] ≤
        Pr[ProbComp.eval ((runWithHitFlag target prog false fun b h => pure (b || h)).run
          fun q => pure (H₀ q))] := by
  let bad : D → R → Bool := fun q _ => decide (q = target)
  let h₁ := OracleComp.latchHandler (fun q => PMF.pure (Function.update H₀ target val q)) bad
  let h₂ := OracleComp.latchHandler (fun q => PMF.pure (H₀ q)) bad
  have hiub : ProbOracleComp.IdenticalUntilBad h₁ h₂ (· = true) :=
    ProbOracleComp.identicalUntilBad_latchHandler _ _ bad fun q _ hq => by
      have hne : q ≠ target := fun h => by simp [bad, h] at hq
      simp [hne]
  let μ₁ := ProbOracleComp.runWith h₁ prog false
  let μ₂ := ProbOracleComp.runWith h₂ prog false
  have hfst : μ₁.map Prod.fst =
      ProbComp.eval (prog.run fun q => pure (Function.update H₀ target val q)) := by
    change (ProbOracleComp.runWith h₁ prog false).map Prod.fst = _
    rw [ProbOracleComp.runWith_latchHandler_map_fst, ProbOracleComp.eval_run]
    rfl
  have hgood : μ₁ (true, false) = μ₂ (true, false) :=
    hiub.run_apply prog false true false Bool.false_ne_true
  have hbad : μ₁ (true, true) + μ₁ (false, true) = μ₂ (true, true) + μ₂ (false, true) := by
    have hb := hiub.bad_eq prog false
    have hsum (μ : PMF (Bool × Bool)) :
        μ.toOuterMeasure {x | x.2 = true} = μ (true, true) + μ (false, true) := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_prod_type]
      simp
    simpa only [hsum] using hb
  have hm1 : (μ₁.map Prod.fst) true = μ₁ (true, false) + μ₁ (true, true) := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp [add_comm]
  have hm_and : (μ₂.map fun vb => vb.1 && !vb.2) true = μ₂ (true, false) := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp
  have hm_or : (μ₂.map fun vb => vb.1 || vb.2) true =
      μ₂ (true, false) + (μ₂ (true, true) + μ₂ (false, true)) := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.or_true, Bool.or_false, Bool.true_eq_false, ↓reduceIte,
      add_zero]
    ac_rfl
  rw [eval_run_runWithHitFlag_eq_latchHandler, eval_run_runWithHitFlag_eq_latchHandler, ← hfst]
  refine ⟨ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_,
      ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_⟩
  · change (μ₂.map fun vb => vb.1 && !vb.2) true ≤ (μ₁.map Prod.fst) true
    rw [hm_and, hm1, hgood]
    exact le_self_add
  · change (μ₁.map Prod.fst) true ≤ (μ₂.map fun vb => vb.1 || vb.2) true
    rw [hm1, hm_or, hgood, ← hbad]
    exact add_le_add le_rfl le_self_add

/-- `runWithHitFlag` factors through returning the `(result, flag)` pair. -/
public theorem runWithHitFlag_eq_bind {α β : Type} [DecidableEq D] (target : D)
    (p : ProbOracleComp (fun _ : D => R) α) (flag : Bool)
    (k : α → Bool → ProbOracleComp (fun _ : D => R) β) :
    runWithHitFlag target p flag k =
      (runWithHitFlag target p flag fun v b => pure (v, b)) >>= fun vb => k vb.1 vb.2 := by
  induction p generalizing flag with
  | pure v => rfl
  | liftBind d cont ih =>
    cases d with
    | inl m =>
      change OracleComp.query (Sum.inl m) >>= (fun c => runWithHitFlag target (cont c) flag k) =
        OracleComp.query (Sum.inl m) >>= fun c =>
          (runWithHitFlag target (cont c) flag fun v b => pure (v, b)) >>= fun vb => k vb.1 vb.2
      exact congrArg (_ >>= ·) (funext fun c => ih c flag)
    | inr x =>
      change OracleComp.query (Sum.inr x) >>= (fun r =>
          runWithHitFlag target (cont r) (flag || decide (x = target)) k) =
        OracleComp.query (Sum.inr x) >>= fun r =>
          (runWithHitFlag target (cont r) (flag || decide (x = target)) fun v b => pure (v, b)) >>=
            fun vb => k vb.1 vb.2
      exact congrArg (_ >>= ·) (funext fun r => ih r (flag || decide (x = target)))

/-- `runWithHitFlag` returning `(result, flag)` preserves `IsQueryBounded`. -/
public theorem isQueryBounded_runWithHitFlag_pair {α : Type} [DecidableEq D] {n : ℕ}
    (target : D) {p : ProbOracleComp (fun _ : D => R) α} (hp : p.IsQueryBounded n) :
    ∀ flag : Bool, (runWithHitFlag target p flag fun v b => pure (v, b)).IsQueryBounded n := by
  induction hp with
  | pure v m => exact fun flag => OracleComp.IsCostBounded.pure (v, flag) m
  | liftBind q cont m _ ih =>
    intro flag
    cases q with
    | inl d =>
      exact OracleComp.IsCostBounded.liftBind (Sum.inl d) _ m fun c => ih c flag
    | inr d =>
      exact OracleComp.IsCostBounded.liftBind (Sum.inr d) _ m
        fun r => ih r (flag || decide (d = target))

end HitFlag

/-! ### Mask-Set Cardinality Helpers for Salted Group Signatures -/

section MaskCounting

variable {Salt MPK OPK Rnd CTHead M Com : Type} {kLen : ℕ}

/-- Extract `{ct.maskedId}` from an oracle domain entry matching `(a, .sig mpk ct _ _)`. -/
@[expose] public def maskSingleton [DecidableEq Salt] [DecidableEq MPK] (a : Salt) (mpk : MPK)
    (d : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen) : Finset (BitString kLen) :=
  match d with
  | (a', .sig mpk' ct _ _) => if a' = a ∧ mpk' = mpk then {ct.maskedId} else ∅
  | (_, .enc _ _) => ∅

/-- All masked identities appearing in `.sig` queries for `(a, mpk)` inside `S`. -/
@[expose] public def badMasks [DecidableEq Salt] [DecidableEq MPK] (a : Salt) (mpk : MPK)
    (S : Finset (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)) :
    Finset (BitString kLen) :=
  S.biUnion (maskSingleton a mpk)

/-- Predicate selecting `.sig` entries with salt `a`. -/
@[expose] public def isSaltSig [DecidableEq Salt] (a : Salt)
    (d : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen) : Bool :=
  match d with
  | (a', .sig _ _ _ _) => decide (a' = a)
  | (_, .enc _ _) => false

/-- Number of `.sig` entries in `S` whose salt equals `a`. -/
@[expose] public def fixedSaltSigCount [DecidableEq Salt] (a : Salt)
    (S : Finset (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)) : ℕ :=
  (S.filter fun d => isSaltSig a d = true).card

/-- Avoidance of `badMasks a mpk S` implies every `(a, .sig mpk ct m com)` with `ct.maskedId = u`
lies outside `S`. -/
public theorem notMem_of_notMem_badMasks [DecidableEq Salt] [DecidableEq MPK]
    {a : Salt} {mpk : MPK}
    {S : Finset (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)}
    {u : BitString kLen} (hu : u ∉ badMasks a mpk S)
    (ct : OpenerCiphertext CTHead kLen) (hct : ct.maskedId = u) (m : M) (com : Com) :
    (a, .sig mpk ct m com) ∉ S := by
  intro hmem
  apply hu
  refine Finset.mem_biUnion.mpr ⟨(a, .sig mpk ct m com), hmem, ?_⟩
  simp [maskSingleton, hct]

/-- `badMasks a mpk S` has cardinality at most `S.card`. -/
public theorem card_badMasks_le [DecidableEq Salt] [DecidableEq MPK] (a : Salt) (mpk : MPK)
    (S : Finset (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)) :
    (badMasks a mpk S).card ≤ S.card := by
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ d ∈ S, (maskSingleton a mpk d).card
      ≤ ∑ _d ∈ S, 1 := Finset.sum_le_sum fun d _ => by
        rcases d with ⟨a', ⟨_, _⟩ | ⟨mpk', ct, _, _⟩⟩
        · simp [maskSingleton]
        · by_cases h : a' = a ∧ mpk' = mpk
          · simp [maskSingleton, h]
          · simp [maskSingleton, h]
    _ = S.card := by simp

/-- `badMasks a mpk S` has cardinality at most `fixedSaltSigCount a S`. -/
public theorem card_badMasks_le_fixedSaltSigCount [DecidableEq Salt] [DecidableEq MPK]
    (a : Salt) (mpk : MPK)
    (S : Finset (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)) :
    (badMasks a mpk S).card ≤ fixedSaltSigCount a S := by
  let Ssig := S.filter fun d => isSaltSig a d = true
  have hsub : badMasks a mpk S ⊆ badMasks a mpk Ssig := by
    intro u hu
    obtain ⟨d, hd, hdu⟩ := Finset.mem_biUnion.mp hu
    rcases d with ⟨a', ⟨_, _⟩ | ⟨mpk', ct', m', com'⟩⟩
    · simp [maskSingleton] at hdu
    · by_cases h : a' = a ∧ mpk' = mpk
      · refine Finset.mem_biUnion.mpr ⟨(a', .sig mpk' ct' m' com'), ?_, hdu⟩
        exact Finset.mem_filter.mpr ⟨hd, by simp [isSaltSig, h.1]⟩
      · simp [maskSingleton, h] at hdu
  exact (Finset.card_le_card hsub).trans (card_badMasks_le a mpk Ssig)

/-- Summing `fixedSaltSigCount a S` over all salts `a` is bounded by `S.card`. -/
public theorem sum_fixedSaltSigCount_le [Fintype Salt] [DecidableEq Salt]
    (S : Finset (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen)) :
    ∑ a : Salt, fixedSaltSigCount a S ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [fixedSaltSigCount]
  | insert d S' hd ih =>
    have hstep (a : Salt) : fixedSaltSigCount a (insert d S') =
        (if isSaltSig a d = true then 1 else 0) + fixedSaltSigCount a S' := by
      simp only [fixedSaltSigCount, Finset.filter_insert]
      by_cases h : isSaltSig a d = true
      · simp only [h, ↓reduceIte, Finset.card_insert_of_notMem
          (fun hm => hd (Finset.mem_filter.mp hm).1)]
        omega
      · simp [h]
    simp_rw [hstep, Finset.sum_add_distrib]
    have h1 : (∑ a : Salt, if isSaltSig a d = true then 1 else 0) ≤ 1 := by
      rcases d with ⟨a', ⟨_, _⟩ | ⟨_, _, _, _⟩⟩
      · simp [isSaltSig]
      · simp [isSaltSig]
    rw [Finset.card_insert_of_notMem hd]
    omega

end MaskCounting

end Cslib.Crypto.AIROM.SaltedGroupSig
