/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle Lamport OTS Unforgeability in `BF-ROM` and `AI-ROM`

Adaptive one-time existential unforgeability (EUF-1-CMA) for the domain-separated salted
random-oracle Lamport one-time signature scheme `pk (i, b) = H (a, (i, b), sk (i, b))` in the
`BF-ROM` and `AI-ROM`, reusing `CslibFrontier.Crypto.Models.AIROM.Core`. Also constructs a
zero-RO-query probability-`1` break against the unsalted scheme (`K = Unit`) and a concrete
separation witness.

## Main definitions

* `Cslib.Crypto.AIROM.lamportPk`, `Cslib.Crypto.AIROM.lamportSign`,
  `Cslib.Crypto.AIROM.lamportVerify`: key generation, signing, and verification predicates.
* `Cslib.Crypto.AIROM.saltedLamportExp`, `Cslib.Crypto.AIROM.saltedLamportGame`: adaptive
  EUF-1-CMA experiment and its `AI-ROM` game.
* `Cslib.Crypto.AIROM.unsaltedLamportTableAdversary`: zero-RO-query preprocessing adversary storing
  a preimage table `iota x R -> X` for `K = Unit`.

## Main results

* `Cslib.Crypto.AIROM.saltedLamport_verify_sign`: honest Lamport signatures always verify.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedLamportExp`: query-complexity lift.
* `Cslib.Crypto.AIROM.bfrom_saltedLamport_le`: `(P, T1, T2)`-`BF-ROM` EUF-1-CMA bound.
* `Cslib.Crypto.AIROM.airom_saltedLamport_le`, `Cslib.Crypto.AIROM.airom_saltedLamport_le_two`:
  concrete `(S, T)`-`AI-ROM` presampling bounds.
* `Cslib.Crypto.AIROM.negligible_airom_saltedLamport`: asymptotic `Negligible` corollary.
* `Cslib.Crypto.AIROM.unsaltedLamportTableAdversary_isQueryBounded`,
  `Cslib.Crypto.AIROM.succProbability_unsaltedLamportTableAdversary_eq_one`: exact probability-`1`
  zero-RO-query break against unsalted Lamport OTS.
* `Cslib.Crypto.AIROM.salted_vs_unsalted_ots_separation`: separation on `iota = Unit`,
  `X = R = BitString 6`, `S = 384`, `T = 0` (`1` unsalted vs `< 1/4` with `K = BitString 16`).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Domain-Separated Salted Lamport OTS and EUF-1-CMA Game -/

/-- Public key for salted domain-separated Lamport OTS: `pk (i, b) = H (a, (i, b), sk (i, b))`. -/
@[expose] public def lamportPk {K ι X R : Type} (H : K × (ι × Bool) × X → R) (a : K)
    (sk : ι × Bool → X) : ι × Bool → R := fun s => H (a, s, sk s)

/-- Honest Lamport one-time signature on message `m : iota -> Bool`. -/
@[expose] public def lamportSign {ι X : Type} (sk : ι × Bool → X) (m : ι → Bool) : ι → X :=
  fun i => sk (i, m i)

/-- Lamport one-time signature verification predicate against fixed oracle `H` and salt `a`. -/
@[expose] public def lamportVerify {K ι X R : Type} (H : K × (ι × Bool) × X → R) (a : K)
    (pk : ι × Bool → R) (m : ι → Bool) (σ : ι → X) : Prop :=
  ∀ i : ι, H (a, (i, m i), σ i) = pk (i, m i)

/-- Honest salted Lamport signatures always verify under the matching salt and public key. -/
public theorem saltedLamport_verify_sign {K ι X R : Type} (H : K × (ι × Bool) × X → R) (a : K)
    (sk : ι × Bool → X) (m : ι → Bool) :
    lamportVerify H a (lamportPk H a sk) m (lamportSign sk m) := fun _ => rfl

/-- Adaptive one-time EUF-1-CMA experiment for salted domain-separated Lamport OTS. -/
@[expose] public noncomputable def saltedLamportExp {K ι X R State : Type}
    [Fintype K] [Nonempty K] [Fintype ι] [DecidableEq ι]
    [Fintype X] [Nonempty X] [Nonempty R] [DecidableEq R]
    (B : (K × (ι × Bool → R)) ⊕ (State × (ι → X)) →
      ProbOracleComp (fun _ : K × (ι × Bool) × X => R)
        (((ι → Bool) × State) ⊕ ((ι → Bool) × (ι → X)))) :
    ProbOracleComp (fun _ : K × (ι × Bool) × X => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ K)
  let sk ← ProbOracleComp.sample ($ᵗ (ι × Bool → X))
  let pk ← (Finset.univ : Finset (ι × Bool)).toList.foldr
    (fun s acc => ProbOracleComp.query (a, s, sk s) >>= fun y =>
      acc >>= fun f => pure (Function.update f s y))
    (pure fun _ => Classical.choice ‹Nonempty R›)
  match ← B (Sum.inl (a, pk)) with
  | Sum.inr _ => return false
  | Sum.inl (m, st) =>
    match ← B (Sum.inr (st, lamportSign sk m)) with
    | Sum.inl _ => return false
    | Sum.inr (m', σ') =>
      let ok ← (Finset.univ : Finset ι).toList.foldr
        (fun i acc => ProbOracleComp.query (a, (i, m' i), σ' i) >>= fun y =>
          if y = pk (i, m' i) then acc else pure false)
        (pure true)
      return decide (m' ≠ m) && ok

/-- The `AI-ROM` EUF-1-CMA game for salted domain-separated Lamport OTS. -/
@[expose] public noncomputable def saltedLamportGame {K ι X R State : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    [Fintype X] [Nonempty X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ}
    (A : AIROMAdversary (K × (ι × Bool) × X) R S
      ((K × (ι × Bool → R)) ⊕ (State × (ι → X)))
      (((ι → Bool) × State) ⊕ ((ι → Bool) × (ι → X)))) : Game :=
  airomGame saltedLamportExp A

section ListHelpers
variable {K ι X R D β : Type}

private noncomputable def evalList [DecidableEq β] (q : β → D) (d : R) :
    List β → ProbOracleComp (fun _ : D => R) (β → R)
  | [] => pure fun _ => d
  | b :: bs => ProbOracleComp.query (q b) >>= fun y =>
      evalList q d bs >>= fun f => pure (Function.update f b y)

private noncomputable def verifyList [DecidableEq R] (a : K) (pk : ι × Bool → R)
    (m : ι → Bool) (σ : ι → X) : List ι → ProbOracleComp (fun _ : K × (ι × Bool) × X => R) Bool
  | [] => pure true
  | i :: is => ProbOracleComp.query (a, (i, m i), σ i) >>= fun y =>
      if y = pk (i, m i) then verifyList a pk m σ is else pure false

private theorem evalList_eq_foldr [DecidableEq β] (q : β → D) (d : R) :
    ∀ l : List β, evalList q d l = l.foldr
      (fun b acc => ProbOracleComp.query (q b) >>= fun y =>
        acc >>= fun f => pure (Function.update f b y))
      (pure fun _ => d)
  | [] => rfl
  | b :: bs => by simp [evalList, evalList_eq_foldr q d bs]

private theorem verifyList_eq_foldr [DecidableEq R] (a : K) (pk : ι × Bool → R)
    (m : ι → Bool) (σ : ι → X) :
    ∀ l : List ι, verifyList a pk m σ l = l.foldr
      (fun i acc => ProbOracleComp.query (a, (i, m i), σ i) >>= fun y =>
        if y = pk (i, m i) then acc else pure false)
      (pure true)
  | [] => rfl
  | i :: is => by simp [verifyList, verifyList_eq_foldr a pk m σ is]

private theorem isQueryBounded_evalList [DecidableEq β] (q : β → D) (d : R) :
    ∀ l : List β, (evalList q d l).IsQueryBounded l.length
  | [] => .pure _ 0
  | _ :: bs => by
    simpa [evalList, Nat.add_comm] using (IsQueryBounded.query _).bind fun _ =>
      (isQueryBounded_evalList q d bs).bind fun _ => .pure _ 0

private theorem isQueryBounded_verifyList [DecidableEq R] (a : K) (pk : ι × Bool → R)
    (m : ι → Bool) (σ : ι → X) : ∀ l : List ι, (verifyList a pk m σ l).IsQueryBounded l.length
  | [] => .pure true 0
  | i :: is => by
    unfold verifyList
    have hq : (ProbOracleComp.query (a, (i, m i), σ i) >>= fun y : R =>
        if y = pk (i, m i) then verifyList a pk m σ is else pure false).IsQueryBounded
        (1 + is.length) :=
      (IsQueryBounded.query _).bind fun y => by
        split_ifs
        · exact isQueryBounded_verifyList a pk m σ is
        · exact .pure false is.length
    exact hq.mono (by simp [Nat.add_comm])

private theorem run_evalList [DecidableEq β] (H : D → R) (q : β → D) (d : R) :
    ∀ l : List β, (evalList q d l).run (fun x => pure (H x)) =
      pure (fun b => if b ∈ l then H (q b) else d)
  | [] => by simp [evalList]
  | b :: bs => by
    simp only [evalList, run_bind, run_query, pure_bind, run_evalList H q d bs, run_pure]
    congr 1
    funext c
    by_cases hc : c = b <;> simp [hc]

private theorem run_verifyList [DecidableEq R] (H : K × (ι × Bool) × X → R) (a : K)
    (pk : ι × Bool → R) (m : ι → Bool) (σ : ι → X) :
    ∀ l : List ι, (verifyList a pk m σ l).run (fun x => pure (H x)) =
      pure (decide (∀ i ∈ l, H (a, (i, m i), σ i) = pk (i, m i)))
  | [] => by simp [verifyList]
  | i :: is => by
    simp only [verifyList, run_bind, run_query, pure_bind]
    by_cases h : H (a, (i, m i), σ i) = pk (i, m i)
    · simp [h, run_verifyList H a pk m σ is]
    · simp [h]

end ListHelpers

/-- `saltedLamportExp` lifts a `(T1, T2)`-query two-stage adversary to a
`(T1 + T2 + 3 * |iota|)`-query experiment. -/
public theorem isQueryBounded_saltedLamportExp {K ι X R State : Type}
    [Fintype K] [Nonempty K] [Fintype ι] [DecidableEq ι]
    [Fintype X] [Nonempty X] [Nonempty R] [DecidableEq R] {T₁ T₂ : ℕ}
    {B : (K × (ι × Bool → R)) ⊕ (State × (ι → X)) →
      ProbOracleComp (fun _ : K × (ι × Bool) × X => R)
        (((ι → Bool) × State) ⊕ ((ι → Bool) × (ι → X)))}
    (hB₁ : ∀ c, (B (Sum.inl c)).IsQueryBounded T₁)
    (hB₂ : ∀ c, (B (Sum.inr c)).IsQueryBounded T₂) :
    (saltedLamportExp B).IsQueryBounded (T₁ + T₂ + 3 * Fintype.card ι) := by
  have hfull : (saltedLamportExp B).IsQueryBounded (0 + (0 + (T₁ + T₂ + 3 * Fintype.card ι))) := by
    unfold saltedLamportExp
    refine (IsQueryBounded.sample ($ᵗ K)).bind fun a =>
      (IsQueryBounded.sample ($ᵗ (ι × Bool → X))).bind fun sk => ?_
    rw [← evalList_eq_foldr (fun s => (a, s, sk s)) (Classical.choice ‹Nonempty R›)]
    have hrest (pk : ι × Bool → R) : (B (Sum.inl (a, pk)) >>= fun r₁ => match r₁ with
        | .inr _ => pure false
        | .inl (m, st) => B (Sum.inr (st, lamportSign sk m)) >>= fun r₂ => match r₂ with
          | .inl _ => pure false
          | .inr (m', σ') => (Finset.univ : Finset ι).toList.foldr
              (fun i acc => ProbOracleComp.query (a, (i, m' i), σ' i) >>= fun y =>
                if y = pk (i, m' i) then acc else pure false)
              (pure true) >>= fun ok => pure (decide (m' ≠ m) && ok)).IsQueryBounded
        (T₁ + (T₂ + Fintype.card ι)) :=
      (hB₁ (a, pk)).bind fun r₁ => by
        cases r₁ with
        | inr _ => exact .pure false (T₂ + Fintype.card ι)
        | inl p₁ =>
          refine (hB₂ (p₁.2, lamportSign sk p₁.1)).bind fun r₂ => ?_
          cases r₂ with
          | inl _ => exact .pure false (Fintype.card ι)
          | inr p₂ =>
            dsimp only
            rw [← verifyList_eq_foldr]
            exact ((isQueryBounded_verifyList a pk p₂.1 p₂.2 _).bind fun _ => .pure _ 0).mono
              (by simp [Finset.length_toList, Finset.card_univ])
    exact ((isQueryBounded_evalList (fun s => (a, s, sk s)) _ _).bind hrest).mono
      (by simp only [Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
          omega)
  exact hfull.mono (by omega)

/-! ### Private Slot Decomposition, Planting, and Cylinder Bounds -/

section Helpers
variable {K ι X R State : Type}

private theorem prob_run_bind_le_sum {D α β : Type} [Fintype β] (H : D → R)
    (p : ProbOracleComp (fun _ : D => R) α) (f : α → ProbOracleComp (fun _ : D => R) Bool)
    (g : β → α → ProbOracleComp (fun _ : D => R) Bool)
    (h : ∀ v, Pr[(f v).run fun x => pure (H x)] ≤ ∑ b : β, Pr[(g b v).run fun x => pure (H x)]) :
    Pr[(p >>= f).run fun x => pure (H x)] ≤ ∑ b : β, Pr[(p >>= g b).run fun x => pure (H x)] := by
  induction p using OracleComp.induction with
  | pure v => simpa using h v
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      have hstep (k : α → ProbOracleComp (fun _ : D => R) Bool) :
          Pr[ProbOracleComp.run ((OracleComp.query (Sum.inl m) >>= cont) >>= k)
            fun x => pure (H x)] = ((m + 1 : ℕ) : ℝ)⁻¹ *
              ∑ c : Fin (m + 1), Pr[ProbOracleComp.run (cont c >>= k) fun x => pure (H x)] := by
        rw [bind_assoc, prob_run_query_inl]
      change Pr[ProbOracleComp.run ((OracleComp.query (Sum.inl m) >>= cont) >>= f) _] ≤
        ∑ b : β, Pr[ProbOracleComp.run ((OracleComp.query (Sum.inl m) >>= cont) >>= g b) _]
      simp_rw [hstep]
      rw [← Finset.mul_sum, Finset.sum_comm]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c) (by positivity)
    | inr q =>
      change Pr[ProbOracleComp.run ((OracleComp.query (Sum.inr q) >>= cont) >>= f) _] ≤
        ∑ b : β, Pr[ProbOracleComp.run ((OracleComp.query (Sum.inr q) >>= cont) >>= g b) _]
      rw [bind_assoc, prob_run_query_inr]
      exact (ih (H q)).trans_eq (Finset.sum_congr rfl fun b _ => by
        rw [bind_assoc, prob_run_query_inr])

private def evalFlagPt {D α : Type} [DecidableEq D] (H : D → R) (p : D) (s : Bool)
    (prog : ProbOracleComp (fun _ : D => R) α) (next : α → ProbComp Bool) : ProbComp Bool :=
  (ProbOracleComp.runState prog (fun q st => pure (H q, st || decide (q = p)))).run s >>=
    fun vh => if vh.2 then pure true else next vh.1

private theorem prob_evalFlagPt_inl {D α : Type} [DecidableEq D] (H : D → R) (p : D) (s : Bool)
    (m : ℕ) (cont : Fin (m + 1) → ProbOracleComp (fun _ : D => R) α) (next : α → ProbComp Bool) :
    Pr[evalFlagPt H p s (OracleComp.query (Sum.inl m) >>= cont) next] =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), Pr[evalFlagPt H p s (cont c) next] := by
  have heq : evalFlagPt H p s (OracleComp.query (Sum.inl m) >>= cont) next =
      ProbComp.unifFin m >>= fun c => evalFlagPt H p s (cont c) next := by
    simp only [evalFlagPt, runState_bind]
    rfl
  rw [heq, ProbComp.probability_bind]
  simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin]
  rw [← Finset.mul_sum]

private theorem prob_evalFlagPt_true {D α : Type} [DecidableEq D] (H : D → R) (p : D)
    (prog : ProbOracleComp (fun _ : D => R) α) (next : α → ProbComp Bool) :
    Pr[evalFlagPt H p true prog next] = 1 := by
  induction prog using OracleComp.induction with
  | pure v => simp [evalFlagPt, runState_pure]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change Pr[evalFlagPt H p true (OracleComp.query (Sum.inl m) >>= cont) next] = 1
      rw [prob_evalFlagPt_inl]
      simp_rw [ih]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by positivity)
    | inr q =>
      change Pr[evalFlagPt H p true (ProbOracleComp.query q >>= cont) next] = 1
      have heq : evalFlagPt H p true (ProbOracleComp.query q >>= cont) next =
          evalFlagPt H p true (cont (H q)) next := by
        simp only [evalFlagPt, runState_bind, runState_query]
        change (pure (H q, true || decide (q = p)) >>=
          fun x => (runState (cont x.1) _).run x.2) >>= _ = _
        simp only [Bool.true_or, pure_bind]
      rw [heq]
      exact ih (H q)

private theorem prob_evalFlagPt_inr {D α : Type} [DecidableEq D] (H : D → R) (p q : D)
    (cont : R → ProbOracleComp (fun _ : D => R) α) (next : α → ProbComp Bool) :
    Pr[evalFlagPt H p false (OracleComp.query (Sum.inr q) >>= cont) next] =
      if q = p then 1 else Pr[evalFlagPt H p false (cont (H q)) next] := by
  have heq : evalFlagPt H p false (OracleComp.query (Sum.inr q) >>= cont) next =
      evalFlagPt H p (decide (q = p)) (cont (H q)) next := by
    change evalFlagPt H p false (ProbOracleComp.query q >>= cont) next = _
    simp only [evalFlagPt, runState_bind, runState_query]
    change (pure (H q, false || decide (q = p)) >>=
      fun x => (runState (cont x.1) _).run x.2) >>= _ = _
    simp only [Bool.false_or, pure_bind]
  rw [heq]
  by_cases h : q = p <;> simp [h, prob_evalFlagPt_true]

private theorem update_step_le_blind_add_hit {D α : Type} [DecidableEq D]
    (H : D → R) (p : D) (yStar : R) {prog : ProbOracleComp (fun _ : D => R) α}
    (c₁ c₂ : α → ProbOracleComp (fun _ : D => R) Bool) (h : α → ProbComp Bool)
    (hbase : ∀ v, Pr[(c₁ v).run fun x => pure (Function.update H p yStar x)] ≤
      Pr[(c₂ v).run fun x => pure (H x)] + Pr[h v]) :
    Pr[(prog >>= c₁).run fun x => pure (Function.update H p yStar x)] ≤
      Pr[(prog >>= c₂).run fun x => pure (H x)] + Pr[evalFlagPt H p false prog h] := by
  induction prog using OracleComp.induction with
  | pure v => simpa [evalFlagPt, runState_pure, pure_bind] using hbase v
  | query_bind q cont ih =>
    change Pr[ProbOracleComp.run ((OracleComp.query q >>= cont) >>= c₁) _] ≤
      Pr[ProbOracleComp.run ((OracleComp.query q >>= cont) >>= c₂) _] +
        Pr[evalFlagPt H p false (OracleComp.query q >>= cont) h]
    cases q with
    | inl m =>
      rw [bind_assoc, prob_run_query_inl, bind_assoc, prob_run_query_inl, prob_evalFlagPt_inl,
        ← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c) (by positivity)
    | inr q =>
      rw [bind_assoc, prob_run_query_inr, bind_assoc, prob_run_query_inr, prob_evalFlagPt_inr]
      by_cases hqp : q = p
      · rw [ite_eq_left hqp]
        exact (Probability.PMF.toReal_apply_le_one _ _).trans
          (le_add_of_nonneg_of_le ENNReal.toReal_nonneg le_rfl)
      · rw [ite_eq_right hqp, Function.update_of_ne hqp]
        exact ih (H q)

private theorem sum_evalFlagPt_slot_le {α : Type}
    [Fintype X] [DecidableEq K] [DecidableEq ι] [DecidableEq X]
    (H : K × (ι × Bool) × X → R) (a : K) (s : ι × Bool)
    {prog : ProbOracleComp (fun _ : K × (ι × Bool) × X => R) α} {n : ℕ}
    (hp : prog.IsQueryBounded n) (next : X → α → ProbComp Bool) {C : ℝ}
    (hnext : ∀ v, ∑ x : X, Pr[next x v] ≤ C) :
    ∑ x : X, Pr[evalFlagPt H (a, s, x) false prog (next x)] ≤ C + (n : ℝ) := by
  induction hp with
  | pure v m =>
    simp_rw [show ∀ x : X, Pr[evalFlagPt H (a, s, x) false (pure v) (next x)] = Pr[next x v]
      from fun x => by simp [evalFlagPt, runState_pure, pure_bind]]
    linarith [hnext v, Nat.cast_nonneg (α := ℝ) m]
  | liftBind q cont m _ ih =>
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      refine (le_of_eq (Finset.sum_congr rfl fun x _ =>
        prob_evalFlagPt_inl H (a, s, x) false d _ _)).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    | inr q =>
      simp only [Sum.elim_inr]
      refine (le_of_eq (Finset.sum_congr rfl fun x _ =>
        prob_evalFlagPt_inr H (a, s, x) q _ _)).trans ?_
      by_cases hq : q.1 = a ∧ q.2.1 = s
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q.2.2),
          ite_eq_left (show q = (a, s, q.2.2) from Prod.ext hq.1 (Prod.ext hq.2 rfl))]
        have hrest : ∑ x ∈ Finset.univ.erase q.2.2, (if q = (a, s, x) then (1 : ℝ)
            else Pr[evalFlagPt H (a, s, x) false (cont (H q)) (next x)]) ≤ C + (m : ℝ) :=
          (Finset.sum_congr rfl fun x hx => ite_eq_right fun h =>
            (Finset.ne_of_mem_erase hx) (congrArg (fun u => u.2.2) h).symm).trans_le
            ((Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg).trans (ih (H q)))
        cast_linarith
      · have hne (x : X) : q ≠ (a, s, x) := fun h => hq ⟨congrArg Prod.fst h,
          congrArg (fun u => u.2.1) h⟩
        exact (Finset.sum_congr rfl fun x _ => ite_eq_right (hne x)).trans_le
          ((ih (H q)).trans (by cast_linarith))

end Helpers

section SlotHelpers
variable {K ι X R State : Type} [Fintype ι] [DecidableEq ι] [DecidableEq R]

local notation "LAdv" =>
  (K × (ι × Bool → R)) ⊕ (State × (ι → X)) →
    ProbOracleComp (fun _ : K × (ι × Bool) × X => R)
      (((ι → Bool) × State) ⊕ ((ι → Bool) × (ι → X)))

private noncomputable def winSlotProg (a : K) (s : ι × Bool) (sk : ι × Bool → X) (yStar : R)
    (B : LAdv) : ProbOracleComp (fun _ : K × (ι × Bool) × X => R) Bool := do
  let pk0 ← evalList (fun t => (a, t, sk t)) yStar (Finset.univ.erase s).toList
  let pk := Function.update pk0 s yStar
  match ← B (Sum.inl (a, pk)) with
  | Sum.inr _ => return false
  | Sum.inl (m, st) =>
    if m s.1 = s.2 then return false
    else match ← B (Sum.inr (st, lamportSign sk m)) with
      | Sum.inl _ => return false
      | Sum.inr (m', σ') =>
        let y' ← ProbOracleComp.query (a, s, σ' s.1)
        return decide (m' s.1 = s.2 ∧ y' = yStar)

private noncomputable def hitSlotTwo [DecidableEq K] [DecidableEq X]
    (H : K × (ι × Bool) × X → R) (a : K) (s : ι × Bool) (sk : ι × Bool → X) (yStar : R)
    (xStar : X) (B : LAdv) : ProbComp Bool :=
  let pk : ι × Bool → R := Function.update
    (fun t => if t ∈ (Finset.univ.erase s).toList then H (a, t, sk t) else yStar) s yStar
  evalFlagPt H (a, s, xStar) false (B (Sum.inl (a, pk))) fun r₁ =>
    match r₁ with
    | .inr _ => pure false
    | .inl (m, st) => if m s.1 = s.2 then pure false
      else evalFlagPt H (a, s, xStar) false (B (Sum.inr (st, lamportSign sk m))) fun r₂ =>
        match r₂ with
        | .inl _ => pure false
        | .inr (m', σ') => pure (decide (m' s.1 = s.2 ∧ σ' s.1 = xStar))

private theorem winSlotProg_update_sk (a : K) (s : ι × Bool) (sk : ι × Bool → X)
    (xStar : X) (yStar : R) (B : LAdv) :
    winSlotProg a s (Function.update sk s xStar) yStar B = winSlotProg a s sk yStar B := by
  have hev : ∀ l : List (ι × Bool), s ∉ l →
      evalList (fun t => (a, t, Function.update sk s xStar t)) yStar l =
        evalList (fun t => (a, t, sk t)) yStar l := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons t ts ih =>
      intro hs
      unfold evalList
      rw [Function.update_of_ne (show t ≠ s from fun h => hs (h ▸ List.mem_cons_self)),
        ih fun h => hs (List.mem_cons_of_mem t h)]
  unfold winSlotProg
  rw [hev _ (by simp)]
  refine congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun r₁ => ?_))
  cases r₁ with
  | inr _ => rfl
  | inl p₁ =>
    by_cases hm : p₁.1 s.1 = s.2
    · simp [hm]
    · have hsgn : lamportSign (Function.update sk s xStar) p₁.1 = lamportSign sk p₁.1 :=
        funext fun i => Function.update_of_ne
          (show (i, p₁.1 i) ≠ s from fun h => hm (congrArg Prod.snd h ▸ congrArg Prod.fst h ▸ rfl))
          _ _
      simp [hm, hsgn]

private theorem prob_run_saltedLamport_le_sum_slots [Nonempty R]
    (H : K × (ι × Bool) × X → R) (a : K) (sk : ι × Bool → X) (B : LAdv) :
    Pr[(evalList (fun s => (a, s, sk s)) (Classical.choice ‹Nonempty R›)
        (Finset.univ : Finset (ι × Bool)).toList >>= fun pk =>
      B (Sum.inl (a, pk)) >>= fun r₁ => match r₁ with
        | .inr _ => pure false
        | .inl (m, st) => B (Sum.inr (st, lamportSign sk m)) >>= fun r₂ => match r₂ with
            | .inl _ => pure false
            | .inr (m', σ') => verifyList a pk m' σ' (Finset.univ : Finset ι).toList >>=
                fun ok => pure (decide (m' ≠ m) && ok)).run fun x => pure (H x)] ≤
      ∑ s : ι × Bool, Pr[(winSlotProg a s sk (H (a, s, sk s)) B).run fun x => pure (H x)] := by
  have hslot (s : ι × Bool) : Pr[(winSlotProg a s sk (H (a, s, sk s)) B).run fun x => pure (H x)] =
      Pr[(B (Sum.inl (a, lamportPk H a sk)) >>= fun r₁ => match r₁ with
        | .inr _ => pure false
        | .inl (m, st) => B (Sum.inr (st, lamportSign sk m)) >>= fun r₂ => match r₂ with
            | .inl _ => pure false
            | .inr (m', σ') => if m s.1 = s.2 then pure false
              else ProbOracleComp.query (a, s, σ' s.1) >>= fun y' =>
                pure (decide (m' s.1 = s.2 ∧ y' = lamportPk H a sk s))).run
        fun x => pure (H x)] := by
    have hpk : Function.update (fun t => if t ∈ (Finset.univ.erase s).toList
        then H (a, t, sk t) else H (a, s, sk s)) s (H (a, s, sk s)) = lamportPk H a sk :=
      funext fun t => by by_cases ht : t = s <;> simp [ht, lamportPk]
    unfold winSlotProg
    rw [run_bind, run_evalList, pure_bind, hpk, run_bind, run_bind]
    refine congrArg (fun ν : PMF Bool => (ν true).toReal) ?_
    simp only [ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun r₁ => ?_)
    cases r₁ with
    | inr _ => rfl
    | inl p₁ =>
      by_cases hm : p₁.1 s.1 = s.2
      · simp only [hm, ↓reduceIte, run_bind, run_pure, ProbComp.eval_bind, ProbComp.eval_pure]
        refine ((congrArg (PMF.bind _) (funext fun r₂ => by
          cases r₂ <;> simp only [run_pure, ProbComp.eval_pure])).trans (PMF.bind_const _ _)).symm
      · simp only [hm, ↓reduceIte, lamportPk]
        rfl
  simp_rw [hslot]
  rw [run_bind, run_evalList, pure_bind, show (fun b =>
    if b ∈ (Finset.univ : Finset (ι × Bool)).toList
      then H (a, b, sk b) else Classical.choice ‹Nonempty R›) = lamportPk H a sk from
    funext fun b => by simp [lamportPk]]
  refine prob_run_bind_le_sum H (B (Sum.inl (a, lamportPk H a sk))) _ _ fun r₁ => ?_
  cases r₁ with
  | inr _ => simp
  | inl p₁ =>
    refine prob_run_bind_le_sum H (B (Sum.inr (p₁.2, lamportSign sk p₁.1))) _ _ fun r₂ => ?_
    cases r₂ with
    | inl _ => simp
    | inr p₂ =>
      simp only [run_bind, run_verifyList, pure_bind, run_pure]
      by_cases h : p₂.1 ≠ p₁.1 ∧ ∀ i : ι, H (a, (i, p₂.1 i), p₂.2 i) = lamportPk H a sk (i, p₂.1 i)
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp h.1
        have hwin : Pr[(if p₁.1 i = p₂.1 i then pure false
            else ProbOracleComp.query (a, (i, p₂.1 i), p₂.2 i) >>= fun y' =>
              pure (decide (p₂.1 i = p₂.1 i ∧ y' = lamportPk H a sk (i, p₂.1 i))) :
              ProbOracleComp (fun _ : K × (ι × Bool) × X => R) Bool).run fun x => pure (H x)] =
            1 := by simp [hi.symm, h.2 i, run_query]
        exact (by simp [h.1, h.2] : _ = (1 : ℝ)).le.trans (hwin.symm.trans_le
          (Finset.single_le_sum (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (i, p₂.1 i))
            (f := fun s : ι × Bool => Pr[(if p₁.1 s.1 = s.2 then pure false
              else ProbOracleComp.query (a, s, p₂.2 s.1) >>= fun y' =>
                pure (decide (p₂.1 s.1 = s.2 ∧ y' = lamportPk H a sk s)) :
                ProbOracleComp (fun _ : K × (ι × Bool) × X => R) Bool).run fun x => pure (H x)])))
      · exact (by simp [h] : _ = (0 : ℝ)).le.trans (Finset.sum_nonneg fun _ _ =>
          ENNReal.toReal_nonneg)

private theorem winSlotProg_update_le_blind_add_hit [DecidableEq K] [DecidableEq X]
    (H : K × (ι × Bool) × X → R) (a : K) (s : ι × Bool) (sk : ι × Bool → X) (yStar : R)
    (xStar : X) (B : LAdv) :
    Pr[(winSlotProg a s sk yStar B).run fun x => pure (Function.update H (a, s, xStar) yStar x)] ≤
      Pr[(winSlotProg a s sk yStar B).run fun x => pure (H x)] +
        Pr[hitSlotTwo H a s sk yStar xStar B] := by
  have heq_eval :
      (evalList (fun t => (a, t, sk t)) yStar (Finset.univ.erase s).toList).run
        (fun x => pure (Function.update H (a, s, xStar) yStar x)) =
      (evalList (fun t => (a, t, sk t)) yStar (Finset.univ.erase s).toList).run
        (fun x => pure (H x)) := by
    rw [run_evalList, run_evalList]
    congr 1
    funext t
    by_cases ht : t ∈ (Finset.univ.erase s).toList
    · have hne : t ≠ s := (Finset.mem_erase.mp (Finset.mem_toList.mp ht)).1
      have hne' : (a, t, sk t) ≠ (a, s, xStar) :=
        fun h => hne (congrArg (fun u => u.2.1) h)
      simp [ht, Function.update_of_ne hne']
    · simp [ht]
  let pk : ι × Bool → R := Function.update
    (fun t => if t ∈ (Finset.univ.erase s).toList then H (a, t, sk t) else yStar) s yStar
  let c₁ : (((ι → Bool) × State) ⊕ ((ι → Bool) × (ι → X))) →
      ProbOracleComp (fun _ : K × (ι × Bool) × X => R) Bool := fun r₁ =>
    match r₁ with
    | .inr _ => pure false
    | .inl (m, st) => if m s.1 = s.2 then pure false
      else B (Sum.inr (st, lamportSign sk m)) >>= fun r₂ => match r₂ with
        | .inl _ => pure false
        | .inr (m', σ') => ProbOracleComp.query (a, s, σ' s.1) >>= fun y' =>
            pure (decide (m' s.1 = s.2 ∧ y' = yStar))
  have hlhs : Pr[(winSlotProg a s sk yStar B).run
      fun x => pure (Function.update H (a, s, xStar) yStar x)] =
      Pr[(B (Sum.inl (a, pk)) >>= c₁).run
        fun x => pure (Function.update H (a, s, xStar) yStar x)] := by
    unfold winSlotProg
    rw [run_bind, heq_eval, run_evalList, pure_bind]
  have hrhs : Pr[(winSlotProg a s sk yStar B).run fun x => pure (H x)] =
      Pr[(B (Sum.inl (a, pk)) >>= c₁).run fun x => pure (H x)] := by
    unfold winSlotProg
    rw [run_bind, run_evalList, pure_bind]
  rw [hlhs, hrhs]
  unfold hitSlotTwo
  refine update_step_le_blind_add_hit H (a, s, xStar) yStar c₁ c₁ _ fun r₁ => ?_
  cases r₁ with
  | inr _ => simp [c₁]
  | inl p₁ =>
    by_cases hm : p₁.1 s.1 = s.2
    · simp [c₁, hm]
    · simp only [c₁, hm, ↓reduceIte]
      refine update_step_le_blind_add_hit H (a, s, xStar) yStar _ _ _ fun r₂ => ?_
      cases r₂ with
      | inl _ => simp
      | inr p₂ =>
        simp only [run_bind, run_query, pure_bind, run_pure]
        by_cases hσ : p₂.2 s.1 = xStar
        · by_cases hm' : p₂.1 s.1 = s.2 <;> simp [hσ, hm']
        · have hne' : (a, s, p₂.2 s.1) ≠ (a, s, xStar) :=
            fun h => hσ (congrArg (fun u => u.2.2) h)
          simp [hσ]

omit [DecidableEq R] in
private theorem sum_hitSlotTwo_le [Fintype X] [DecidableEq K] [DecidableEq X]
    {T₁ T₂ : ℕ} (H : K × (ι × Bool) × X → R) (a : K) (s : ι × Bool) (sk : ι × Bool → X)
    (yStar : R) {B : LAdv} (hB₁ : ∀ c, (B (Sum.inl c)).IsQueryBounded T₁)
    (hB₂ : ∀ c, (B (Sum.inr c)).IsQueryBounded T₂) :
    ∑ x : X, Pr[hitSlotTwo H a s sk yStar x B] ≤ ((T₁ + T₂ + 1 : ℕ) : ℝ) := by
  unfold hitSlotTwo
  refine (sum_evalFlagPt_slot_le H a s (hB₁ _) _ (C := ((T₂ + 1 : ℕ) : ℝ)) fun r₁ => ?_).trans_eq
    (by
      push_cast
      ring)
  cases r₁ with
  | inr _ =>
    simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toReal_zero, Finset.sum_const_zero]
    positivity
  | inl p₁ =>
    by_cases hm : p₁.1 s.1 = s.2
    · simp only [hm, ↓reduceIte, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    · simp only [hm, ↓reduceIte]
      refine (sum_evalFlagPt_slot_le H a s (hB₂ _) _ (C := 1) fun r₂ => ?_).trans_eq
        (by
          push_cast
          ring)
      cases r₂ with
      | inl _ => simp
      | inr p₂ =>
        by_cases hm' : p₂.1 s.1 = s.2
        · simp_rw [show ∀ x : X, Pr[(pure (decide (p₂.1 s.1 = s.2 ∧ p₂.2 s.1 = x)) :
              ProbComp Bool)] = if p₂.2 s.1 = x then (1 : ℝ) else 0 from fun x => by
            by_cases h : p₂.2 s.1 = x <;> simp [hm', h]]
          simp
        · simp [hm']

section CylinderSlot
variable [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]

private theorem cylinderAcc_avoid_bind_le {α : Type} {P k : ℕ}
    (O : BitFixingOracle (K × (ι × Bool) × X) R P) (a : K) (s : ι × Bool) (yStar : R)
    {prog : ProbOracleComp (fun _ : K × (ι × Bool) × X => R) α} (hp : prog.IsQueryBounded k)
    (cont : α → ProbOracleComp (fun _ : K × (ι × Bool) × X => R) Bool) {C : ℝ} (hC : 0 ≤ C)
    (hcont : ∀ v J, Disjoint J O.fixed → ∀ z, (∀ u ∈ J, u.1 = a → u.2.1 = s → z u ≠ yStar) →
      cylinderAcc O.toPMF J z (cont v) ≤ (C / (Fintype.card R : ℝ)) /
        (Fintype.card R : ℝ) ^ J.card) :
    ∀ J, Disjoint J O.fixed → ∀ z, (∀ u ∈ J, u.1 = a → u.2.1 = s → z u ≠ yStar) →
      cylinderAcc O.toPMF J z (prog >>= cont) ≤
        (((k : ℝ) + C) / (Fintype.card R : ℝ)) / (Fintype.card R : ℝ) ^ J.card := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  induction hp with
  | pure v n =>
    intro J hJI z hz
    rw [pure_bind]
    refine (hcont v J hJI z hz).trans ?_
    gcongr
    cast_linarith
  | liftBind q next n _ ih =>
    intro J hJI z hz
    rw [bind_assoc]
    cases q with
    | inl m =>
      simp only [Sum.elim_inl, add_zero]
      rw [cylinderAcc_query_inl]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c J hJI z hz)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    | inr q =>
      simp only [Sum.elim_inr]
      by_cases hqI : q ∈ O.fixed
      · rw [cylinderAcc_query_inr_fixed O.toPMF J z
          (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI]
        refine (ih (O.vals q) J hJI z hz).trans ?_
        gcongr
        cast_linarith
      · by_cases hqJ : q ∈ J
        · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
          refine (ih (z q) J hJI z hz).trans ?_
          gcongr
          cast_linarith
        · rw [cylinderAcc_split_coord O.toPMF z hqJ]
          have hJI' := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
          have hcard' := Finset.card_insert_of_notMem hqJ
          have hgood (r : R) (hr : q.1 = a ∧ q.2.1 = s → r ≠ yStar) :
              cylinderAcc O.toPMF (insert q J) (Function.update z q r) (next r >>= cont) ≤
                (((n : ℝ) + C) / (Fintype.card R : ℝ)) / (Fintype.card R : ℝ) ^ (J.card + 1) := by
            simpa only [hcard'] using ih r (insert q J) hJI' _ fun u hu hua hus => by
              rcases Finset.mem_insert.mp hu with rfl | huJ
              · simpa using hr ⟨hua, hus⟩
              · simp [show u ≠ q from fun h => hqJ (h ▸ huJ), hz u huJ hua hus]
          by_cases hqs : q.1 = a ∧ q.2.1 = s
          · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ yStar)]
            have hy := (cylinderAcc_le_cylinder O.toPMF (insert q J) (Function.update z q yStar)
              (next yStar >>= cont)).trans_eq (by rw [O.toPMF_cylinder_toReal hJI', hcard'])
            refine (add_le_add hy ((Finset.sum_le_sum fun r (hr : r ∈ Finset.univ.erase yStar) =>
              hgood r fun _ => Finset.ne_of_mem_erase hr).trans
              ((Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans_eq
                (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])))).trans_eq ?_
            rw [pow_succ]
            push_cast
            field_simp [hR_pos.ne']
            ring
          · refine ((Finset.sum_le_sum fun r _ => hgood r fun h => absurd h hqs).trans_eq
              (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])).trans ?_
            rw [pow_succ]
            field_simp [hR_pos.ne']
            gcongr
            cast_linarith

private theorem cylinderAcc_evalList_avoid_le {P : ℕ}
    (O : BitFixingOracle (K × (ι × Bool) × X) R P) (a : K) (s : ι × Bool) (yStar : R)
    (q : ι × Bool → K × (ι × Bool) × X) (cont : (ι × Bool → R) →
      ProbOracleComp (fun _ : K × (ι × Bool) × X => R) Bool) {B : ℝ} (hB : 0 ≤ B) :
    ∀ (l : List (ι × Bool)), (∀ t ∈ l, (q t).2.1 ≠ s) →
      (∀ f J, Disjoint J O.fixed → ∀ z, (∀ u ∈ J, u.1 = a → u.2.1 = s → z u ≠ yStar) →
        cylinderAcc O.toPMF J z (cont f) ≤ B / (Fintype.card R : ℝ) ^ J.card) →
      ∀ J, Disjoint J O.fixed → ∀ z, (∀ u ∈ J, u.1 = a → u.2.1 = s → z u ≠ yStar) →
      cylinderAcc O.toPMF J z (evalList q yStar l >>= cont) ≤ B / (Fintype.card R : ℝ) ^ J.card
  | [], _, hcont, J, hJI, z, hz => by simpa [evalList] using hcont _ J hJI z hz
  | t :: ts, hts, hcont, J, hJI, z, hz => by
    have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
    have hqt : (q t).2.1 ≠ s := hts t List.mem_cons_self
    have ih := fun y : R => cylinderAcc_evalList_avoid_le O a s yStar q
      (fun f => cont (Function.update f t y)) hB ts
      (fun u hu => hts u (List.mem_cons_of_mem t hu)) (fun f => hcont (Function.update f t y))
    rw [show evalList q yStar (t :: ts) >>= cont = OracleComp.query (Sum.inr (q t)) >>= fun y =>
        evalList q yStar ts >>= fun f => cont (Function.update f t y) by
      simp [evalList, ProbOracleComp.query, bind_assoc]]
    by_cases hqI : q t ∈ O.fixed
    · rw [cylinderAcc_query_inr_fixed O.toPMF J z
        (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI]
      exact ih (O.vals (q t)) J hJI z hz
    · by_cases hqJ : q t ∈ J
      · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
        exact ih (z (q t)) J hJI z hz
      · rw [cylinderAcc_split_coord O.toPMF z hqJ]
        have hJI' : Disjoint (insert (q t) J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
        refine (Finset.sum_le_sum fun r _ => by
          simpa only [Finset.card_insert_of_notMem hqJ] using
            ih r (insert (q t) J) hJI' _ fun u hu hua hus => by
              rcases Finset.mem_insert.mp hu with rfl | huJ
              · exact absurd hus hqt
              · simp [show u ≠ q t from fun h => hqJ (h ▸ huJ), hz u huJ hua hus]).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
        field_simp [hR_pos.ne']

private theorem cylinderAcc_winSlot_le {P T₁ T₂ : ℕ}
    (O : BitFixingOracle (K × (ι × Bool) × X) R P) (a : K) (s : ι × Bool) (sk : ι × Bool → X)
    (yStar : R) (hyI : ∀ u ∈ O.fixed, u.1 = a → u.2.1 = s → O.vals u ≠ yStar) {B : LAdv}
    (hB₁ : ∀ c, (B (Sum.inl c)).IsQueryBounded T₁)
    (hB₂ : ∀ c, (B (Sum.inr c)).IsQueryBounded T₂) :
    Pr[evalAgainstOracle O.toPMF (winSlotProg a s sk yStar B)] ≤
      ((T₁ + T₂ + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have hleaf (m' : ι → Bool) (σ' : ι → X) J (hJI : Disjoint J O.fixed) z
      (hz : ∀ u ∈ J, u.1 = a → u.2.1 = s → z u ≠ yStar) :
      cylinderAcc O.toPMF J z (ProbOracleComp.query (a, s, σ' s.1) >>= fun y' =>
        pure (decide (m' s.1 = s.2 ∧ y' = yStar))) ≤
        ((1 : ℝ) / (Fintype.card R : ℝ)) / (Fintype.card R : ℝ) ^ J.card := by
    have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
    by_cases hm' : m' s.1 = s.2
    · change cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr (a, s, σ' s.1)) >>= _) ≤ _
      by_cases hqI : (a, s, σ' s.1) ∈ O.fixed
      · rw [cylinderAcc_query_inr_fixed O.toPMF J z
          (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI,
          decide_eq_false fun h => hyI _ hqI rfl rfl h.2, cylinderAcc_pure_false]
        positivity
      · by_cases hqJ : (a, s, σ' s.1) ∈ J
        · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ,
            decide_eq_false fun h => hz _ hqJ rfl rfl h.2, cylinderAcc_pure_false]
          positivity
        · rw [cylinderAcc_split_coord O.toPMF z hqJ, Finset.sum_eq_single yStar
            (fun _ _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h),
            decide_eq_true ⟨hm', rfl⟩, cylinderAcc_pure_true,
            O.toPMF_cylinder_toReal (Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩),
            Finset.card_insert_of_notMem hqJ, pow_succ]
          field_simp [hR_pos.ne']
          exact le_rfl
    · unfold cylinderAcc
      rw [Finset.sum_eq_zero fun H _ => by simp [hm', run_query]]
      positivity
  have hst := cylinderAcc_evalList_avoid_le O a s yStar (fun t => (a, t, sk t))
    (fun pk0 => B (Sum.inl (a, Function.update pk0 s yStar)) >>= fun r₁ => match r₁ with
      | .inr _ => pure false
      | .inl (m, st) => if m s.1 = s.2 then pure false
        else B (Sum.inr (st, lamportSign sk m)) >>= fun r₂ => match r₂ with
          | .inl _ => pure false
          | .inr (m', σ') => ProbOracleComp.query (a, s, σ' s.1) >>= fun y' =>
              pure (decide (m' s.1 = s.2 ∧ y' = yStar)))
    (B := ((T₁ + T₂ + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) (by positivity)
    (Finset.univ.erase s).toList (fun t ht => (Finset.mem_erase.mp (Finset.mem_toList.mp ht)).1)
    (fun pk0 J hJI z hz => (cylinderAcc_avoid_bind_le O a s yStar
      (hB₁ (a, Function.update pk0 s yStar)) _ (C := (T₂ : ℝ) + 1) (by positivity)
      (fun r₁ J₁ hJ₁ z₁ hz₁ => by
        cases r₁ with
        | inr _ => exact (cylinderAcc_pure_false _ _ _).le.trans (by positivity)
        | inl p₁ =>
          by_cases hm : p₁.1 s.1 = s.2
          · simp only [hm, ↓reduceIte, cylinderAcc_pure_false]
            positivity
          · simp only [hm, ↓reduceIte]
            exact cylinderAcc_avoid_bind_le O a s yStar (hB₂ _) _ (C := 1) zero_le_one
              (fun r₂ J₂ hJ₂ z₂ hz₂ => by
                cases r₂ with
                | inl _ => exact (cylinderAcc_pure_false _ _ _).le.trans (by positivity)
                | inr p₂ => exact hleaf p₂.1 p₂.2 J₂ hJ₂ z₂ hz₂) J₁ hJ₁ z₁ hz₁)
      J hJI z hz).trans_eq (by
        push_cast
        ring))
    ∅ (Finset.disjoint_empty_left _) O.vals (fun _ h => absurd h (Finset.notMem_empty _))
  simpa only [winSlotProg, cylinderAcc_empty, Finset.card_empty, pow_zero, div_one] using hst

private theorem bfrom_winSlot_term_le {P : ℕ}
    (O : BitFixingOracle (K × (ι × Bool) × X) R P) (a : K) (s : ι × Bool) (sk : ι × Bool → X)
    (B : LAdv) (x : X) :
    let bad := O.fixed.filter fun u => u.1 = a ∧ u.2.1 = s
    (∑ H, (O.toPMF H).toReal *
      Pr[(winSlotProg a s sk (H (a, s, x)) B).run fun z => pure (H z)]) ≤
      (if x ∈ bad.image (fun u => u.2.2) then (1 : ℝ) else 0) +
        (Fintype.card R : ℝ)⁻¹ * ∑ y : R,
          (Pr[evalAgainstOracle O.toPMF (winSlotProg a s sk y B)] +
            ∑ H, (O.toPMF H).toReal * Pr[hitSlotTwo H a s sk y x B]) := by
  intro bad
  by_cases hx : x ∈ bad.image fun u => u.2.2
  · rw [ite_eq_left hx]
    exact ((Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
      (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal _)).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [ite_eq_right hx, zero_add]
    have hnotfix : (a, s, x) ∉ O.fixed := fun h =>
      hx (Finset.mem_image.mpr ⟨(a, s, x), Finset.mem_filter.mpr ⟨h, rfl, rfl⟩, rfl⟩)
    have hupd := congrArg (fun ν : PMF (K × (ι × Bool) × X → R) =>
      Pr[ν.bind fun H => ProbComp.eval
        ((winSlotProg a s sk (H (a, s, x)) B).run fun z => pure (H z))])
      (O.toPMF_bind_update_uniform hnotfix).symm
    simp only [pmf_norm, Function.update_self, Probability.PMF.bind_apply_toReal,
      Probability.PMF.uniformOfFintype_apply_toReal] at hupd
    rw [hupd]
    have hswap : (∑ H, (O.toPMF H).toReal * ∑ y : R, (Fintype.card R : ℝ)⁻¹ *
          Pr[(winSlotProg a s sk y B).run fun z => pure (Function.update H (a, s, x) y z)]) =
        (Fintype.card R : ℝ)⁻¹ * ∑ y : R, ∑ H, (O.toPMF H).toReal *
          Pr[(winSlotProg a s sk y B).run fun z => pure (Function.update H (a, s, x) y z)] := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun H _ => mul_left_comm _ _ _
    rw [hswap]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
    rw [evalAgainstOracle, Probability.PMF.bind_apply_toReal, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun H _ => (mul_le_mul_of_nonneg_left
      (winSlotProg_update_le_blind_add_hit H a s sk y x B) ENNReal.toReal_nonneg).trans_eq
      (mul_add _ _ _)

private theorem bfrom_winSlot_fixed_sk_le [Nonempty X] {P T₁ T₂ : ℕ}
    (O : BitFixingOracle (K × (ι × Bool) × X) R P) (a : K) (s : ι × Bool) (sk : ι × Bool → X)
    (B : LAdv) (hB₁ : ∀ c, (B (Sum.inl c)).IsQueryBounded T₁)
    (hB₂ : ∀ c, (B (Sum.inr c)).IsQueryBounded T₂) :
    let bad := O.fixed.filter fun u => u.1 = a ∧ u.2.1 = s
    (Fintype.card X : ℝ)⁻¹ * ∑ x : X, ∑ H, (O.toPMF H).toReal *
      Pr[(winSlotProg a s sk (H (a, s, x)) B).run fun z => pure (H z)] ≤
      ((bad.card : ℝ) + ((T₁ + T₂ + 1 : ℕ) : ℝ)) *
        (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card R : ℝ)) := by
  intro bad
  have hX_pos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hpre : (Fintype.card R : ℝ)⁻¹ * ∑ y : R,
      Pr[evalAgainstOracle O.toPMF (winSlotProg a s sk y B)] ≤
      ((bad.card : ℝ) + ((T₁ + T₂ + 1 : ℕ) : ℝ)) / (Fintype.card R : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun y =>
      (if y ∈ bad.image O.vals then (1 : ℝ) else 0) +
        ((T₁ + T₂ + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) fun y _ => by
      by_cases hy : y ∈ bad.image O.vals
      · rw [ite_eq_left hy]
        exact (Probability.PMF.toReal_apply_le_one _ _).trans
          (le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_right hy, zero_add]
        exact cylinderAcc_winSlot_le O a s sk y (fun u hu hua hus hEq =>
          hy (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hua, hus⟩, hEq⟩)) hB₁ hB₂)
      (by positivity)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, nsmul_eq_mul,
      mul_div_cancel₀ _ hR_pos.ne', inv_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (add_le_add_left (Nat.cast_le.mpr Finset.card_image_le) _) hR_pos.le
  have hhit : ∑ x : X, (Fintype.card R : ℝ)⁻¹ * ∑ y : R,
      ∑ H, (O.toPMF H).toReal * Pr[hitSlotTwo H a s sk y x B] ≤ ((T₁ + T₂ + 1 : ℕ) : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => ((T₁ + T₂ + 1 : ℕ) : ℝ))
      fun y _ => by
        rw [Finset.sum_comm]
        refine (Finset.sum_le_sum (g := fun H => (O.toPMF H).toReal * ((T₁ + T₂ + 1 : ℕ) : ℝ))
          fun H _ => ?_).trans_eq
          (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul])
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_hitSlotTwo_le H a s sk y hB₁ hB₂)
          ENNReal.toReal_nonneg)
      (by positivity)).trans (le_of_eq (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hR_pos.ne', one_mul]))
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ => bfrom_winSlot_term_le O a s sk B x) (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  simp_rw [Finset.sum_add_distrib, mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
    show (Fintype.card X : ℝ)⁻¹ * ((Fintype.card X : ℝ) *
      ((Fintype.card R : ℝ)⁻¹ * ∑ y : R, Pr[evalAgainstOracle O.toPMF (winSlotProg a s sk y B)])) =
      (Fintype.card R : ℝ)⁻¹ * ∑ y : R, Pr[evalAgainstOracle O.toPMF (winSlotProg a s sk y B)] by
      rw [← mul_assoc, inv_mul_cancel₀ hX_pos.ne', one_mul], add_assoc]
  have h1 : (Fintype.card X : ℝ)⁻¹ * ((bad.image fun u => u.2.2).card : ℝ) ≤
      (bad.card : ℝ) / (Fintype.card X : ℝ) := by
    rw [← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) hX_pos.le
  have h2 := (mul_le_mul_of_nonneg_left hhit (inv_nonneg.mpr hX_pos.le)).trans_eq
    (inv_mul_eq_div _ _)
  change (Fintype.card X : ℝ)⁻¹ * ((bad.image fun u => u.2.2).card : ℝ) + _ ≤ _
  have hcomb : (bad.card : ℝ) / (Fintype.card X : ℝ) +
      ((bad.card : ℝ) + ((T₁ + T₂ + 1 : ℕ) : ℝ)) / (Fintype.card R : ℝ) +
      ((T₁ + T₂ + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) =
      ((bad.card : ℝ) + ((T₁ + T₂ + 1 : ℕ) : ℝ)) *
        (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card R : ℝ)) := by ring
  cast_linarith

private theorem bfrom_winSlot_avg_le [Nonempty X] {P T₁ T₂ : ℕ}
    (O : BitFixingOracle (K × (ι × Bool) × X) R P) (a : K) (s : ι × Bool) (B : LAdv)
    (hB₁ : ∀ c, (B (Sum.inl c)).IsQueryBounded T₁)
    (hB₂ : ∀ c, (B (Sum.inr c)).IsQueryBounded T₂) :
    let bad := O.fixed.filter fun u => u.1 = a ∧ u.2.1 = s
    (Fintype.card (ι × Bool → X) : ℝ)⁻¹ * ∑ sk : ι × Bool → X,
      ∑ H, (O.toPMF H).toReal *
        Pr[(winSlotProg a s sk (H (a, s, sk s)) B).run fun x => pure (H x)] ≤
      ((bad.card : ℝ) + ((T₁ + T₂ + 1 : ℕ) : ℝ)) *
        (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card R : ℝ)) := by
  intro bad
  have h := congrArg (fun ν : PMF Bool => (ν true).toReal)
    (Probability.PMF.bind_uniformOfFintype_update s fun sk =>
      O.toPMF.bind fun H => ProbComp.eval
        ((winSlotProg a s sk (H (a, s, sk s)) B).run fun z => pure (H z)))
  simp only [Function.update_self, winSlotProg_update_sk, Probability.PMF.bind_apply_toReal,
    Probability.PMF.uniformOfFintype_apply_toReal] at h
  have hresamp :
      (Fintype.card (ι × Bool → X) : ℝ)⁻¹ * ∑ sk : ι × Bool → X, ∑ H, (O.toPMF H).toReal *
          Pr[(winSlotProg a s sk (H (a, s, sk s)) B).run fun z => pure (H z)] =
      (Fintype.card (ι × Bool → X) : ℝ)⁻¹ * ∑ sk : ι × Bool → X,
        (Fintype.card X : ℝ)⁻¹ * ∑ x : X, ∑ H, (O.toPMF H).toReal *
          Pr[(winSlotProg a s sk (H (a, s, x)) B).run fun z => pure (H z)] := by
    rw [Finset.mul_sum, h]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun sk _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun H _ => mul_left_comm _ _ _
  rw [hresamp]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun sk _ => bfrom_winSlot_fixed_sk_le O a s sk B hB₁ hB₂)
    (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := ι × Bool → X)), one_mul]

end CylinderSlot

private theorem run_saltedLamportExp_le [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
    [Nonempty R] (H : K × (ι × Bool) × X → R) (B : LAdv) :
    Pr[(saltedLamportExp B).run fun x => pure (H x)] ≤
      (Fintype.card K : ℝ)⁻¹ * ∑ a : K, (Fintype.card (ι × Bool → X) : ℝ)⁻¹ *
        ∑ sk : ι × Bool → X, ∑ s : ι × Bool,
          Pr[(winSlotProg a s sk (H (a, s, sk s)) B).run fun x => pure (H x)] := by
  unfold saltedLamportExp
  rw [run_bind, run_sample, ProbComp.probability_bind]
  simp only [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) _))
  rw [run_bind, run_sample, ProbComp.probability_bind]
  simp only [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sk _ => ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) _))
  rw [← evalList_eq_foldr (fun s => (a, s, sk s)) (Classical.choice ‹Nonempty R›)]
  simpa only [← verifyList_eq_foldr] using prob_run_saltedLamport_le_sum_slots H a sk B

end SlotHelpers

/-! ### Main `BF-ROM` and `AI-ROM` Security Bounds -/

/-- **BF-ROM Salted Lamport OTS Unforgeability Bound.** Against any `P`-bit-fixing oracle `O` on
`K x (iota x Bool) x X -> R`, every adaptive one-time adversary making at most `T1` RO queries
before the signing query and `T2` RO queries after it forges in `saltedLamportExp` with probability
at most `(P / |K| + 2 * |iota| * (T1 + T2 + 1)) * (1 / |X| + 1 / |R|)`. -/
public theorem bfrom_saltedLamport_le {K ι X R State : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    [Fintype X] [Nonempty X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R]
    {P T₁ T₂ : ℕ} (O : BitFixingOracle (K × (ι × Bool) × X) R P)
    (B : (K × (ι × Bool → R)) ⊕ (State × (ι → X)) →
      ProbOracleComp (fun _ : K × (ι × Bool) × X => R)
        (((ι → Bool) × State) ⊕ ((ι → Bool) × (ι → X))))
    (hB₁ : ∀ c, (B (Sum.inl c)).IsQueryBounded T₁)
    (hB₂ : ∀ c, (B (Sum.inr c)).IsQueryBounded T₂) :
    (Game.succProbability (bfromGame O saltedLamportExp B) : ℝ) ≤
      ((P : ℝ) / (Fintype.card K : ℝ) +
        2 * (Fintype.card ι : ℝ) * ((T₁ + T₂ + 1 : ℕ) : ℝ)) *
        (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card R : ℝ)) := by
  have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hpart : ∑ a : K, ∑ s : ι × Bool,
      (O.fixed.filter fun u => u.1 = a ∧ u.2.1 = s).card = O.fixed.card := by
    trans ∑ p : K × (ι × Bool), (O.fixed.filter fun u => (u.1, u.2.1) = p).card
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => ?_
      congr 1
    · exact (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm
  have hsplit : (Game.succProbability (bfromGame O saltedLamportExp B) : ℝ) ≤
      (Fintype.card K : ℝ)⁻¹ * ∑ a : K, ∑ s : ι × Bool,
        (Fintype.card (ι × Bool → X) : ℝ)⁻¹ * ∑ sk : ι × Bool → X,
          ∑ H, (O.toPMF H).toReal *
            Pr[(winSlotProg a s sk (H (a, s, sk s)) B).run fun x => pure (H x)] := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    refine (Finset.sum_le_sum fun H _ =>
      mul_le_mul_of_nonneg_left (run_saltedLamportExp_le H B) ENNReal.toReal_nonneg).trans_eq ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := ι × Bool → X))]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun sk _ =>
      Finset.sum_congr rfl fun H _ => by ring
  refine hsplit.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
    Finset.sum_le_sum fun s _ => bfrom_winSlot_avg_le O a s B hB₁ hB₂) (by positivity)).trans ?_)
  have hsum_cast : (∑ a : K, ∑ s : ι × Bool,
      ((O.fixed.filter fun u => u.1 = a ∧ u.2.1 = s).card : ℝ)) ≤ (P : ℝ) := by
    exact_mod_cast hpart.trans_le O.card_le
  have hlhs : (Fintype.card K : ℝ)⁻¹ * ∑ a : K, ∑ s : ι × Bool,
      (((O.fixed.filter fun u => u.1 = a ∧ u.2.1 = s).card : ℝ) + ((T₁ + T₂ + 1 : ℕ) : ℝ)) *
        (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card R : ℝ)) =
      ((∑ a : K, ∑ s : ι × Bool,
          ((O.fixed.filter fun u => u.1 = a ∧ u.2.1 = s).card : ℝ)) / (Fintype.card K : ℝ) +
        2 * (Fintype.card ι : ℝ) * ((T₁ + T₂ + 1 : ℕ) : ℝ)) *
        (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card R : ℝ)) := by
    simp only [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
    field_simp [hK_pos.ne']
    push_cast
    ring
  rw [hlhs]
  gcongr

/-- **AI-ROM Salted Lamport OTS Unforgeability Bound.** -/
public theorem airom_saltedLamport_le {K ι X R State : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    [Fintype X] [Nonempty X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R]
    {S T P : ℕ}
    (A : AIROMAdversary (K × (ι × Bool) × X) R S
      ((K × (ι × Bool → R)) ⊕ (State × (ι → X)))
      (((ι → Bool) × State) ⊕ ((ι → Bool) × (ι → X))))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedLamportGame A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) *
          ((2 * T + 3 * Fintype.card ι : ℕ) : ℝ) / (P : ℝ)) *
          (((P : ℝ) / (Fintype.card K : ℝ) +
            2 * (Fintype.card ι : ℝ) * ((2 * T + 1 : ℕ) : ℝ)) *
            (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card R : ℝ))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le saltedLamportExp
    (fun _ hB =>
      (isQueryBounded_saltedLamportExp (fun c => hB (.inl c)) (fun c => hB (.inr c))).mono
        (by omega))
    A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability, show T + T + 1 = 2 * T + 1 by omega] using
        bfrom_saltedLamport_le O (A.online σ)
          (fun c => hA.online_bounded σ (.inl c)) (fun c => hA.online_bounded σ (.inr c))

/-- **AI-ROM Salted Lamport OTS Unforgeability Bound in the Standard Regime
`(S + slack) * (2 * T + 3 * |iota|) <= P`.** -/
public theorem airom_saltedLamport_le_two {K ι X R State : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    [Fintype X] [Nonempty X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R]
    {S T P : ℕ}
    (A : AIROMAdversary (K × (ι × Bool) × X) R S
      ((K × (ι × Bool → R)) ⊕ (State × (ι → X)))
      (((ι → Bool) × State) ⊕ ((ι → Bool) × (ι → X))))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((2 * T + 3 * Fintype.card ι : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedLamportGame A) : ℝ) ≤
      2 * (((P : ℝ) / (Fintype.card K : ℝ) +
            2 * (Fintype.card ι : ℝ) * ((2 * T + 1 : ℕ) : ℝ)) *
            (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card R : ℝ))) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hT0 : 2 * T + 3 * Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    have hzero : (Game.succProbability (saltedLamportGame A) : ℝ) = 0 := by
      refine le_antisymm ?_ (NNReal.coe_nonneg _)
      rw [Game.coe_succProbability, saltedLamportGame, airomGame, Probability.PMF.bind_apply_toReal]
      refine (Finset.sum_le_sum (g := fun _ => (0 : ℝ)) fun H _ => ?_).trans_eq
        Finset.sum_const_zero
      refine (mul_le_mul_of_nonneg_left
        ((run_saltedLamportExp_le H (A.online (A.preprocess H))).trans_eq ?_)
        ENNReal.toReal_nonneg).trans_eq (mul_zero _)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero, mul_zero]
    rw [hzero]
    positivity
  · have hT_pos : (0 : ℝ) < ((2 * T + 3 * Fintype.card ι : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hT0
    have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
    have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
    have hexp_le : Real.exp (Real.log 2 * ((S : ℝ) + slack) *
        ((2 * T + 3 * Fintype.card ι : ℕ) : ℝ) / (P : ℝ)) ≤ 2 :=
      (Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr
        (by nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]))).trans_eq
        (Real.exp_log two_pos)
    exact (airom_saltedLamport_le A hA hP hslack).trans
      (add_le_add (mul_le_mul_of_nonneg_right hexp_le (by positivity)) le_rfl)

/-- **Asymptotic `AI-ROM` Salted Lamport OTS Unforgeability.** -/
public theorem negligible_airom_saltedLamport
    {K ι X R State : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {S T : ℕ → ℕ}
    (hι : PolynomiallyBounded (fun n => Fintype.card (ι n))) (hT : PolynomiallyBounded T)
    (hKX : ∀ᶠ n in Filter.atTop,
      (S n + n + 1) * 2 ^ n ≤ Fintype.card (K n) * Fintype.card (X n))
    (hKR : ∀ᶠ n in Filter.atTop,
      (S n + n + 1) * 2 ^ n ≤ Fintype.card (K n) * Fintype.card (R n))
    (hX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (hR : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (R n))
    (A : ∀ n, AIROMAdversary (K n × (ι n × Bool) × X n) (R n) (S n)
      ((K n × (ι n × Bool → R n)) ⊕ (State n × (ι n → X n)))
      (((ι n → Bool) × State n) ⊕ ((ι n → Bool) × (ι n → X n))))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedLamportGame (A n))) := by
  let q : ℕ → ℕ := fun n => 2 * T n + 3 * Fintype.card (ι n)
  let poly : ℕ → ℕ := fun n => 4 * (q n + 2 * Fintype.card (ι n) * (2 * T n + 1))
  have hq : PolynomiallyBounded q :=
    ((PolynomiallyBounded.const 2).mul hT).add ((PolynomiallyBounded.const 3).mul hι)
  have hpoly : PolynomiallyBounded poly :=
    (PolynomiallyBounded.const 4).mul (hq.add (((PolynomiallyBounded.const 2).mul hι).mul
      (((PolynomiallyBounded.const 2).mul hT).add (.const 1))))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedLamportGame (A n)) : ℝ) ≤
        (poly n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hKX, hKR, hX, hR] with n hKXn hKRn hXn hRn
    set P : ℕ := (S n + (n + 1)) * q n
    have hb := airom_saltedLamport_le_two (A n) (hA n) (P := P)
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) (le_of_eq (by
        dsimp only [P, q]
        push_cast
        ring))
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hdiv (D : ℕ) (hKD : (S n + n + 1) * 2 ^ n ≤ Fintype.card (K n) * D) (hD : 2 ^ n ≤ D) :
        ((P : ℝ) / (Fintype.card (K n) : ℝ) +
          2 * (Fintype.card (ι n) : ℝ) * ((2 * T n + 1 : ℕ) : ℝ)) * (1 / (D : ℝ)) ≤
          ((q n + 2 * Fintype.card (ι n) * (2 * T n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      have hKD' : ((S n + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
          (Fintype.card (K n) : ℝ) * (D : ℝ) := by exact_mod_cast (add_assoc (S n) n 1 ▸ hKD)
      have hD' : (2 : ℝ) ^ n ≤ (D : ℝ) := by exact_mod_cast hD
      have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (by positivity) hD'
      have hK_pos : (0 : ℝ) < Fintype.card (K n) := by exact_mod_cast Fintype.card_pos (α := K n)
      have h1 : (P : ℝ) / ((Fintype.card (K n) : ℝ) * (D : ℝ)) ≤ (q n : ℝ) / (2 : ℝ) ^ n := by
        rw [div_le_div_iff₀ (mul_pos hK_pos hD_pos) (by positivity)]
        calc (P : ℝ) * (2 : ℝ) ^ n
            = (((S n + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n) * (q n : ℝ) := by
              dsimp only [P]
              push_cast
              ring
          _ ≤ ((Fintype.card (K n) : ℝ) * (D : ℝ)) * (q n : ℝ) :=
              mul_le_mul_of_nonneg_right hKD' (Nat.cast_nonneg _)
          _ = (q n : ℝ) * ((Fintype.card (K n) : ℝ) * (D : ℝ)) := by ring
      have h2 : 2 * (Fintype.card (ι n) : ℝ) * ((2 * T n + 1 : ℕ) : ℝ) / (D : ℝ) ≤
          2 * (Fintype.card (ι n) : ℝ) * ((2 * T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr
      have hadd := add_le_add h1 h2
      rw [show (P : ℝ) / ((Fintype.card (K n) : ℝ) * (D : ℝ)) +
          2 * (Fintype.card (ι n) : ℝ) * ((2 * T n + 1 : ℕ) : ℝ) / (D : ℝ) =
          ((P : ℝ) / (Fintype.card (K n) : ℝ) +
            2 * (Fintype.card (ι n) : ℝ) * ((2 * T n + 1 : ℕ) : ℝ)) * (1 / (D : ℝ)) by ring,
        show (q n : ℝ) / (2 : ℝ) ^ n +
          2 * (Fintype.card (ι n) : ℝ) * ((2 * T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n =
          ((q n + 2 * Fintype.card (ι n) * (2 * T n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n by
          push_cast
          ring] at hadd
      exact hadd
    have htX := hdiv (Fintype.card (X n)) hKXn hXn
    have htR := hdiv (Fintype.card (R n)) hKRn hRn
    have hrhs : 4 * (((q n + 2 * Fintype.card (ι n) * (2 * T n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) =
        (poly n : ℝ) / (2 : ℝ) ^ n := by
      dsimp only [poly]
      push_cast
      ring
    linarith
  negligible eventually hle

/-! ### Unsalted Fixed-Advice Separation Witness -/

private noncomputable def unsaltedLamportEmb {ι X R : Type}
    [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype R] [DecidableEq R]
    {S : ℕ} (hS : Fintype.card (ι × R → X) ≤ 2 ^ S) : (ι × R → X) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hS))

private noncomputable def unsaltedLamportTable {ι X R : Type} [Nonempty X]
    (H : Unit × (ι × Bool) × X → R) : ι × R → X :=
  open scoped Classical in
  fun ⟨i, y⟩ => Function.extend (fun x : X => H ((), (i, true), x)) id
    (fun _ => Classical.choice ‹Nonempty X›) y

/-- Zero-RO-query preprocessing adversary against unsalted (`K = Unit`) Lamport OTS storing a
preimage lookup table `iota x R -> X` whenever `|iota x R -> X| <= 2 ^ S`. -/
public noncomputable def unsaltedLamportTableAdversary {ι X R : Type}
    [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X] [Fintype R] [DecidableEq R] {S : ℕ}
    (hS : Fintype.card (ι × R → X) ≤ 2 ^ S) :
    AIROMAdversary (Unit × (ι × Bool) × X) R S
      ((Unit × (ι × Bool → R)) ⊕ ((ι × Bool → R) × (ι → X)))
      (((ι → Bool) × (ι × Bool → R)) ⊕ ((ι → Bool) × (ι → X))) where
  preprocess H := unsaltedLamportEmb hS (unsaltedLamportTable H)
  online σ c :=
    match c with
    | .inl (_, pk) => pure (Sum.inl (fun _ => false, pk))
    | .inr (pk, _) => pure (Sum.inr (fun _ => true,
        fun i => Function.invFun (unsaltedLamportEmb hS) σ (i, pk (i, true))))

/-- `unsaltedLamportTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedLamportTableAdversary_isQueryBounded {ι X R : Type}
    [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X] [Fintype R] [DecidableEq R] {S : ℕ}
    (hS : Fintype.card (ι × R → X) ≤ 2 ^ S) :
    (unsaltedLamportTableAdversary hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedLamportTableAdversary]
    cases c <;> exact .pure _ 0

/-- **Unsalted Lamport OTS Fixed-Advice Break.** Whenever `iota` is nonempty and
`|iota x R -> X| <= 2 ^ S`, `unsaltedLamportTableAdversary` breaks unsalted Lamport OTS with exact
probability `1`. -/
public theorem succProbability_unsaltedLamportTableAdversary_eq_one {ι X R : Type}
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ}
    (hS : Fintype.card (ι × R → X) ≤ 2 ^ S) :
    Game.succProbability (saltedLamportGame (unsaltedLamportTableAdversary hS)) = 1 := by
  classical
  have hgame : saltedLamportGame (unsaltedLamportTableAdversary hS) = PMF.pure true := by
    unfold saltedLamportGame airomGame saltedLamportExp unsaltedLamportTableAdversary
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ =>
      ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ =>
      ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ =>
      ?_).trans (PMF.bind_const _ _)
    cases a
    rw [← evalList_eq_foldr, run_evalList, ProbComp.eval_pure, PMF.pure_bind]
    simp only [run_pure, ProbComp.eval_pure, PMF.pure_bind, Finset.mem_toList, Finset.mem_univ,
      ↓reduceIte]
    have hinv := Function.leftInverse_invFun (unsaltedLamportEmb hS).injective
      (unsaltedLamportTable H)
    have hne : (fun _ : ι => true) ≠ (fun _ : ι => false) := fun h => by
      have := congrFun h (Classical.choice ‹Nonempty ι›)
      simp at this
    have hv : ∀ i ∈ (Finset.univ : Finset ι).toList,
        H ((), (i, true), unsaltedLamportTable H (i, H ((), (i, true), sk (i, true)))) =
          H ((), (i, true), sk (i, true)) := fun i _ => by
      have hex : ∃ x : X, H ((), (i, true), x) = H ((), (i, true), sk (i, true)) :=
        ⟨sk (i, true), rfl⟩
      simpa only [unsaltedLamportTable, Function.extend_def, dite_eq_left hex, id_eq] using
        Classical.choose_spec hex
    rw [hinv]
    simp only [run_bind, run_pure, pure_bind]
    rw [← verifyList_eq_foldr (a := PUnit.unit) (pk := fun s => H (PUnit.unit, s, sk s))
      (m := fun _ => true)
      (σ := fun i => unsaltedLamportTable H (i, H (PUnit.unit, (i, true), sk (i, true)))),
      run_verifyList, pure_bind]
    simp only [ProbComp.eval_pure]
    exact congrArg PMF.pure (Bool.and_eq_true _ _ |>.mpr
      ⟨decide_eq_true hne, @decide_eq_true _ (List.decidableBAll _ _) hv⟩)
  rw [hgame]
  simp [Game.succProbability]

/-- **Salted vs. Unsalted Lamport OTS Separation Witness.** On `iota = Unit`, `X = R = BitString 6`,
`S = 384`, and `T = 0`, unsalted Lamport OTS is broken with probability `1` while every
`(384, 0)`-`AI-ROM` adversary against salted Lamport OTS (`K = BitString 16`) succeeds with
probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_ots_separation :
    (∃ (hS : Fintype.card (Unit × BitString 6 → BitString 6) ≤ 2 ^ 384),
      (unsaltedLamportTableAdversary hS).IsQueryBounded 0 ∧
      Game.succProbability (saltedLamportGame (unsaltedLamportTableAdversary hS)) = 1) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (BitString 16 × (Unit × Bool) × BitString 6) (BitString 6) 384
        ((BitString 16 × (Unit × Bool → BitString 6)) ⊕ (State × (Unit → BitString 6)))
        (((Unit → Bool) × State) ⊕ ((Unit → Bool) × (Unit → BitString 6)))),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedLamportGame A) : ℝ) < 1 / 4) := by
  have h6_card : Fintype.card (BitString 6) = 2 ^ 6 := by simp [BitString]
  have hK_card : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  constructor
  · have hS : Fintype.card (Unit × BitString 6 → BitString 6) ≤ 2 ^ 384 := by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_unit, one_mul, h6_card, ← pow_mul]
      exact le_of_eq (congrArg (2 ^ ·) (by norm_num))
    exact ⟨hS, unsaltedLamportTableAdversary_isQueryBounded hS,
      succProbability_unsaltedLamportTableAdversary_eq_one hS⟩
  · intro State A hA
    have h := airom_saltedLamport_le_two (T := 0) (P := 1164) (slack := 4)
      A hA (by norm_num) (by simp; norm_num)
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hK_card, h6_card, Fintype.card_unit, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

/-! ### Non-vacuity Witnesses -/

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 16 × (Unit × Bool) × Fin 8) (Fin 8) 2)
      saltedLamportExp (fun _ => pure (Sum.inl (fun _ => false, ())))) : ℝ) ≤ 17 / 32 :=
  (bfrom_saltedLamport_le _ _ (fun _ => .pure _ 0) (fun _ => .pure _ 0)).trans_eq
    (by simp; norm_num)

private example :
    Game.succProbability (saltedLamportGame
      (unsaltedLamportTableAdversary (ι := Unit) (X := Fin 2) (R := Fin 2) (S := 2) (by decide))) =
      1 :=
  succProbability_unsaltedLamportTableAdversary_eq_one _

end Cslib.Crypto.AIROM
