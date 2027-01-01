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
* `Cslib.Crypto.AIROM.saltedLamportExp`, `Cslib.Crypto.AIROM.saltedLamportSlotExp`,
  `Cslib.Crypto.AIROM.saltedLamportGame`: adaptive EUF-1-CMA experiment, single-slot
  forging experiment, and `AI-ROM` game.
* `Cslib.Crypto.AIROM.unsaltedLamportTableAdversary`: zero-RO-query preprocessing adversary storing
  a preimage table `iota x R -> X` for `K = Unit`.

## Main results

* `Cslib.Crypto.AIROM.saltedLamport_verify_sign`: honest Lamport signatures always verify.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedLamportExp`: query-complexity lift.
* `Cslib.Crypto.AIROM.evalAgainstOracle_saltedLamportSlot_le`,
  `Cslib.Crypto.AIROM.sum_saltedLamportSlotExp_update_le`,
  `Cslib.Crypto.AIROM.bfrom_saltedLamport_slot_le`,
  `Cslib.Crypto.AIROM.saltedLamportExp_run_le_sum_slots`: single-slot cylinder avoidance,
  preimage planting, `BF-ROM` unforgeability, and full-game slot-union decomposition.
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

/-- Single-slot EUF-1-CMA experiment for salted Lamport OTS: fixes slot `s`'s public key entry to
`yStar`, generates all remaining public key entries from `sk`, and accepts iff the adversary omits
`s` in its signing query and outputs a forgery targeting `s` whose query hashes to `yStar`. -/
@[expose] public noncomputable def saltedLamportSlotExp {K ι X R State : Type}
    [Fintype ι] [DecidableEq ι] [DecidableEq R]
    (a : K) (s : ι × Bool) (sk : ι × Bool → X) (yStar : R)
    (B : (K × (ι × Bool → R)) ⊕ (State × (ι → X)) →
      ProbOracleComp (fun _ : K × (ι × Bool) × X => R)
        (((ι → Bool) × State) ⊕ ((ι → Bool) × (ι → X)))) :
    ProbOracleComp (fun _ : K × (ι × Bool) × X => R) Bool := do
  let pk0 ← (Finset.univ.erase s).toList.foldr
    (fun t acc => ProbOracleComp.query (a, t, sk t) >>= fun y =>
      acc >>= fun f => pure (Function.update f t y))
    (pure fun _ => yStar)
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

private theorem evalList_congr [DecidableEq β] (q₁ q₂ : β → D) (d : R) :
    ∀ {l : List β}, (∀ b ∈ l, q₁ b = q₂ b) → evalList q₁ d l = evalList q₂ d l
  | [], _ => rfl
  | b :: bs, h => by
    simp [evalList, h b List.mem_cons_self,
      evalList_congr q₁ q₂ d fun c hc => h c (List.mem_cons_of_mem b hc)]

private theorem run_evalList_update [DecidableEq β] [DecidableEq D] (H : D → R) (q : β → D)
    (d : R) (p : D) (y' : R) {l : List β} (hp : ∀ b ∈ l, q b ≠ p) :
    (evalList q d l).run (fun x => pure (Function.update H p y' x)) =
      (evalList q d l).run (fun x => pure (H x)) := by
  rw [run_evalList, run_evalList]
  congr 1
  funext b
  by_cases hb : b ∈ l <;> simp [hb, Function.update_of_ne, hp]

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

private theorem sum_toPMF_eval_eq_avg_update {D : Type} [Fintype D] [DecidableEq D] [Fintype R]
    [Nonempty R] {P : ℕ} (O : BitFixingOracle D R P) {q : D} (hq : q ∉ O.fixed)
    (f : R → ProbOracleComp (fun _ : D => R) Bool) :
    ∑ H, (O.toPMF H).toReal * Pr[(f (H q)).run fun z => pure (H z)] =
      (Fintype.card R : ℝ)⁻¹ * ∑ y : R, ∑ H, (O.toPMF H).toReal *
        Pr[(f y).run fun z => pure (Function.update H q y z)] := by
  have hupd := congrArg (fun ν : PMF (D → R) =>
    Pr[ν.bind fun H => ProbComp.eval ((f (H q)).run fun z => pure (H z))])
    (O.toPMF_bind_update_uniform hq).symm
  simp only [pmf_norm, Function.update_self, Probability.PMF.bind_apply_toReal,
    Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum] at hupd
  rw [hupd, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun H _ => mul_left_comm _ _ _

end Helpers

section SlotHelpers
variable {K ι X R State : Type} [Fintype ι] [DecidableEq ι] [DecidableEq R]

local notation "LAdv" =>
  (K × (ι × Bool → R)) ⊕ (State × (ι → X)) →
    ProbOracleComp (fun _ : K × (ι × Bool) × X => R)
      (((ι → Bool) × State) ⊕ ((ι → Bool) × (ι → X)))

private noncomputable def winSlotCont (a : K) (s : ι × Bool) (sk : ι × Bool → X) (yStar : R)
    (B : LAdv) : (((ι → Bool) × State) ⊕ ((ι → Bool) × (ι → X))) →
    ProbOracleComp (fun _ : K × (ι × Bool) × X => R) Bool := fun r₁ =>
  match r₁ with
  | .inr _ => pure false
  | .inl (m, st) => if m s.1 = s.2 then pure false
    else B (Sum.inr (st, lamportSign sk m)) >>= fun r₂ => match r₂ with
      | .inl _ => pure false
      | .inr (m', σ') => ProbOracleComp.query (a, s, σ' s.1) >>= fun y' =>
          pure (decide (m' s.1 = s.2 ∧ y' = yStar))

private theorem saltedLamportSlotExp_eq (a : K) (s : ι × Bool) (sk : ι × Bool → X) (yStar : R)
    (B : LAdv) :
    saltedLamportSlotExp a s sk yStar B =
      evalList (fun t => (a, t, sk t)) yStar (Finset.univ.erase s).toList >>= fun pk0 =>
        B (Sum.inl (a, Function.update pk0 s yStar)) >>= winSlotCont a s sk yStar B := by
  simp only [saltedLamportSlotExp, evalList_eq_foldr]
  rfl

private theorem saltedLamportSlotExp_update_sk (a : K) (s : ι × Bool) (sk : ι × Bool → X)
    (xStar : X) (yStar : R) (B : LAdv) :
    saltedLamportSlotExp a s (Function.update sk s xStar) yStar B =
      saltedLamportSlotExp a s sk yStar B := by
  rw [saltedLamportSlotExp_eq, saltedLamportSlotExp_eq, evalList_congr
    (fun t => (a, t, Function.update sk s xStar t)) (fun t => (a, t, sk t)) yStar fun t ht => by
      simp [Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_toList.mp ht)).1]]
  refine congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun
    | .inr _ => rfl
    | .inl (m, st) => by
      by_cases hm : m s.1 = s.2
      · simp [winSlotCont, hm]
      · have hsgn : lamportSign (Function.update sk s xStar) m = lamportSign sk m :=
          funext fun i => Function.update_of_ne
            (fun h => hm (congrArg Prod.snd h ▸ congrArg Prod.fst h ▸ rfl)) _ _
        simp only [winSlotCont, hm, ↓reduceIte, hsgn]))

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
      ∑ s : ι × Bool,
        Pr[(saltedLamportSlotExp a s sk (H (a, s, sk s)) B).run fun x => pure (H x)] := by
  have hslot (s : ι × Bool) :
      Pr[(saltedLamportSlotExp a s sk (H (a, s, sk s)) B).run fun x => pure (H x)] =
        Pr[(B (Sum.inl (a, lamportPk H a sk)) >>= fun
          | .inr _ => pure false
          | .inl (m, st) => B (Sum.inr (st, lamportSign sk m)) >>= fun
              | .inl _ => pure false
              | .inr (m', σ') => if m s.1 = s.2 then pure false
                else ProbOracleComp.query (a, s, σ' s.1) >>= fun y' =>
                  pure (decide (m' s.1 = s.2 ∧ y' = lamportPk H a sk s))).run
          fun x => pure (H x)] := by
    rw [saltedLamportSlotExp_eq, run_bind, run_evalList, pure_bind,
      show Function.update (fun t => if t ∈ (Finset.univ.erase s).toList
        then H (a, t, sk t) else H (a, s, sk s)) s (H (a, s, sk s)) = lamportPk H a sk from
        funext fun t => by by_cases ht : t = s <;> simp [ht, lamportPk]]
    simp only [winSlotCont, run_bind, ProbComp.eval_bind]
    refine congrArg (fun ν : PMF Bool => (ν true).toReal) (congrArg (PMF.bind _) (funext fun
      | .inr _ => rfl
      | .inl (m, st) => by
        by_cases hm : m s.1 = s.2
        · simp only [hm, ↓reduceIte, run_bind, ProbComp.eval_bind, run_pure, ProbComp.eval_pure]
          exact (PMF.bind_const _ _).symm.trans (congrArg (PMF.bind _) (funext fun
            | .inl _ => by simp | .inr (_, _) => by simp))
        · simp only [hm, ↓reduceIte, lamportPk]
          rfl))
  simp_rw [hslot]
  rw [run_bind, run_evalList, pure_bind, show (fun b =>
    if b ∈ (Finset.univ : Finset (ι × Bool)).toList
      then H (a, b, sk b) else Classical.choice ‹Nonempty R›) = lamportPk H a sk from
    funext fun b => by simp [lamportPk]]
  refine prob_run_bind_le_sum H (B (Sum.inl (a, lamportPk H a sk))) _ _ fun
    | .inr _ => by simp
    | .inl (m, st) => prob_run_bind_le_sum H (B (Sum.inr (st, lamportSign sk m))) _ _ fun
      | .inl _ => by simp
      | .inr (m', σ') => by
        simp only [run_bind, run_verifyList, pure_bind, run_pure]
        by_cases h : m' ≠ m ∧ ∀ i : ι, H (a, (i, m' i), σ' i) = lamportPk H a sk (i, m' i)
        · obtain ⟨i, hi⟩ := Function.ne_iff.mp h.1
          have hwin : (1 : ℝ) ≤ Pr[(if m i = m' i then pure false else ProbOracleComp.query
              (a, (i, m' i), σ' i) >>= fun y' =>
              pure (decide (m' i = m' i ∧ y' = lamportPk H a sk (i, m' i))) :
              ProbOracleComp (fun _ : K × (ι × Bool) × X => R) Bool).run fun x => pure (H x)] :=
            by simp [hi.symm, h.2 i, run_query]
          exact (by simp [h.1, h.2] : _ = (1 : ℝ)).le.trans (hwin.trans (Finset.single_le_sum
            (f := fun s : ι × Bool => Pr[(if m s.1 = s.2 then pure false else ProbOracleComp.query
              (a, s, σ' s.1) >>= fun y' =>
              pure (decide (m' s.1 = s.2 ∧ y' = lamportPk H a sk s))).run fun x => pure (H x)])
            (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (i, m' i))))
        · exact (by simp [h] : _ = (0 : ℝ)).le.trans (Finset.sum_nonneg fun _ _ =>
            ENNReal.toReal_nonneg)

/-- Full-experiment slot union bound: for any fixed oracle `H`, the acceptance probability of
`saltedLamportExp` is at most the average over `(a, sk)` of the sum over slots `s` of
`saltedLamportSlotExp a s sk (H (a, s, sk s))`. -/
public theorem saltedLamportExp_run_le_sum_slots [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
    [Nonempty R] (H : K × (ι × Bool) × X → R) (B : LAdv) :
    Pr[(saltedLamportExp B).run fun x => pure (H x)] ≤
      (Fintype.card K : ℝ)⁻¹ * ∑ a : K, (Fintype.card (ι × Bool → X) : ℝ)⁻¹ *
        ∑ sk : ι × Bool → X, ∑ s : ι × Bool,
          Pr[(saltedLamportSlotExp a s sk (H (a, s, sk s)) B).run fun x => pure (H x)] := by
  unfold saltedLamportExp
  rw [run_bind, run_sample, ProbComp.probability_bind]
  simp only [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
  rw [run_bind, run_sample, ProbComp.probability_bind]
  simp only [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sk _ => ?_) (by positivity)
  rw [← evalList_eq_foldr (fun s => (a, s, sk s)) (Classical.choice ‹Nonempty R›)]
  simpa only [← verifyList_eq_foldr] using prob_run_saltedLamport_le_sum_slots H a sk B

private noncomputable def hitSlotTwo [DecidableEq K] [DecidableEq X]
    (H : K × (ι × Bool) × X → R) (a : K) (s : ι × Bool) (sk : ι × Bool → X) (yStar : R)
    (xStar : X) (B : LAdv) : ProbComp Bool :=
  let pk : ι × Bool → R := Function.update
    (fun t => if t ∈ (Finset.univ.erase s).toList then H (a, t, sk t) else yStar) s yStar
  evalFlagPt H (a, s, xStar) false (B (Sum.inl (a, pk))) fun
    | .inr _ => pure false
    | .inl (m, st) => if m s.1 = s.2 then pure false
      else evalFlagPt H (a, s, xStar) false (B (Sum.inr (st, lamportSign sk m))) fun
        | .inl _ => pure false
        | .inr (m', σ') => pure (decide (m' s.1 = s.2 ∧ σ' s.1 = xStar))

/-- Single-slot preimage planting bound: updating `H (a, s, x) := yStar` over all `x : X`
increases the acceptance probability of `saltedLamportSlotExp` by at most `T1 + T2 + 1`. -/
public theorem sum_saltedLamportSlotExp_update_le [DecidableEq K] [Fintype X] [DecidableEq X]
    {T₁ T₂ : ℕ} (H : K × (ι × Bool) × X → R) (a : K) (s : ι × Bool) (sk : ι × Bool → X)
    (yStar : R) {B : LAdv} (hB₁ : ∀ c, (B (Sum.inl c)).IsQueryBounded T₁)
    (hB₂ : ∀ c, (B (Sum.inr c)).IsQueryBounded T₂) :
    ∑ x : X, Pr[(saltedLamportSlotExp a s sk yStar B).run
        fun z => pure (Function.update H (a, s, x) yStar z)] ≤
      (Fintype.card X : ℝ) * Pr[(saltedLamportSlotExp a s sk yStar B).run fun z => pure (H z)] +
        ((T₁ + T₂ + 1 : ℕ) : ℝ) := by
  have hpt (x : X) :
      Pr[(saltedLamportSlotExp a s sk yStar B).run
          fun z => pure (Function.update H (a, s, x) yStar z)] ≤
        Pr[(saltedLamportSlotExp a s sk yStar B).run fun z => pure (H z)] +
          Pr[hitSlotTwo H a s sk yStar x B] := by
    rw [saltedLamportSlotExp_eq, run_bind, run_bind,
      run_evalList_update H _ yStar (a, s, x) yStar fun t ht h =>
        (Finset.mem_erase.mp (Finset.mem_toList.mp ht)).1 (congrArg (fun u => u.2.1) h),
      run_evalList]
    simp only [pure_bind, hitSlotTwo]
    refine update_step_le_blind_add_hit H (a, s, x) yStar
      (winSlotCont a s sk yStar B) (winSlotCont a s sk yStar B) _ fun
      | .inr _ => by simp [winSlotCont]
      | .inl p₁ => by
        by_cases hm : p₁.1 s.1 = s.2
        · simp [winSlotCont, hm]
        · simp only [winSlotCont, hm, ↓reduceIte]
          refine update_step_le_blind_add_hit H (a, s, x) yStar _ _ _ fun
            | .inl _ => by simp
            | .inr p₂ => by
              simp only [run_bind, run_query, pure_bind, run_pure]
              by_cases hσ : p₂.2 s.1 = x
              · by_cases hm' : p₂.1 s.1 = s.2 <;> simp [hσ, hm']
              · simp [hσ]
  have hzero : ∑ _ : X, Pr[(pure false : ProbComp Bool)] = 0 := by simp
  have hhit : ∑ x : X, Pr[hitSlotTwo H a s sk yStar x B] ≤ ((T₁ + T₂ + 1 : ℕ) : ℝ) := by
    unfold hitSlotTwo
    refine (sum_evalFlagPt_slot_le H a s (hB₁ _) _ (C := ((T₂ + 1 : ℕ) : ℝ)) fun
      | .inr _ => by linarith [hzero, Nat.cast_nonneg (α := ℝ) T₂]
      | .inl p₁ => by
        by_cases hm : p₁.1 s.1 = s.2
        · simp only [hm, ↓reduceIte]
          linarith [hzero, Nat.cast_nonneg (α := ℝ) T₂]
        · simp only [hm, ↓reduceIte]
          have h2 := sum_evalFlagPt_slot_le H a s (hB₂ (p₁.2, lamportSign sk p₁.1))
            (fun x r₂ => match r₂ with
              | .inl _ => pure false
              | .inr (m', σ') => pure (decide (m' s.1 = s.2 ∧ σ' s.1 = x))) (C := 1) fun
            | .inl _ => by linarith [hzero]
            | .inr (m', σ') => by
              by_cases hm' : m' s.1 = s.2
              · simp [hm', apply_ite ENNReal.toReal]
              · simp only [hm', false_and, decide_false]
                linarith [hzero]
          cast_linarith).trans_eq ?_
    exact_mod_cast (by ring : (T₂ + 1 + T₁ : ℕ) = T₁ + T₂ + 1)
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact add_le_add le_rfl hhit

section CylinderSlot
variable [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]

private theorem cylinderAcc_query_avoid_le {P : ℕ}
    (O : BitFixingOracle (K × (ι × Bool) × X) R P) (a : K) (s : ι × Bool) (yStar : R)
    (q : K × (ι × Bool) × X)
    (cont : R → ProbOracleComp (fun _ : K × (ι × Bool) × X => R) Bool)
    {J : Finset (K × (ι × Bool) × X)} (hJI : Disjoint J O.fixed)
    (z : K × (ι × Bool) × X → R) (hz : ∀ u ∈ J, u.1 = a → u.2.1 = s → z u ≠ yStar)
    {B₀ B : ℝ} (hB : B₀ ≤ B)
    (hstep : (q.1 = a ∧ q.2.1 = s) →
      1 + ((Fintype.card R : ℝ) - 1) * B₀ ≤ (Fintype.card R : ℝ) * B)
    (hfix : q ∈ O.fixed →
      cylinderAcc O.toPMF J z (cont (O.vals q)) ≤ B / (Fintype.card R : ℝ) ^ J.card)
    (hmem : q ∈ J →
      cylinderAcc O.toPMF J z (cont (z q)) ≤ B / (Fintype.card R : ℝ) ^ J.card)
    (hgood : ∀ r : R, (q.1 = a ∧ q.2.1 = s → r ≠ yStar) →
      ∀ J' z', Disjoint J' O.fixed → J'.card = J.card + 1 →
        (∀ u ∈ J', u.1 = a → u.2.1 = s → z' u ≠ yStar) →
        cylinderAcc O.toPMF J' z' (cont r) ≤ B₀ / (Fintype.card R : ℝ) ^ (J.card + 1)) :
    cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr q) >>= cont) ≤
      B / (Fintype.card R : ℝ) ^ J.card := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  by_cases hqI : q ∈ O.fixed
  · rw [cylinderAcc_query_inr_fixed O.toPMF J z
      (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI]
    exact hfix hqI
  · by_cases hqJ : q ∈ J
    · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
      exact hmem hqJ
    · rw [cylinderAcc_split_coord O.toPMF z hqJ]
      have hJI' := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
      have hcard' := Finset.card_insert_of_notMem hqJ
      have hgood' (r : R) (hr : q.1 = a ∧ q.2.1 = s → r ≠ yStar) :
          cylinderAcc O.toPMF (insert q J) (Function.update z q r) (cont r) ≤
            B₀ / (Fintype.card R : ℝ) ^ (J.card + 1) :=
        hgood r hr (insert q J) (Function.update z q r) hJI' hcard' fun u hu hua hus => by
          rcases Finset.mem_insert.mp hu with rfl | huJ
          · simpa using hr ⟨hua, hus⟩
          · simp [show u ≠ q from fun h => hqJ (h ▸ huJ), hz u huJ hua hus]
      by_cases hqs : q.1 = a ∧ q.2.1 = s
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ yStar)]
        have hy := (cylinderAcc_le_cylinder O.toPMF (insert q J) (Function.update z q yStar)
          (cont yStar)).trans_eq (by rw [O.toPMF_cylinder_toReal hJI', hcard'])
        have her := (Finset.sum_le_sum fun r (hr : r ∈ Finset.univ.erase yStar) =>
          hgood' r fun _ => Finset.ne_of_mem_erase hr).trans_eq (by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ yStar),
            Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos (α := R)),
            Nat.cast_one])
        refine (add_le_add hy her).trans ?_
        rw [pow_succ]
        field_simp [hR_pos.ne']
        exact hstep hqs
      · refine ((Finset.sum_le_sum fun r _ => hgood' r fun h => absurd h hqs).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])).trans ?_
        rw [pow_succ]
        field_simp [hR_pos.ne']
        exact hB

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
    exact (hcont v J hJI z hz).trans (by
      gcongr
      cast_linarith)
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
      refine cylinderAcc_query_avoid_le O a s yStar q (fun r => next r >>= cont) hJI z hz
        (B₀ := ((n : ℝ) + C) / (Fintype.card R : ℝ))
        (B := (((n + 1 : ℕ) : ℝ) + C) / (Fintype.card R : ℝ))
        (by
          gcongr
          cast_linarith) ?_
        (fun _ => (ih (O.vals q) J hJI z hz).trans (by
          gcongr
          cast_linarith))
        (fun _ => (ih (z q) J hJI z hz).trans (by
          gcongr
          cast_linarith))
        (fun r _ J' z' hJI' hcard' hz' => by simpa only [hcard'] using ih r J' hJI' z' hz')
      intro _
      rw [Nat.cast_add, Nat.cast_one]
      field_simp [hR_pos.ne']
      linarith [hR_pos]

private theorem cylinderAcc_evalList_avoid_le {P : ℕ}
    (O : BitFixingOracle (K × (ι × Bool) × X) R P) (a : K) (s : ι × Bool) (yStar : R)
    (q : ι × Bool → K × (ι × Bool) × X) (cont : (ι × Bool → R) →
      ProbOracleComp (fun _ : K × (ι × Bool) × X => R) Bool) {B : ℝ} :
    ∀ (l : List (ι × Bool)), (∀ t ∈ l, (q t).2.1 ≠ s) →
      (∀ f J, Disjoint J O.fixed → ∀ z, (∀ u ∈ J, u.1 = a → u.2.1 = s → z u ≠ yStar) →
        cylinderAcc O.toPMF J z (cont f) ≤ B / (Fintype.card R : ℝ) ^ J.card) →
      ∀ J, Disjoint J O.fixed → ∀ z, (∀ u ∈ J, u.1 = a → u.2.1 = s → z u ≠ yStar) →
      cylinderAcc O.toPMF J z (evalList q yStar l >>= cont) ≤ B / (Fintype.card R : ℝ) ^ J.card
  | [], _, hcont, J, hJI, z, hz => by simpa [evalList] using hcont _ J hJI z hz
  | t :: ts, hts, hcont, J, hJI, z, hz => by
    have hqt : (q t).2.1 ≠ s := hts t List.mem_cons_self
    have ih := fun y : R => cylinderAcc_evalList_avoid_le O a s yStar q
      (fun f => cont (Function.update f t y)) ts
      (fun u hu => hts u (List.mem_cons_of_mem t hu)) (fun f => hcont (Function.update f t y))
    rw [show evalList q yStar (t :: ts) >>= cont = OracleComp.query (Sum.inr (q t)) >>= fun y =>
        evalList q yStar ts >>= fun f => cont (Function.update f t y) by
      simp [evalList, ProbOracleComp.query, bind_assoc]]
    exact cylinderAcc_query_avoid_le O a s yStar (q t) _ hJI z hz le_rfl
      (fun h => absurd h.2 hqt)
      (fun _ => ih (O.vals (q t)) J hJI z hz)
      (fun _ => ih (z (q t)) J hJI z hz)
      (fun r _ J' z' hJI' hcard' hz' => by simpa only [hcard'] using ih r J' hJI' z' hz')

/-- Single-slot cylinder avoidance bound: if a `P`-bit-fixing oracle `O` never fixes `(a, s, _)` to
`yStar`, then `saltedLamportSlotExp a s sk yStar B` succeeds with probability at most
`(T1 + T2 + 1) / |R|`. -/
public theorem evalAgainstOracle_saltedLamportSlot_le {P T₁ T₂ : ℕ}
    (O : BitFixingOracle (K × (ι × Bool) × X) R P) (a : K) (s : ι × Bool) (sk : ι × Bool → X)
    (yStar : R) (hyI : ∀ x, (a, s, x) ∈ O.fixed → O.vals (a, s, x) ≠ yStar) {B : LAdv}
    (hB₁ : ∀ c, (B (Sum.inl c)).IsQueryBounded T₁)
    (hB₂ : ∀ c, (B (Sum.inr c)).IsQueryBounded T₂) :
    Pr[evalAgainstOracle O.toPMF (saltedLamportSlotExp a s sk yStar B)] ≤
      ((T₁ + T₂ + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have hleaf (m' : ι → Bool) (σ' : ι → X) J (hJI : Disjoint J O.fixed) z
      (hz : ∀ u ∈ J, u.1 = a → u.2.1 = s → z u ≠ yStar) :
      cylinderAcc O.toPMF J z (ProbOracleComp.query (a, s, σ' s.1) >>= fun y' =>
        pure (decide (m' s.1 = s.2 ∧ y' = yStar))) ≤
        ((1 : ℝ) / (Fintype.card R : ℝ)) / (Fintype.card R : ℝ) ^ J.card := by
    by_cases hm' : m' s.1 = s.2
    · exact cylinderAcc_query_avoid_le O a s yStar (a, s, σ' s.1) _ hJI z hz (B₀ := 0)
        (by positivity) (fun _ => by simp)
        (fun hqI => by
          rw [decide_eq_false fun h => hyI _ hqI h.2, cylinderAcc_pure_false]
          positivity)
        (fun hqJ => by
          rw [decide_eq_false fun h => hz _ hqJ rfl rfl h.2, cylinderAcc_pure_false]
          positivity)
        (fun r hr _ _ _ _ _ => by simp [hr ⟨rfl, rfl⟩])
    · unfold cylinderAcc
      rw [Finset.sum_eq_zero fun H _ => by simp [hm', run_query]]
      positivity
  have hst := cylinderAcc_evalList_avoid_le O a s yStar (fun t => (a, t, sk t))
    (fun pk0 => B (Sum.inl (a, Function.update pk0 s yStar)) >>= winSlotCont a s sk yStar B)
    (B := ((T₁ + T₂ + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ))
    (Finset.univ.erase s).toList (fun t ht => (Finset.mem_erase.mp (Finset.mem_toList.mp ht)).1)
    (fun pk0 J hJI z hz => (cylinderAcc_avoid_bind_le O a s yStar
      (hB₁ (a, Function.update pk0 s yStar)) _ (C := (T₂ : ℝ) + 1) (by positivity)
      (fun r₁ J₁ hJ₁ z₁ hz₁ => by
        cases r₁ with
        | inr _ => exact (cylinderAcc_pure_false _ _ _).le.trans (by positivity)
        | inl p₁ =>
          by_cases hm : p₁.1 s.1 = s.2
          · simp only [winSlotCont, hm, ↓reduceIte, cylinderAcc_pure_false]
            positivity
          · simp only [winSlotCont, hm, ↓reduceIte]
            exact cylinderAcc_avoid_bind_le O a s yStar (hB₂ _) _ (C := 1) zero_le_one
              (fun r₂ J₂ hJ₂ z₂ hz₂ => by
                cases r₂ with
                | inl _ => exact (cylinderAcc_pure_false _ _ _).le.trans (by positivity)
                | inr p₂ => exact hleaf p₂.1 p₂.2 J₂ hJ₂ z₂ hz₂) J₁ hJ₁ z₁ hz₁)
      J hJI z hz).trans_eq (by
        push_cast
        ring))
    ∅ (Finset.disjoint_empty_left _) O.vals (fun _ h => absurd h (Finset.notMem_empty _))
  simpa only [saltedLamportSlotExp_eq, cylinderAcc_empty, Finset.card_empty, pow_zero,
    div_one] using hst

/-- Single-slot summed output bound: summing `evalAgainstOracle O.toPMF (saltedLamportSlotExp ...)`
over all target outputs `y : R` yields at most `|bad(a, s)| + T1 + T2 + 1`. -/
public theorem evalAgainstOracle_saltedLamportSlot_sum_le {P T₁ T₂ : ℕ}
    (O : BitFixingOracle (K × (ι × Bool) × X) R P) (a : K) (s : ι × Bool) (sk : ι × Bool → X)
    (B : LAdv) (hB₁ : ∀ c, (B (Sum.inl c)).IsQueryBounded T₁)
    (hB₂ : ∀ c, (B (Sum.inr c)).IsQueryBounded T₂) :
    let bad := O.fixed.filter fun ⟨a', s', _⟩ => a' = a ∧ s' = s
    ∑ y : R, Pr[evalAgainstOracle O.toPMF (saltedLamportSlotExp a s sk y B)] ≤
      (bad.card : ℝ) + ((T₁ + T₂ + 1 : ℕ) : ℝ) := by
  intro bad
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  rw [← Finset.sum_sdiff (Finset.subset_univ (bad.image O.vals))]
  have hcv : ((bad.image O.vals).card : ℝ) ≤ (bad.card : ℝ) :=
    Nat.cast_le.mpr Finset.card_image_le
  have h1 : ∑ y ∈ bad.image O.vals,
      Pr[evalAgainstOracle O.toPMF (saltedLamportSlotExp a s sk y B)] ≤ (bad.card : ℝ) :=
    (Finset.sum_le_sum fun _ _ => Probability.PMF.toReal_apply_le_one _ _).trans
      (by simpa using hcv)
  have h2 : ∑ y ∈ Finset.univ \ bad.image O.vals,
      Pr[evalAgainstOracle O.toPMF (saltedLamportSlotExp a s sk y B)] ≤
      ((T₁ + T₂ + 1 : ℕ) : ℝ) :=
    (Finset.sum_le_sum fun y hy => evalAgainstOracle_saltedLamportSlot_le O a s sk y
      (fun x hx hEq => (Finset.mem_sdiff.mp hy).2
        (Finset.mem_image.mpr ⟨(a, s, x), Finset.mem_filter.mpr ⟨hx, rfl, rfl⟩, hEq⟩))
      hB₁ hB₂).trans
      ((Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hR_pos.ne']))
  linarith

private theorem bfrom_winSlot_fixed_sk_le [Nonempty X] {P T₁ T₂ : ℕ}
    (O : BitFixingOracle (K × (ι × Bool) × X) R P) (a : K) (s : ι × Bool) (sk : ι × Bool → X)
    (B : LAdv) (hB₁ : ∀ c, (B (Sum.inl c)).IsQueryBounded T₁)
    (hB₂ : ∀ c, (B (Sum.inr c)).IsQueryBounded T₂) :
    let bad := O.fixed.filter fun ⟨a', s', _⟩ => a' = a ∧ s' = s
    (Fintype.card X : ℝ)⁻¹ * ∑ x : X, ∑ H, (O.toPMF H).toReal *
      Pr[(saltedLamportSlotExp a s sk (H (a, s, x)) B).run fun z => pure (H z)] ≤
      ((bad.card : ℝ) + ((T₁ + T₂ + 1 : ℕ) : ℝ)) *
        (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card R : ℝ)) := by
  intro bad
  have hX_pos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  let badX := bad.image fun ⟨_, _, x⟩ => x
  have hgood : ∑ x ∈ Finset.univ \ badX, ∑ H, (O.toPMF H).toReal *
        Pr[(saltedLamportSlotExp a s sk (H (a, s, x)) B).run fun z => pure (H z)] ≤
      (Fintype.card X : ℝ) * ((Fintype.card R : ℝ)⁻¹ * ∑ y : R,
        Pr[evalAgainstOracle O.toPMF (saltedLamportSlotExp a s sk y B)]) +
        ((T₁ + T₂ + 1 : ℕ) : ℝ) := by
    have h1 := ((Finset.sum_congr rfl fun x (hx : x ∈ Finset.univ \ badX) =>
      sum_toPMF_eval_eq_avg_update O (fun h => (Finset.mem_sdiff.mp hx).2
        (Finset.mem_image.mpr ⟨(a, s, x), Finset.mem_filter.mpr ⟨h, rfl, rfl⟩, rfl⟩))
        (fun y => saltedLamportSlotExp a s sk y B)).trans_le
      (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)).trans_eq
      (by rw [← Finset.mul_sum, Finset.sum_comm])
    refine h1.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun y =>
      (Fintype.card X : ℝ) * Pr[evalAgainstOracle O.toPMF (saltedLamportSlotExp a s sk y B)] +
        ((T₁ + T₂ + 1 : ℕ) : ℝ)) fun y _ => by
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum (g := fun H => (O.toPMF H).toReal * ((Fintype.card X : ℝ) *
        Pr[(saltedLamportSlotExp a s sk y B).run fun z => pure (H z)] +
          ((T₁ + T₂ + 1 : ℕ) : ℝ))) fun H _ => by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_saltedLamportSlotExp_update_le H a s sk y hB₁ hB₂) ENNReal.toReal_nonneg).trans_eq ?_
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        Probability.PMF.sum_toReal O.toPMF, one_mul, mul_left_comm, evalAgainstOracle,
        Probability.PMF.bind_apply_toReal]) (by positivity)).trans_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [hR_pos.ne']
  have hbad : ∑ x ∈ badX, ∑ H, (O.toPMF H).toReal *
        Pr[(saltedLamportSlotExp a s sk (H (a, s, x)) B).run fun z => pure (H z)] ≤
      (bad.card : ℝ) :=
    (Finset.sum_le_sum fun _ _ => (Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right
      ENNReal.toReal_nonneg (Probability.PMF.toReal_apply_le_one _ _)).trans_eq
      (Probability.PMF.sum_toReal _)).trans (by
      simpa using (show (badX.card : ℝ) ≤ bad.card from by exact_mod_cast Finset.card_image_le))
  have hsplit := (Finset.sum_sdiff (f := fun x => ∑ H, (O.toPMF H).toReal *
    Pr[(saltedLamportSlotExp a s sk (H (a, s, x)) B).run fun z => pure (H z)])
    (Finset.subset_univ badX)).symm.le.trans (add_le_add hgood hbad)
  refine (mul_le_mul_of_nonneg_left hsplit (by positivity)).trans ?_
  rw [mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ hX_pos.ne', one_mul,
    ← div_eq_inv_mul, ← div_eq_inv_mul, ← div_eq_inv_mul]
  have hdiv := div_le_div_of_nonneg_right
    (evalAgainstOracle_saltedLamportSlot_sum_le O a s sk B hB₁ hB₂) hR_pos.le
  linarith [show (bad.card : ℝ) / (Fintype.card X : ℝ) + ((bad.card : ℝ) +
      ((T₁ + T₂ + 1 : ℕ) : ℝ)) / (Fintype.card R : ℝ) + ((T₁ + T₂ + 1 : ℕ) : ℝ) /
      (Fintype.card X : ℝ) = ((bad.card : ℝ) + ((T₁ + T₂ + 1 : ℕ) : ℝ)) *
      (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card R : ℝ)) by ring]

/-- Single-slot `BF-ROM` unforgeability bound: for any `P`-bit-fixing oracle `O`, salt `a`, and
target slot `s`, averaging `saltedLamportSlotExp` over uniform secret keys `sk` and `O.toPMF`
yields probability at most `(|bad(a, s)| + T1 + T2 + 1) * (1 / |X| + 1 / |R|)`. -/
public theorem bfrom_saltedLamport_slot_le [Nonempty X] {P T₁ T₂ : ℕ}
    (O : BitFixingOracle (K × (ι × Bool) × X) R P) (a : K) (s : ι × Bool) (B : LAdv)
    (hB₁ : ∀ c, (B (Sum.inl c)).IsQueryBounded T₁)
    (hB₂ : ∀ c, (B (Sum.inr c)).IsQueryBounded T₂) :
    let bad := O.fixed.filter fun ⟨a', s', _⟩ => a' = a ∧ s' = s
    (Fintype.card (ι × Bool → X) : ℝ)⁻¹ * ∑ sk : ι × Bool → X,
      ∑ H, (O.toPMF H).toReal *
        Pr[(saltedLamportSlotExp a s sk (H (a, s, sk s)) B).run fun x => pure (H x)] ≤
      ((bad.card : ℝ) + ((T₁ + T₂ + 1 : ℕ) : ℝ)) *
        (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card R : ℝ)) := by
  intro bad
  have h := congrArg (fun ν : PMF Bool => (ν true).toReal)
    (Probability.PMF.bind_uniformOfFintype_update s fun sk =>
      O.toPMF.bind fun H => ProbComp.eval
        ((saltedLamportSlotExp a s sk (H (a, s, sk s)) B).run fun z => pure (H z)))
  simp only [Function.update_self, saltedLamportSlotExp_update_sk,
    Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal] at h
  rw [Finset.mul_sum, h]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun sk => (Fintype.card (ι × Bool → X) : ℝ)⁻¹ *
      (((bad.card : ℝ) + ((T₁ + T₂ + 1 : ℕ) : ℝ)) *
        (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card R : ℝ)))) fun sk _ => by
    simp_rw [mul_left_comm (Fintype.card X : ℝ)⁻¹ (Fintype.card (ι × Bool → X) : ℝ)⁻¹]
    simp_rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (bfrom_winSlot_fixed_sk_le O a s sk B hB₁ hB₂)
      (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := ι × Bool → X)), one_mul]

end CylinderSlot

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
      (O.fixed.filter fun ⟨a', s', _⟩ => a' = a ∧ s' = s).card = O.fixed.card := by
    trans ∑ p : K × (ι × Bool), (O.fixed.filter fun ⟨a', s', _⟩ => (a', s') = p).card
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => ?_
      congr 1
    · exact (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm
  have hsplit : (Game.succProbability (bfromGame O saltedLamportExp B) : ℝ) ≤
      (Fintype.card K : ℝ)⁻¹ * ∑ a : K, ∑ s : ι × Bool,
        (Fintype.card (ι × Bool → X) : ℝ)⁻¹ * ∑ sk : ι × Bool → X,
          ∑ H, (O.toPMF H).toReal *
            Pr[(saltedLamportSlotExp a s sk (H (a, s, sk s)) B).run fun x => pure (H x)] := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
      (saltedLamportExp_run_le_sum_slots H B) ENNReal.toReal_nonneg).trans_eq ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := ι × Bool → X))]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun sk _ =>
      Finset.sum_congr rfl fun H _ => by ring
  refine hsplit.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
    Finset.sum_le_sum fun s _ => bfrom_saltedLamport_slot_le O a s B hB₁ hB₂) (by positivity)).trans
    ?_)
  have hsum_cast : (∑ a : K, ∑ s : ι × Bool,
      ((O.fixed.filter fun ⟨a', s', _⟩ => a' = a ∧ s' = s).card : ℝ)) ≤ (P : ℝ) := by
    exact_mod_cast hpart.trans_le O.card_le
  rw [show (Fintype.card K : ℝ)⁻¹ * ∑ a : K, ∑ s : ι × Bool,
      (((O.fixed.filter fun ⟨a', s', _⟩ => a' = a ∧ s' = s).card : ℝ) + ((T₁ + T₂ + 1 : ℕ) : ℝ)) *
        (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card R : ℝ)) =
      ((∑ a : K, ∑ s : ι × Bool,
          ((O.fixed.filter fun ⟨a', s', _⟩ => a' = a ∧ s' = s).card : ℝ)) / (Fintype.card K : ℝ) +
        2 * (Fintype.card ι : ℝ) * ((T₁ + T₂ + 1 : ℕ) : ℝ)) *
        (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card R : ℝ)) from by
    simp only [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
    field_simp [hK_pos.ne']
    push_cast
    ring]
  gcongr

/-- **AI-ROM Salted Lamport OTS Unforgeability Bound.** -/
public theorem airom_saltedLamport_le {K ι X R State : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    [Fintype X] [Nonempty X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R]
    {S T P : ℕ}
    (A : AIROMAdversary (K × (ι × Bool) × X) R S
      ((K × (ι × Bool → R)) ⊕ (State × (ι → X)))
      (((ι → Bool) × State) ⊕ ((ι → Bool) × (ι → X))))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} :
    (Game.succProbability (saltedLamportGame A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) *
          ((2 * T + 3 * Fintype.card ι : ℕ) : ℝ) / (P : ℝ)) *
          (((P : ℝ) / (Fintype.card K : ℝ) +
            2 * (Fintype.card ι : ℝ) * ((2 * T + 1 : ℕ) : ℝ)) *
            (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card R : ℝ))) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · exact airom_to_bfrom_search_of_le saltedLamportExp
      (fun _ hB =>
        (isQueryBounded_saltedLamportExp (fun c => hB (.inl c)) (fun c => hB (.inr c))).mono
          (by omega))
      A hA hP hslack fun O σ => by
        simpa only [Game.coe_succProbability, show T + T + 1 = 2 * T + 1 by omega] using
          bfrom_saltedLamport_le O (A.online σ)
            (fun c => hA.online_bounded σ (.inl c)) (fun c => hA.online_bounded σ (.inr c))
  · have h1 : (Game.succProbability (saltedLamportGame A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) :=
      Real.one_le_rpow (by norm_num) (neg_nonneg.mpr (not_lt.mp hslack))
    have hpos : 0 ≤ Real.exp (Real.log 2 * ((S : ℝ) + slack) *
        ((2 * T + 3 * Fintype.card ι : ℕ) : ℝ) / (P : ℝ)) *
        (((P : ℝ) / (Fintype.card K : ℝ) +
          2 * (Fintype.card ι : ℝ) * ((2 * T + 1 : ℕ) : ℝ)) *
          (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card R : ℝ))) := by positivity
    linarith

/-- **AI-ROM Salted Lamport OTS Unforgeability Bound in the Standard Regime
`(S + slack) * (2 * T + 3 * |iota|) <= P`.** -/
public theorem airom_saltedLamport_le_two {K ι X R State : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    [Fintype X] [Nonempty X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R]
    {S T P : ℕ}
    (A : AIROMAdversary (K × (ι × Bool) × X) R S
      ((K × (ι × Bool → R)) ⊕ (State × (ι → X)))
      (((ι → Bool) × State) ⊕ ((ι → Bool) × (ι → X))))
    (hA : A.IsQueryBounded T) {slack : ℝ}
    (hregime : ((S : ℝ) + slack) * ((2 * T + 3 * Fintype.card ι : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedLamportGame A) : ℝ) ≤
      2 * (((P : ℝ) / (Fintype.card K : ℝ) +
            2 * (Fintype.card ι : ℝ) * ((2 * T + 1 : ℕ) : ℝ)) *
            (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card R : ℝ))) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · have hbf : (bfromMaxSucc (K × (ι × Bool) × X) R P T
        (saltedLamportExp (State := State)) : ℝ) ≤
        ((P : ℝ) / (Fintype.card K : ℝ) +
          2 * (Fintype.card ι : ℝ) * ((2 * T + 1 : ℕ) : ℝ)) *
          (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card R : ℝ)) := by
      let bound : ℝ≥0 := ((P : ℝ≥0) / (Fintype.card K : ℝ≥0) +
        2 * (Fintype.card ι : ℝ≥0) * ((2 * T + 1 : ℕ) : ℝ≥0)) *
        (1 / (Fintype.card X : ℝ≥0) + 1 / (Fintype.card R : ℝ≥0))
      have hle : bfromMaxSucc (K × (ι × Bool) × X) R P T
          (saltedLamportExp (State := State)) ≤ bound :=
        bfromMaxSucc_le fun O B hB => by
          rw [← NNReal.coe_le_coe]
          simpa [bound, show T + T + 1 = 2 * T + 1 by omega] using
            bfrom_saltedLamport_le O B (fun c => hB (.inl c)) (fun c => hB (.inr c))
      simpa [bound] using NNReal.coe_le_coe.mpr hle
    unfold saltedLamportGame
    exact (airom_to_bfrom_search_two (saltedLamportExp (State := State))
      (fun _ hB =>
        (isQueryBounded_saltedLamportExp (fun c => hB (.inl c)) (fun c => hB (.inr c))).mono
          (by omega))
      A hA hslack hregime).trans
      (add_le_add (mul_le_mul_of_nonneg_left hbf zero_le_two) le_rfl)
  · have h1 : (Game.succProbability (saltedLamportGame A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) :=
      Real.one_le_rpow (by norm_num) (neg_nonneg.mpr (not_lt.mp hslack))
    have hpos : 0 ≤ 2 * (((P : ℝ) / (Fintype.card K : ℝ) +
        2 * (Fintype.card ι : ℝ) * ((2 * T + 1 : ℕ) : ℝ)) *
        (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card R : ℝ))) := by positivity
    linarith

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
    have hb := airom_saltedLamport_le_two (A n) (hA n) (P := P) (slack := ((n + 1 : ℕ) : ℝ))
      (le_of_eq (by rw [← Nat.cast_add, ← Nat.cast_mul]))
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hdiv (D : ℕ) (hKD : (S n + n + 1) * 2 ^ n ≤ Fintype.card (K n) * D) (hD : 2 ^ n ≤ D) :
        ((P : ℝ) / (Fintype.card (K n) : ℝ) +
          2 * (Fintype.card (ι n) : ℝ) * ((2 * T n + 1 : ℕ) : ℝ)) * (1 / (D : ℝ)) ≤
          ((q n + 2 * Fintype.card (ι n) * (2 * T n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      have hD' : (2 : ℝ) ^ n ≤ (D : ℝ) := by exact_mod_cast hD
      have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (by positivity) hD'
      have hK_pos : (0 : ℝ) < Fintype.card (K n) := by exact_mod_cast Fintype.card_pos (α := K n)
      have h1 : (P : ℝ) / ((Fintype.card (K n) : ℝ) * D) ≤ (q n : ℝ) / (2 : ℝ) ^ n := by
        rw [div_le_div_iff₀ (mul_pos hK_pos hD_pos) (by positivity)]
        have hKD' : ((S n + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n ≤ (Fintype.card (K n) : ℝ) * D := by
          exact_mod_cast add_assoc (S n) n 1 ▸ hKD
        nlinarith [Nat.cast_mul (α := ℝ) (S n + (n + 1)) (q n)]
      have h2 : 2 * (Fintype.card (ι n) : ℝ) * ((2 * T n + 1 : ℕ) : ℝ) / D ≤
          2 * (Fintype.card (ι n) : ℝ) * ((2 * T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr
      refine (le_of_eq (by ring)).trans ((add_le_add h1 h2).trans_eq (by
        push_cast
        ring))
    have htX := hdiv (Fintype.card (X n)) hKXn hXn
    have htR := hdiv (Fintype.card (R n)) hKRn hRn
    have hrhs : 4 * (((q n + 2 * Fintype.card (ι n) * (2 * T n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) =
        (poly n : ℝ) / (2 : ℝ) ^ n := by
      rw [← mul_div_assoc, ← Nat.cast_ofNat, ← Nat.cast_mul]
    linarith
  negligible eventually hle

/-! ### Unsalted Fixed-Advice Separation Witness -/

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
      (((ι → Bool) × (ι × Bool → R)) ⊕ ((ι → Bool) × (ι → X))) :=
  open scoped Classical in
  let emb : (ι × R → X) ↪ BitString S :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hS))
  { preprocess := fun H => emb (unsaltedLamportTable H)
    online := fun σ c =>
      match c with
      | .inl (_, pk) => pure (Sum.inl (fun _ => false, pk))
      | .inr (pk, _) => pure (Sum.inr (fun _ => true,
          fun i => Function.invFun emb σ (i, pk (i, true)))) }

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
  let emb : (ι × R → X) ↪ BitString S :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hS))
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
    have hinv := Function.leftInverse_invFun emb.injective (unsaltedLamportTable H)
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
      A hA (by
        simp
        norm_num)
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
  (bfrom_saltedLamport_le _ _ (fun _ => .pure _ 0) (fun _ => .pure _ 0)).trans_eq (by
    simp
    norm_num)

private example :
    Game.succProbability (saltedLamportGame
      (unsaltedLamportTableAdversary (ι := Unit) (X := Fin 2) (R := Fin 2) (S := 2) (by decide))) =
      1 :=
  succProbability_unsaltedLamportTableAdversary_eq_one _

end Cslib.Crypto.AIROM
