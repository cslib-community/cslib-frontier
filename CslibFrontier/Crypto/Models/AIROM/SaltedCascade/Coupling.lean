/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCascade.OuterStage
import CslibFrontier.Crypto.Models.AIROM.SaltedCascade.PrefixWalk
import CslibFrontier.Crypto.Models.AIROM.SaltedGGM.Completions
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Positivity

/-!
# Inner-Cascade Lazy-Table Coupling and Collision Bound

Bounds the advantage between `saltedCascadeHybridExp` and `saltedCascadeIdealExp` against any
`P`-bit-fixing oracle `O` by reusing `SaltedGGM.completeMap` and
`SaltedCascade.cylinderAcc_checkCascade_le`.
-/

namespace Cslib.Crypto.AIROM.SaltedCascade

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Small `PMF` and `ProbComp` Helpers (No `[Fintype]` Needed on Continuation Type) -/

private theorem pmf_bind_congr_supp {α β : Type} {μ : PMF α} {f g : α → PMF β}
    (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g := by
  ext y
  exact tsum_congr fun a => by
    by_cases ha : a ∈ μ.support
    · rw [h a ha]
    · simp [(μ.apply_eq_zero_iff a).mpr ha]

private theorem prob_bind_unifFin {γ : Type} (m : ℕ) (f : Fin (m + 1) → ProbComp γ)
    (g : γ → ProbComp Bool) :
    Pr[(OracleComp.query m >>= f) >>= g] =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), Pr[f c >>= g] := by
  change Pr[ProbComp.unifFin m >>= fun c => f c >>= g] = _
  rw [ProbComp.probability_bind, ProbComp.eval_unifFin,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]

private theorem prob_bind_eq_one_of_forall {γ : Type} (p : ProbComp γ) (f : γ → ProbComp Bool)
    (hf : ∀ x, Pr[f x] = 1) : Pr[p >>= f] = 1 := by
  induction p using OracleComp.induction with
  | pure x => exact hf x
  | query_bind m cont ih =>
    change Pr[(OracleComp.query m >>= cont) >>= f] = 1
    rw [prob_bind_unifFin]
    simp_rw [ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (by positivity)

private theorem abs_prob_bind_sub_le {γ : Type} (p : ProbComp γ) (f g h : γ → ProbComp Bool)
    (hle : ∀ x, |Pr[f x] - Pr[g x]| ≤ Pr[h x]) :
    |Pr[p >>= f] - Pr[p >>= g]| ≤ Pr[p >>= h] := by
  induction p using OracleComp.induction with
  | pure x => exact hle x
  | query_bind m cont ih =>
    change |Pr[(OracleComp.query m >>= cont) >>= f] - Pr[(OracleComp.query m >>= cont) >>= g]| ≤
      Pr[(OracleComp.query m >>= cont) >>= h]
    rw [prob_bind_unifFin, prob_bind_unifFin, prob_bind_unifFin,
      ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ih c)) (by positivity)

private theorem prob_bind_uniform_comm {K γ : Type} [Fintype K] [Nonempty K]
    (p : ProbComp γ) (f : γ → K → ProbComp Bool) :
    Pr[p >>= fun x => ProbComp.uniform K >>= fun k => f x k] =
      (Fintype.card K : ℝ)⁻¹ * ∑ k : K, Pr[p >>= fun x => f x k] := by
  induction p using OracleComp.induction with
  | pure x =>
    simp only [pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
  | query_bind m cont ih =>
    change Pr[(OracleComp.query m >>= cont) >>= fun x => ProbComp.uniform K >>= fun k => f x k] =
      (Fintype.card K : ℝ)⁻¹ * ∑ k : K, Pr[(OracleComp.query m >>= cont) >>= fun x => f x k]
    rw [prob_bind_unifFin]
    simp_rw [ih, prob_bind_unifFin, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem abs_prob_sub_le_one (p₁ p₂ : ProbComp Bool) : |Pr[p₁] - Pr[p₂]| ≤ 1 := by
  have h := NNReal.coe_le_one.mpr (Game.advantage_le_one (ProbComp.eval p₁) (ProbComp.eval p₂))
  rwa [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at h

/-! ### Generic Lazy-Table Loop and Equivalence -/

section LazyTable

variable {Salt K M α State : Type} [Fintype K] [Nonempty K]

private noncomputable def lazyCascadeLoop [DecidableEq α] (L : ℕ) (a : Salt)
    (eval : BlockMsg M L → α)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    (α → Option K) → ℕ → Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) Bool
  | tbl, r, st => do
    match ← B (a, st) with
    | Sum.inr b => return b
    | Sum.inl (xs, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        if h : xs.length ≤ L then
          match tbl (eval ⟨xs, h⟩) with
          | some y => lazyCascadeLoop L a eval B tbl r' (some (st', y))
          | none =>
            let y ← ProbOracleComp.sample ($ᵗ K)
            lazyCascadeLoop L a eval B (Function.update tbl (eval ⟨xs, h⟩) (some y)) r'
              (some (st', y))
        else return false

private theorem eval_lazyCascadeLoop_eq [Fintype α] [DecidableEq α] (L : ℕ) (a : Salt)
    (eval : BlockMsg M L → α) (H : OracleDom Salt K M → K)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    ∀ (tbl : α → Option K) (r : ℕ) (st : Option (State × K)),
      (SaltedGGM.completeMap tbl).bind (fun f =>
        ProbComp.eval ((saltedCascadeLoop L a (fun m => pure (f (eval m))) B r st).run
          fun q => pure (H q))) =
        ProbComp.eval ((lazyCascadeLoop L a eval B tbl r st).run fun q => pure (H q))
  | tbl, r, st => by
    unfold saltedCascadeLoop lazyCascadeLoop
    simp only [run_bind, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine congrArg (ProbComp.eval ((B (a, st)).run fun q => pure (H q)) |>.bind ·) (funext ?_)
    rintro (⟨xs, st'⟩ | b)
    · cases r with
      | zero => simp [PMF.bind_const]
      | succ r' =>
        by_cases h : xs.length ≤ L
        · simp only [h, ↓reduceDIte]
          have hrep (t : α → Option K) (y : K) (ht : t (eval ⟨xs, h⟩) = some y) :
              (SaltedGGM.completeMap t).bind (fun f =>
                ProbComp.eval ((saltedCascadeLoop L a (fun m => pure (f (eval m))) B r'
                  (some (st', f (eval ⟨xs, h⟩)))).run fun q => pure (H q))) =
                ProbComp.eval ((lazyCascadeLoop L a eval B t r' (some (st', y))).run
                  fun q => pure (H q)) :=
            (pmf_bind_congr_supp fun f hf => congrArg
              (fun v => ProbComp.eval ((saltedCascadeLoop L a (fun m => pure (f (eval m))) B r'
                (some (st', v))).run fun q => pure (H q)))
              (SaltedGGM.completeMap_support_of_some t _ y ht hf)).trans
              (eval_lazyCascadeLoop_eq L a eval H B t r' (some (st', y)))
          cases htbl : tbl (eval ⟨xs, h⟩) with
          | some y => simpa only [pure_bind, run_pure] using hrep tbl y htbl
          | none =>
            rw [← SaltedGGM.completeMap_bind_update_none tbl htbl, PMF.bind_bind]
            have heq := pmf_bind_congr_supp (μ := PMF.uniformOfFintype K) fun y _ =>
              hrep (Function.update tbl (eval ⟨xs, h⟩) (some y)) y (by simp)
            simpa only [run_bind, run_pure, pure_bind, run_sample, ProbComp.eval_bind,
              ProbComp.eval_uniform] using heq
        · simp [h, PMF.bind_const]
    · simp [PMF.bind_const]

private theorem prob_empty_lazy_eq [Fintype α] [DecidableEq α] (L : ℕ) (a : Salt)
    (eval : BlockMsg M L → α) (H : OracleDom Salt K M → K)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) (q : ℕ) :
    ∑ f : α → K, (PMF.uniformOfFintype (α → K) f).toReal *
      Pr[(saltedCascadeLoop L a (fun m => pure (f (eval m))) B q none).run fun q => pure (H q)] =
    Pr[(lazyCascadeLoop L a eval B (fun _ => none) q none).run fun q => pure (H q)] := by
  have hev := eval_lazyCascadeLoop_eq L a eval H B (fun _ => none) q none
  rw [SaltedGGM.completeMap_none] at hev
  have h1 := congrArg (fun g : Game => (g true).toReal) hev
  rwa [Probability.PMF.bind_apply_toReal] at h1

end LazyTable

/-! ### Ideal Message-Recording Loop and Collision Coupling -/

section Coupling

variable {Salt K M State : Type} [Fintype K] [Nonempty K]

private noncomputable def idealMsgsLoop [DecidableEq M] (L : ℕ) (a : Salt)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    (BlockMsg M L → Option K) → List (List M) → ℕ → Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) (List (List M))
  | tbl, msgs, r, st => do
    match ← B (a, st) with
    | Sum.inr _ => return msgs
    | Sum.inl (xs, st') =>
      match r with
      | 0 => return msgs
      | r' + 1 =>
        if h : xs.length ≤ L then
          match tbl ⟨xs, h⟩ with
          | some y => idealMsgsLoop L a B tbl msgs r' (some (st', y))
          | none =>
            let y ← ProbOracleComp.sample ($ᵗ K)
            idealMsgsLoop L a B (Function.update tbl ⟨xs, h⟩ (some y)) (xs :: msgs) r'
              (some (st', y))
        else return msgs

private def hasColl [DecidableEq K] [DecidableEq M]
    (H : OracleDom Salt K M → K) (a : Salt) (k1 : K) (msgs : List (List M)) : Bool :=
  decide (∃ m₁ ∈ msgs, ∃ m₂ ∈ msgs, m₁ ≠ m₂ ∧ cascadeState H a k1 m₁ = cascadeState H a k1 m₂)

private theorem prob_idealMsgs_hasColl_eq_one_of_already [DecidableEq K] [DecidableEq M]
    (L : ℕ) (H : OracleDom Salt K M → K) (a : Salt) (k1 : K)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    ∀ (tbl : BlockMsg M L → Option K) (msgs : List (List M)) (r : ℕ) (st : Option (State × K)),
      hasColl H a k1 msgs = true →
      Pr[(idealMsgsLoop L a B tbl msgs r st >>= fun all =>
        pure (hasColl H a k1 all)).run fun q => pure (H q)] = 1
  | tbl, msgs, r, st, hcoll => by
    unfold idealMsgsLoop
    simp only [bind_assoc, run_bind]
    refine prob_bind_eq_one_of_forall _ _ ?_
    rintro (⟨xs, st'⟩ | _)
    · cases r with
      | zero => simp [run_pure, hcoll]
      | succ r' =>
        by_cases h : xs.length ≤ L
        · simp only [h, ↓reduceDIte]
          cases tbl ⟨xs, h⟩ with
          | some y =>
            dsimp only
            rw [← run_bind]
            exact prob_idealMsgs_hasColl_eq_one_of_already L H a k1 B tbl msgs r' _ hcoll
          | none =>
            dsimp only
            simp only [bind_assoc, run_bind, run_sample]
            refine prob_bind_eq_one_of_forall _ _ fun y => ?_
            rw [← run_bind]
            exact prob_idealMsgs_hasColl_eq_one_of_already L H a k1 B _ (xs :: msgs) r' _ (by
              simp only [hasColl, decide_eq_true_eq] at hcoll ⊢
              obtain ⟨m₁, hm₁, m₂, hm₂, hne, heq⟩ := hcoll
              exact ⟨m₁, List.mem_cons_of_mem _ hm₁, m₂, List.mem_cons_of_mem _ hm₂, hne, heq⟩)
        · simp [h, run_pure, hcoll]
    · simp [run_pure, hcoll]

private theorem abs_lazy_hybrid_sub_ideal_le [DecidableEq K] [DecidableEq M]
    (L : ℕ) (H : OracleDom Salt K M → K) (a : Salt) (k1 : K)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    ∀ (outTbl : K → Option K) (msgTbl : BlockMsg M L → Option K) (msgs : List (List M))
      (r : ℕ) (st : Option (State × K)),
      (∀ m y, msgTbl m = some y → outTbl (cascadeState H a k1 m.val) = some y) →
      (∀ s, (outTbl s).isSome → ∃ m ∈ msgs, m.length ≤ L ∧ cascadeState H a k1 m = s) →
      (∀ m, (msgTbl m).isSome ↔ m.val ∈ msgs) →
      |Pr[(lazyCascadeLoop L a (fun m => cascadeState H a k1 m.val) B outTbl r st).run
          fun q => pure (H q)] -
        Pr[(lazyCascadeLoop L a id B msgTbl r st).run fun q => pure (H q)]| ≤
        Pr[(idealMsgsLoop L a B msgTbl msgs r st >>= fun all =>
          pure (hasColl H a k1 all)).run fun q => pure (H q)]
  | outTbl, msgTbl, msgs, r, st, hinv, hseen, hmsgs => by
    unfold lazyCascadeLoop idealMsgsLoop
    simp only [bind_assoc, run_bind]
    refine abs_prob_bind_sub_le _ _ _ _ ?_
    rintro (⟨xs, st'⟩ | b)
    · cases r with
      | zero => simp [run_pure]
      | succ r' =>
        by_cases h : xs.length ≤ L
        · simp only [h, ↓reduceDIte, id_eq]
          cases hm : msgTbl ⟨xs, h⟩ with
          | some y =>
            dsimp only
            rw [hinv ⟨xs, h⟩ y hm, ← run_bind]
            exact abs_lazy_hybrid_sub_ideal_le L H a k1 B outTbl msgTbl msgs r' _ hinv hseen hmsgs
          | none =>
            dsimp only
            cases ho : outTbl (cascadeState H a k1 xs) with
            | some y' =>
              obtain ⟨m', hm', _, hm'eq⟩ := hseen (cascadeState H a k1 xs) (by simp [ho])
              have hne : m' ≠ xs := fun heq => by
                have hs := (hmsgs ⟨xs, h⟩).mpr (heq ▸ hm')
                simp [hm] at hs
              have hcoll : hasColl H a k1 (xs :: msgs) = true :=
                decide_eq_true ⟨xs, List.mem_cons_self, m', List.mem_cons_of_mem _ hm',
                  hne.symm, hm'eq.symm⟩
              rw [← run_bind, bind_assoc, show Pr[(ProbOracleComp.sample ($ᵗ K) >>= fun y =>
                  idealMsgsLoop L a B (Function.update msgTbl ⟨xs, h⟩ (some y)) (xs :: msgs) r'
                    (some (st', y)) >>= fun all => pure (hasColl H a k1 all)).run
                  fun q => pure (H q)] = 1 by
                simp only [run_bind, run_sample]
                exact prob_bind_eq_one_of_forall _ _ fun y => by
                  rw [← run_bind]
                  exact prob_idealMsgs_hasColl_eq_one_of_already L H a k1 B _ _ r' _ hcoll]
              exact abs_prob_sub_le_one _ _
            | none =>
              simp only [bind_assoc, run_bind, run_sample]
              refine abs_prob_bind_sub_le _ _ _ _ fun y => ?_
              rw [← run_bind]
              exact abs_lazy_hybrid_sub_ideal_le L H a k1 B
                (Function.update outTbl (cascadeState H a k1 xs) (some y))
                (Function.update msgTbl ⟨xs, h⟩ (some y)) (xs :: msgs) r' (some (st', y))
                (fun m y0 hm0 => by
                  by_cases hmeq : m = ⟨xs, h⟩
                  · subst hmeq
                    simp only [Function.update_self, Option.some.injEq] at hm0
                    simp [hm0]
                  · simp only [Function.update_of_ne hmeq] at hm0
                    have hstne : cascadeState H a k1 m.val ≠ cascadeState H a k1 xs := fun hst =>
                      by cases (ho ▸ hst ▸ hinv m y0 hm0)
                    simp [Function.update_of_ne hstne, hinv m y0 hm0])
                (fun s hs => by
                  by_cases hseq : s = cascadeState H a k1 xs
                  · exact hseq ▸ ⟨xs, List.mem_cons_self, h, rfl⟩
                  · obtain ⟨m, hm', hl, heq⟩ := hseen s (by simpa [hseq] using hs)
                    exact ⟨m, List.mem_cons_of_mem _ hm', hl, heq⟩)
                (fun m => by
                  by_cases hmeq : m = ⟨xs, h⟩
                  · subst hmeq
                    simp only [Function.update_self, Option.isSome_some, List.mem_cons_self]
                  · have hv : m.val ≠ xs := fun hval => hmeq (Subtype.ext hval)
                    simp only [Function.update_of_ne hmeq, List.mem_cons, hv, false_or, hmsgs m])
        · simp [h, run_pure]
    · simp [run_pure]

/-! ### Cylinder-Restricted Collision Mass Bound -/

private noncomputable def cylCollAcc
    [Fintype Salt] [DecidableEq Salt] [DecidableEq K] [Fintype M] [DecidableEq M]
    (μ : PMF (OracleDom Salt K M → K)) (J : Finset (OracleDom Salt K M))
    (z : OracleDom Salt K M → K) (a : Salt)
    (p : ProbOracleComp (fun _ : OracleDom Salt K M => K) (List (List M))) : ℝ :=
  ∑ H : OracleDom Salt K M → K, if ∀ x ∈ J, H x = z x then
    (μ H).toReal * Pr[ProbOracleComp.run (p >>= fun all => ProbOracleComp.sample ($ᵗ K) >>=
      fun k1 => pure (hasColl H a k1 all)) fun q => pure (H q)]
  else 0

private theorem cylCollAcc_weighted_sum_eq
    [Fintype Salt] [DecidableEq Salt] [DecidableEq K] [Fintype M] [DecidableEq M] {ι : Type}
    [Fintype ι] (μ : PMF (OracleDom Salt K M → K)) (J : Finset (OracleDom Salt K M))
    (z : OracleDom Salt K M → K) (a : Salt) (w : ℝ)
    (p : ProbOracleComp (fun _ : OracleDom Salt K M => K) (List (List M)))
    (f : ι → ProbOracleComp (fun _ : OracleDom Salt K M => K) (List (List M)))
    (hstep : ∀ H, Pr[ProbOracleComp.run (p >>= fun all => ProbOracleComp.sample ($ᵗ K) >>=
        fun k1 => pure (hasColl H a k1 all)) fun q => pure (H q)] =
      w * ∑ i : ι, Pr[ProbOracleComp.run (f i >>= fun all => ProbOracleComp.sample ($ᵗ K) >>=
        fun k1 => pure (hasColl H a k1 all)) fun q => pure (H q)]) :
    cylCollAcc μ J z a p = w * ∑ i : ι, cylCollAcc μ J z a (f i) := by
  unfold cylCollAcc
  rw [Finset.mul_sum]
  calc _ = ∑ H, ∑ i : ι, w * if ∀ x ∈ J, H x = z x then
        (μ H).toReal * Pr[ProbOracleComp.run (f i >>= fun all => ProbOracleComp.sample ($ᵗ K) >>=
          fun k1 => pure (hasColl H a k1 all)) fun q => pure (H q)] else 0 :=
      Finset.sum_congr rfl fun H _ => by
        by_cases hJ : ∀ x ∈ J, H x = z x
        · rw [ite_eq_left hJ, hstep H, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by
            rw [ite_eq_left hJ]
            ring
        · rw [ite_eq_right hJ]
          exact (Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right hJ, mul_zero]).symm
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

private theorem cylCollAcc_query_det
    [Fintype Salt] [DecidableEq Salt] [DecidableEq K] [Fintype M] [DecidableEq M]
    {P : ℕ} (O : BitFixingOracle (OracleDom Salt K M) K P) (a : Salt)
    (J : Finset (OracleDom Salt K M)) (z : OracleDom Salt K M → K)
    (q : OracleDom Salt K M) (val : K)
    (cont : K → ProbOracleComp (fun _ : OracleDom Salt K M => K) (List (List M)))
    (hval : ∀ H ∈ O.toPMF.support, (∀ x ∈ J, H x = z x) → H q = val) :
    cylCollAcc O.toPMF J z a (OracleComp.query (Sum.inr q) >>= cont) =
      cylCollAcc O.toPMF J z a (cont val) :=
  Finset.sum_congr rfl fun H _ => by
    by_cases hJ : ∀ x ∈ J, H x = z x
    · rw [ite_eq_left hJ, ite_eq_left hJ, bind_assoc, prob_run_query_inr]
      by_cases hH : H ∈ O.toPMF.support
      · rw [hval H hH hJ]
      · rw [(O.toPMF.apply_eq_zero_iff H).mpr hH, ENNReal.toReal_zero, zero_mul, zero_mul]
    · rw [ite_eq_right hJ, ite_eq_right hJ]

private theorem cylCollAcc_bind_le
    [Fintype Salt] [DecidableEq Salt] [DecidableEq K] [Fintype M] [DecidableEq M]
    {P : ℕ} (O : BitFixingOracle (OracleDom Salt K M) K P) (a : Salt)
    {α : Type} {p : ProbOracleComp (fun _ : OracleDom Salt K M => K) α} {t : ℕ}
    (hp : p.IsQueryBounded t)
    (cont : α → ProbOracleComp (fun _ : OracleDom Salt K M => K) (List (List M))) {C : ℝ} :
    ∀ (J : Finset (OracleDom Salt K M)) (z : OracleDom Salt K M → K), Disjoint J O.fixed →
      (∀ (v : α) (J' : Finset (OracleDom Salt K M)) (z' : OracleDom Salt K M → K),
        J'.card ≤ J.card + t → Disjoint J' O.fixed →
        cylCollAcc O.toPMF J' z' a (cont v) ≤ C * (1 / (Fintype.card K : ℝ) ^ J'.card)) →
      cylCollAcc O.toPMF J z a (p >>= cont) ≤ C * (1 / (Fintype.card K : ℝ) ^ J.card) := by
  induction hp with
  | pure v m => exact fun J z hJD hcont => hcont v J z (Nat.le_add_right _ _) hJD
  | liftBind q contP m _ ih =>
    intro J z hJD hcont
    have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero] at hcont ⊢
      change cylCollAcc O.toPMF J z a
        (OracleComp.query (Sum.inl d) >>= fun c => contP c >>= cont) ≤ _
      rw [cylCollAcc_weighted_sum_eq O.toPMF J z a (((d + 1 : ℕ) : ℝ)⁻¹) _
        (fun c : Fin (d + 1) => contP c >>= cont) fun H => by rw [bind_assoc, prob_run_query_inl]]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c J z hJD hcont)
        (by positivity)).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ (by positivity)])
    | inr q =>
      simp only [Sum.elim_inr] at hcont ⊢
      change cylCollAcc O.toPMF J z a
        (OracleComp.query (Sum.inr q) >>= fun r => contP r >>= cont) ≤ _
      by_cases hqI : q ∈ O.fixed
      · rw [cylCollAcc_query_det O a J z q (O.vals q) _
          fun H hH _ => (O.mem_support_toPMF_iff H).mp hH q hqI]
        exact ih (O.vals q) J z hJD fun v J' z' hcard hJD' => hcont v J' z' (by omega) hJD'
      · by_cases hqJ : q ∈ J
        · rw [cylCollAcc_query_det O a J z q (z q) _ fun H _ hJ => hJ q hqJ]
          exact ih (z q) J z hJD fun v J' z' hcard hJD' => hcont v J' z' (by omega) hJD'
        · have hsplit : cylCollAcc O.toPMF J z a
              (OracleComp.query (Sum.inr q) >>= fun r => contP r >>= cont) =
              ∑ r : K, cylCollAcc O.toPMF (insert q J) (Function.update z q r) a
                (contP r >>= cont) := by
            unfold cylCollAcc
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun H _ => ?_
            by_cases hJ : ∀ x ∈ J, H x = z x
            · rw [ite_eq_left hJ, bind_assoc, prob_run_query_inr, Finset.sum_eq_single (H q)]
              · have hins : ∀ x ∈ insert q J, H x = Function.update z q (H q) x := fun x hx => by
                  rcases Finset.mem_insert.mp hx with rfl | hxJ
                  · simp
                  · simp [show x ≠ q from fun h => hqJ (h ▸ hxJ), hJ x hxJ]
                rw [ite_eq_left hins]
              · intro r _ hr
                have hnot : ¬ ∀ x ∈ insert q J, H x = Function.update z q r x := fun h =>
                  hr (by simpa using (h q (Finset.mem_insert_self q J)).symm)
                rw [ite_eq_right hnot]
              · exact fun h => absurd (Finset.mem_univ _) h
            · rw [ite_eq_right hJ]
              symm
              refine Finset.sum_eq_zero fun r _ => ite_eq_right fun h =>
                hJ fun x hxJ => by
                  simpa [show x ≠ q from fun hx => hqJ (hx ▸ hxJ)] using
                    h x (Finset.mem_insert_of_mem hxJ)
          have hJD' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJD⟩
          have hcard' : (insert q J).card = J.card + 1 := Finset.card_insert_of_notMem hqJ
          rw [hsplit]
          exact (Finset.sum_le_sum fun r _ => ih r (insert q J) (Function.update z q r) hJD'
            fun v J' z' hcard hJD'' => hcont v J' z' (by omega) hJD'').trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard', pow_succ]
            field_simp [hK_pos.ne'])

private theorem cylCollAcc_pure_le
    [Fintype Salt] [DecidableEq Salt] [DecidableEq K] [Fintype M] [DecidableEq M]
    {P : ℕ} (O : BitFixingOracle (OracleDom Salt K M) K P) (a : Salt) (L : ℕ)
    (J : Finset (OracleDom Salt K M)) (z : OracleDom Salt K M → K)
    {msgs : List (List M)} (hmlen : ∀ m ∈ msgs, m.length ≤ L) (hJD : Disjoint J O.fixed) :
    let S0 := badInKeys O.fixed a ∪ badInKeys J a
    let edges := bfsEdges L msgs
    cylCollAcc O.toPMF J z a (pure msgs) ≤
      (((edges.length + 1) * S0.card + (edges.length + 1).choose 2 : ℕ) : ℝ) /
        (Fintype.card K : ℝ) * (1 / (Fintype.card K : ℝ) ^ J.card) := by
  intro S0 edges
  refine (Finset.sum_le_sum (g := fun H => if ∀ x ∈ J, H x = z x then
      (O.toPMF H).toReal * Pr[(checkCascade a S0 edges).run fun q => pure (H q)] else 0)
    fun H _ => ?_).trans (cylinderAcc_checkCascade_le O a L msgs J z S0 hJD
      Finset.subset_union_left fun u x hmem =>
        Finset.mem_union_right _ ((mem_badInKeys_iff J a u).mpr ⟨x, hmem⟩))
  by_cases hJ : ∀ x ∈ J, H x = z x
  · rw [ite_eq_left hJ, ite_eq_left hJ]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hempty : edges.isEmpty
    · have hno (k1 : K) : hasColl H a k1 msgs = false := by
        simp only [hasColl, decide_eq_false_iff_not, not_exists, not_and]
        intro m₁ hm₁ m₂ hm₂ hne _
        have hnil (m : List M) (hm : m ∈ msgs) : m = [] := by
          rcases bfsEdges_covers hm (hmlen m hm) with rfl | ⟨e, he, _⟩
          · rfl
          · have hne : bfsEdges L msgs = [] := List.isEmpty_iff.mp hempty
            rw [hne] at he
            cases he
        exact hne (by rw [hnil m₁ hm₁, hnil m₂ hm₂])
      simp [pure_bind, run_sample, hno]
    · simp only [checkCascade, hempty, Bool.false_eq_true, ↓reduceIte, pure_bind, run_bind,
        run_sample, ProbComp.probability_bind]
      refine Finset.sum_le_sum fun k1 _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hk : hasColl H a k1 msgs = true
      · rw [hk]
        have h1 := prob_checkCascade_eq_one_of_collision H a S0 hmlen k1
          (by simpa [hasColl, decide_eq_true_eq] using hk)
        by_cases hkS : k1 ∈ S0
        · simp [hkS]
        · simp only [hkS, ↓reduceIte] at h1 ⊢
          rw [h1]
          simp
      · simp [Bool.eq_false_iff.mpr hk]
  · rw [ite_eq_right hJ, ite_eq_right hJ]

private theorem cylCollAcc_idealMsgs_le
    [Fintype Salt] [DecidableEq Salt] [DecidableEq K] [Fintype M] [DecidableEq M]
    {P L q T : ℕ} (O : BitFixingOracle (OracleDom Salt K M) K P) (a : Salt)
    {B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (tbl : BlockMsg M L → Option K) (msgs : List (List M))
      (st : Option (State × K)) (J : Finset (OracleDom Salt K M)) (z : OracleDom Salt K M → K),
      msgs.length + r ≤ q → (∀ m ∈ msgs, m.length ≤ L) →
      J.card + (r + 1) * T ≤ (q + 1) * T → Disjoint J O.fixed →
      cylCollAcc O.toPMF J z a (idealMsgsLoop L a B tbl msgs r st) ≤
        ((((q * L + 1) * ((badInKeys O.fixed a).card + (q + 1) * T) +
          (q * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
          (1 / (Fintype.card K : ℝ) ^ J.card)
  | r, tbl, msgs, st, J, z, hqlen, hmlen, hJcard, hJD => by
    have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    unfold idealMsgsLoop
    refine cylCollAcc_bind_le O a (hB (a, st)) _ J z hJD fun resp J' z' hcard' hJD' => ?_
    have hJ'le : J'.card ≤ (q + 1) * T := by
      have : (r + 1) * T = r * T + T := by ring
      omega
    have hbase : cylCollAcc O.toPMF J' z' a (pure msgs) ≤
        ((((q * L + 1) * ((badInKeys O.fixed a).card + (q + 1) * T) +
          (q * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
          (1 / (Fintype.card K : ℝ) ^ J'.card) :=
      (cylCollAcc_pure_le O a L J' z' hmlen hJD').trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by
          have he : (bfsEdges L msgs).length ≤ q * L :=
            (bfsEdges_length_le L msgs).trans (Nat.mul_le_mul_right L (by omega))
          have hbadJ : (badInKeys J' a).card ≤ (q + 1) * T :=
            ((Finset.single_le_sum (f := fun b => (badInKeys J' b).card)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans
              (sum_card_badInKeys_le J')).trans hJ'le
          have hs := (Finset.card_union_le (badInKeys O.fixed a) (badInKeys J' a)).trans
            (Nat.add_le_add_left hbadJ _)
          exact_mod_cast Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right he 1) hs)
            (Nat.choose_le_choose 2 (Nat.add_le_add_right he 1))) hK_pos.le) (by positivity))
    rcases resp with ⟨xs, st'⟩ | _
    · cases r with
      | zero => exact hbase
      | succ r' =>
        have hTstep : J'.card + (r' + 1) * T ≤ (q + 1) * T := by
          have : (r' + 1 + 1) * T = (r' + 1) * T + T := by ring
          omega
        by_cases h : xs.length ≤ L
        · simp only [h, ↓reduceDIte]
          cases tbl ⟨xs, h⟩ with
          | some y =>
            exact cylCollAcc_idealMsgs_le (q := q) O a hB r' tbl msgs (some (st', y)) J' z'
              (by omega) hmlen hTstep hJD'
          | none =>
            rw [cylCollAcc_weighted_sum_eq O.toPMF J' z' a (Fintype.card K : ℝ)⁻¹ _
              (fun y : K => idealMsgsLoop L a B (Function.update tbl ⟨xs, h⟩ (some y))
                (xs :: msgs) r' (some (st', y))) fun H => by
                rw [bind_assoc, run_bind, run_sample, ProbComp.probability_bind,
                  ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
                  div_eq_inv_mul]]
            exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
              cylCollAcc_idealMsgs_le (q := q) O a hB r' (Function.update tbl ⟨xs, h⟩ (some y))
                (xs :: msgs) (some (st', y)) J' z' (by
                  simp only [List.length_cons]
                  omega)
                (fun m hm => by
                  rcases List.mem_cons.mp hm with rfl | hm
                  · exact h
                  · exact hmlen m hm) hTstep hJD') (by positivity)).trans_eq
              (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                inv_mul_cancel_left₀ hK_pos.ne'])
        · simpa [h] using hbase
    · exact hbase

end Coupling

/-! ### Main Inner-Cascade `BF-ROM` Bound -/

/-- **Inner-Cascade Stage Bound (`BF-ROM`).** Replacing `fOut (cascadeState H a k1 xs)` in
`saltedCascadeHybridExp` by an independent uniform random function `f : BlockMsg M L -> K` changes
the acceptance probability against any `P`-bit-fixing oracle `O` by at most
`(q * L + 1) * P / (|Salt| * |K|) + ((q * L + 1) * ((q + 1) * T) + (q * L + 1).choose 2) / |K|`. -/
public theorem bfrom_saltedCascade_inner_le {Salt K M State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M]
    {P L q T : ℕ} (O : BitFixingOracle (OracleDom Salt K M) K P)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedCascadeHybridExp L q) B)
      (bfromGame O (saltedCascadeIdealExp L q) B) : ℝ) ≤
      ((q * L + 1 : ℕ) : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q * L + 1) * ((q + 1) * T) + (q * L + 1).choose 2 : ℕ) : ℝ) /
          (Fintype.card K : ℝ) := by
  let : Fintype (OracleDom Salt K M → K) := Pi.instFintype
  have hSalt_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hcongr (H : OracleDom Salt K M → K) (a : Salt) (k1 : K) (fOut : K → K) (r : ℕ)
      (st : Option (State × K)) :
      (saltedCascadeLoop L a (fun m => cascadeStateM a k1 m.val >>= fun s => pure (fOut s))
        B r st).run (fun q => pure (H q)) =
      (saltedCascadeLoop L a (fun m => pure (fOut (cascadeState H a k1 m.val)))
        B r st).run (fun q => pure (H q)) := by
    induction r generalizing st with
    | zero =>
      unfold saltedCascadeLoop
      rfl
    | succ r' ih =>
      unfold saltedCascadeLoop
      simp only [run_bind]
      refine congrArg (_ >>= ·) (funext ?_)
      rintro (⟨xs, st'⟩ | b)
      · by_cases h : xs.length ≤ L
        · simp only [h, ↓reduceDIte, run_bind, run_cascadeStateM, pure_bind, run_pure]
          exact ih _
        · simp [h]
      · rfl
  have hreal_eq : Pr[bfromGame O (saltedCascadeHybridExp L q) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
        ((Fintype.card K : ℝ)⁻¹ * ∑ k1 : K, Pr[(lazyCascadeLoop L a
          (fun m => cascadeState H a k1 m.val) B (fun _ => none) q none).run
          fun q => pure (H q)]) := by
    rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [saltedCascadeHybridExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal,
      show ∀ (H : OracleDom Salt K M → K) (a : Salt),
        ∑ k1 : K, (Fintype.card K : ℝ)⁻¹ * ∑ fOut : K → K,
          (Fintype.card (K → K) : ℝ)⁻¹ * Pr[(saltedCascadeLoop L a
            (fun m => cascadeStateM a k1 m.val >>= fun st => pure (fOut st)) B q none).run
            fun q => pure (H q)] =
        (Fintype.card K : ℝ)⁻¹ * ∑ k1 : K, Pr[(lazyCascadeLoop L a
          (fun m => cascadeState H a k1 m.val) B (fun _ => none) q none).run
          fun q => pure (H q)] from fun H a => by
        rw [← Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun k1 _ => by
          simpa only [Probability.PMF.uniformOfFintype_apply_toReal, hcongr H a k1] using
            prob_empty_lazy_eq L a (fun m : BlockMsg M L => cascadeState H a k1 m.val) H B q),
      ← Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp only [mul_left_comm]
  have hideal_eq : Pr[bfromGame O (saltedCascadeIdealExp L q) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
        Pr[(lazyCascadeLoop L a id B (fun _ => none) q none).run fun q => pure (H q)] := by
    rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [saltedCascadeIdealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal,
      show ∀ (H : OracleDom Salt K M → K) (a : Salt),
        ∑ f : BlockMsg M L → K, (Fintype.card (BlockMsg M L → K) : ℝ)⁻¹ *
          Pr[(saltedCascadeLoop L a (fun m => pure (f m)) B q none).run fun q => pure (H q)] =
        Pr[(lazyCascadeLoop L a id B (fun _ => none) q none).run fun q => pure (H q)] from
        fun H a => by
          simpa only [Probability.PMF.uniformOfFintype_apply_toReal, id_eq] using
            prob_empty_lazy_eq L a (id : BlockMsg M L → BlockMsg M L) H B q,
      ← Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp only [mul_left_comm]
  have hpoint (a : Salt) :
      |∑ H, (O.toPMF H).toReal * ((Fintype.card K : ℝ)⁻¹ * ∑ k1 : K,
          Pr[(lazyCascadeLoop L a (fun m => cascadeState H a k1 m.val) B (fun _ => none) q
            none).run fun q => pure (H q)] -
         Pr[(lazyCascadeLoop L a id B (fun _ => none) q none).run fun q => pure (H q)])| ≤
        (((q * L + 1) * ((badInKeys O.fixed a).card + (q + 1) * T) +
          (q * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
    have hc := cylCollAcc_idealMsgs_le (L := L) (q := q) O a hB q (fun _ => none) [] none ∅
      (fun _ => Classical.choice ‹Nonempty K›) (by simp) (by simp) (by simp)
      (Finset.disjoint_empty_left _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun H _ => ?_).trans
      (by simpa only [cylCollAcc, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte,
        Finset.card_empty, pow_zero, div_one, mul_one] using hc))
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [run_bind]
    simp_rw [run_bind, run_sample]
    rw [prob_bind_uniform_comm, show (Fintype.card K : ℝ)⁻¹ * ∑ k1 : K,
          Pr[(lazyCascadeLoop L a (fun m => cascadeState H a k1 m.val) B (fun _ => none) q
            none).run fun q => pure (H q)] -
          Pr[(lazyCascadeLoop L a id B (fun _ => none) q none).run fun q => pure (H q)] =
        (Fintype.card K : ℝ)⁻¹ * ∑ k1 : K,
          (Pr[(lazyCascadeLoop L a (fun m => cascadeState H a k1 m.val) B (fun _ => none) q
            none).run fun q => pure (H q)] -
           Pr[(lazyCascadeLoop L a id B (fun _ => none) q none).run fun q => pure (H q)]) by
        rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          inv_mul_cancel_left₀ hK_pos.ne'], abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k1 _ => by
        simpa only [run_bind, run_pure] using
          abs_lazy_hybrid_sub_ideal_le L H a k1 B (fun _ => none) (fun _ => none) [] q none
            (fun _ _ h => by cases h) (fun _ h => by simp at h) (fun _ => by simp))) (by positivity)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hreal_eq, hideal_eq,
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => by
      simpa only [← Finset.sum_sub_distrib, ← mul_sub] using hpoint a)) (by positivity)).trans ?_
  calc (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
          (((q * L + 1) * ((badInKeys O.fixed a).card + (q + 1) * T) +
            (q * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card K : ℝ)
      = ((q * L + 1 : ℕ) : ℝ) * (∑ a : Salt, ((badInKeys O.fixed a).card : ℝ)) /
            ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          (((q * L + 1) * ((q + 1) * T) + (q * L + 1).choose 2 : ℕ) : ℝ) /
            (Fintype.card K : ℝ) := by
          rw [← Finset.sum_div]
          push_cast
          simp_rw [mul_add, add_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hSalt_pos.ne', hK_pos.ne']
    _ ≤ _ := by
          gcongr
          exact_mod_cast (sum_card_badInKeys_le O.fixed).trans O.card_le

end Cslib.Crypto.AIROM.SaltedCascade
