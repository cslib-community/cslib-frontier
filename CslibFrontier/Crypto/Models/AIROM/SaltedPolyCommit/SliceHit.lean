/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fresh-Slice Schwartz-Zippel Hitting Lemma for `BF-ROM`

Provides generic fresh-slice hitting infrastructure over a `P`-bit-fixing oracle
`O : BitFixingOracle (Salt x Stmt) F P`: when `a : Salt` is disjoint from `O.fixed` and each bad
statement `s : Stmt` admits at most `m` accepting challenges `gamma : F`, any `T`-query
computation followed by querying `(a, s)` hits a bad accepting pair with probability at most
`(T + 1) * m / |F|`.
-/

namespace Cslib.Crypto.AIROM.SaltedPolyCommit

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

private theorem cylinderAcc_badHit_base {Stmt F : Type}
    [Fintype Stmt] [DecidableEq Stmt] [Fintype F] [Nonempty F] [DecidableEq F]
    (bad : Stmt → Prop) [DecidablePred bad] (acc : Stmt → F → Bool) {m T : ℕ}
    (hSZ : ∀ s, bad s → (Finset.univ.filter fun γ : F => acc s γ = true).card ≤ m)
    (s : Stmt) (J : Finset Stmt) (z : Stmt → F)
    (hgood : ∀ x ∈ J, bad x → acc x (z x) = false) :
    cylinderAcc (uniformOracle Stmt F) J z
      (ProbOracleComp.query s >>= fun γ => pure (decide (bad s) && acc s γ)) ≤
      (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) * (1 / (Fintype.card F : ℝ) ^ J.card) := by
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  change cylinderAcc _ _ _ (OracleComp.query (Sum.inr s) >>= _) ≤ _
  by_cases hsJ : s ∈ J
  · have hbf : (decide (bad s) && acc s (z s)) = false := by
      by_cases h : bad s <;> simp [h, hgood s hsJ]
    rw [cylinderAcc_query_inr_mem _ z hsJ, hbf, cylinderAcc_pure_false]
    positivity
  · rw [cylinderAcc_split_coord _ z hsJ]
    by_cases hs_bad : bad s
    · simp_rw [show ∀ γ : F,
          cylinderAcc (uniformOracle Stmt F) (insert s J) (Function.update z s γ)
            (pure (decide (bad s) && acc s γ)) =
          if acc s γ = true then 1 / (Fintype.card F : ℝ) ^ (J.card + 1) else 0 from fun γ => by
        cases hγ : acc s γ
        · simp [hs_bad]
        · simp only [decide_eq_true hs_bad, Bool.true_and, ↓reduceIte, cylinderAcc_pure_true,
            uniformOracle_cylinder_toReal, Finset.card_insert_of_notMem hsJ],
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      calc _ = ((Finset.univ.filter fun γ : F => acc s γ = true).card : ℝ) /
              (Fintype.card F : ℝ) * (1 / (Fintype.card F : ℝ) ^ J.card) := by
            rw [pow_succ]
            field_simp [hF.ne']
        _ ≤ _ := by
            gcongr
            exact_mod_cast (hSZ s hs_bad).trans (Nat.le_mul_of_pos_left m (Nat.succ_pos T))
    · simp only [decide_eq_false hs_bad, Bool.false_and, cylinderAcc_pure_false,
        Finset.sum_const_zero]
      positivity

private theorem cylinderAcc_badHit_step {Stmt F : Type}
    [Fintype Stmt] [DecidableEq Stmt] [Fintype F] [Nonempty F] [DecidableEq F]
    (bad : Stmt → Prop) (acc : Stmt → F → Bool) {m k : ℕ}
    (hSZ : ∀ s, bad s → (Finset.univ.filter fun γ : F => acc s γ = true).card ≤ m)
    (q : Stmt) (cont : F → ProbOracleComp (fun _ : Stmt => F) Bool)
    (J : Finset Stmt) (z : Stmt → F) (hqJ : q ∉ J)
    (hgood : ∀ x ∈ J, bad x → acc x (z x) = false)
    (ih : ∀ γ : F, (∀ x ∈ insert q J, bad x → acc x (Function.update z q γ x) = false) →
      cylinderAcc (uniformOracle Stmt F) (insert q J) (Function.update z q γ) (cont γ) ≤
        (((k + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) *
          (1 / (Fintype.card F : ℝ) ^ (J.card + 1))) :
    cylinderAcc (uniformOracle Stmt F) J z (OracleComp.query (Sum.inr q) >>= cont) ≤
      (((k + 2) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) * (1 / (Fintype.card F : ℝ) ^ J.card) := by
  classical
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  set base : ℝ := 1 / (Fintype.card F : ℝ) ^ (J.card + 1)
  set tail : ℝ := (((k + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) * base
  rw [cylinderAcc_split_coord _ z hqJ]
  have hterm (γ : F) :
      cylinderAcc (uniformOracle Stmt F) (insert q J) (Function.update z q γ) (cont γ) ≤
      (if bad q ∧ acc q γ = true then base else 0) + tail := by
    by_cases hhit : bad q ∧ acc q γ = true
    · rw [ite_eq_left hhit]
      have h1 := cylinderAcc_le_cylinder (uniformOracle Stmt F) (insert q J)
        (Function.update z q γ) (cont γ)
      rw [uniformOracle_cylinder_toReal, Finset.card_insert_of_notMem hqJ] at h1
      linarith [show 0 ≤ tail by positivity]
    · rw [ite_eq_right hhit, zero_add]
      refine ih γ fun x hx hbx => ?_
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · exact (Function.update_self x γ z).symm ▸ Bool.eq_false_iff.mpr fun h => hhit ⟨hbx, h⟩
      · exact (Function.update_of_ne (fun h : x = q => hqJ (h ▸ hxJ)) γ z).symm ▸ hgood x hxJ hbx
  have hhit_sum : ∑ γ : F, (if bad q ∧ acc q γ = true then base else 0) ≤ (m : ℝ) * base := by
    by_cases hbq : bad q
    · simpa [hbq, Finset.sum_ite, nsmul_eq_mul] using
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hSZ q hbq)) (show 0 ≤ base by positivity)
    · simp only [hbq, false_and, ↓reduceIte, Finset.sum_const_zero]
      positivity
  calc _ ≤ (∑ γ : F, if bad q ∧ acc q γ = true then base else 0) + (Fintype.card F : ℝ) * tail :=
        (Finset.sum_le_sum fun γ _ => hterm γ).trans_eq <| by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (m : ℝ) * base + (Fintype.card F : ℝ) * tail := add_le_add hhit_sum le_rfl
    _ = _ := by
        dsimp only [base, tail]
        rw [pow_succ]
        push_cast
        field_simp [hF.ne']
        ring

/-- Cylinder-restricted hitting bound against a uniform random oracle: if every `s` satisfying
`bad s` accepts at most `m` challenges `gamma : F`, then any `T`-query computation outputting `s`
followed by querying `s` hits a bad accepting pair with cylinder mass at most
`(T + 1) * m / |F| * |F| ^ (-|J|)`. -/
public theorem cylinderAcc_badHit_le {Stmt F : Type}
    [Fintype Stmt] [DecidableEq Stmt] [Fintype F] [Nonempty F] [DecidableEq F]
    (bad : Stmt → Prop) [DecidablePred bad] (acc : Stmt → F → Bool) {m : ℕ}
    (hSZ : ∀ s, bad s → (Finset.univ.filter fun γ : F => acc s γ = true).card ≤ m)
    {T : ℕ} {p : ProbOracleComp (fun _ : Stmt => F) Stmt} (hp : p.IsQueryBounded T)
    (J : Finset Stmt) (z : Stmt → F)
    (hgood : ∀ x ∈ J, bad x → acc x (z x) = false) :
    cylinderAcc (uniformOracle Stmt F) J z
      (p >>= fun s => ProbOracleComp.query s >>= fun γ => pure (decide (bad s) && acc s γ)) ≤
      (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) * (1 / (Fintype.card F : ℝ) ^ J.card) := by
  induction hp generalizing J z with
  | pure s k =>
    simpa only [pure_bind] using cylinderAcc_badHit_base bad acc hSZ s J z hgood
  | liftBind q cont k _ ih =>
    rw [bind_assoc]
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      rw [cylinderAcc_query_inl]
      refine (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun a _ => ih a J z hgood) (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    | inr s =>
      simp only [Sum.elim_inr]
      by_cases hsJ : s ∈ J
      · rw [cylinderAcc_query_inr_mem _ z hsJ]
        refine (ih (z s) J z hgood).trans ?_
        have hle : (k + 1) * m ≤ (k + 1 + 1) * m := Nat.mul_le_mul_right m (Nat.le_succ _)
        gcongr
      · refine cylinderAcc_badHit_step bad acc hSZ s _ J z hsJ hgood fun γ hgood' => ?_
        simpa only [Finset.card_insert_of_notMem hsJ] using
          ih γ (insert s J) (Function.update z s γ) hgood'

private def sliceSim {Salt Stmt F : Type} [DecidableEq Salt]
    (a : Salt) (H : Salt × Stmt → F) :
    (Salt × Stmt) → ProbOracleComp (fun _ : Stmt => F) F :=
  fun x => if x.1 = a then ProbOracleComp.query x.2 else pure (H x)

private theorem run_simulate_sliceSim {Salt Stmt F α : Type} [DecidableEq Salt]
    (a : Salt) (H : Salt × Stmt → F) (f : Stmt → F)
    (p : ProbOracleComp (fun _ : Salt × Stmt => F) α) :
    (p.simulate (sliceSim a H)).run (fun s => pure (f s)) =
      p.run (fun x => pure (Function.extend (fun s : Stmt => (a, s)) f H x)) := by
  have he : Function.Injective (fun s : Stmt => (a, s)) := fun _ _ h => by simpa using h
  rw [ProbOracleComp.run_simulate]
  congr 1
  funext x
  by_cases hxa : x.1 = a
  · rcases x with ⟨a', s⟩
    subst hxa
    simp only [sliceSim, ↓reduceIte, run_query, he.extend_apply]
  · have hnot : ¬ ∃ s : Stmt, (a, s) = x := fun ⟨s, hs⟩ => hxa (by rw [← hs])
    simp only [sliceSim, hxa, ↓reduceIte, run_pure, Function.extend_apply' _ _ _ hnot]

/-- Fresh-slice hitting bound under a `P`-bit-fixing oracle: if slice `a` is completely disjoint
from `O.fixed` and every `s` satisfying `bad s` accepts at most `m` challenges `gamma : F`, then
any `T`-query computation outputting `s` followed by querying `(a, s)` wins with probability at
most `(T + 1) * m / |F|`. -/
public theorem prob_slice_badHit_le {Salt Stmt F : Type}
    [Fintype Salt] [DecidableEq Salt] [Fintype Stmt] [DecidableEq Stmt]
    [Fintype F] [Nonempty F]
    {P T m : ℕ} (O : BitFixingOracle (Salt × Stmt) F P)
    (a : Salt) (hfree : ∀ s : Stmt, (a, s) ∉ O.fixed)
    (bad : Stmt → Prop) [DecidablePred bad] (acc : Stmt → F → Bool)
    (hSZ : ∀ s, bad s → (Finset.univ.filter fun γ : F => acc s γ = true).card ≤ m)
    (p : ProbOracleComp (fun _ : Salt × Stmt => F) Stmt) (hp : p.IsQueryBounded T) :
    Pr[evalAgainstOracle O.toPMF (do
      let s ← p
      let γ ← ProbOracleComp.query (a, s)
      return decide (bad s) && acc s γ)] ≤ (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  classical
  let prog := do
    let s ← p
    let γ ← ProbOracleComp.query (a, s)
    return decide (bad s) && acc s γ
  have he : Function.Injective (fun s : Stmt => (a, s)) := fun _ _ h => by simpa using h
  have hrew : evalAgainstOracle O.toPMF prog =
      O.toPMF.bind fun H => (uniformOracle Stmt F).bind fun f =>
        ProbComp.eval (prog.run fun x => pure (Function.extend (fun s => (a, s)) f H x)) :=
    (O.toPMF_bind_bind_extend he hfree fun H' =>
      ProbComp.eval (prog.run fun x => pure (H' x))).symm
  change Pr[evalAgainstOracle O.toPMF prog] ≤ _
  rw [hrew, Probability.PMF.bind_apply_toReal]
  refine Probability.PMF.sum_mul_le O.toPMF _ _ fun H => ?_
  have hinner : Pr[(uniformOracle Stmt F).bind fun f =>
        ProbComp.eval (prog.run fun x => pure (Function.extend (fun s => (a, s)) f H x))] =
      Pr[evalAgainstOracle (uniformOracle Stmt F) (prog.simulate (sliceSim a H))] := by
    simp only [evalAgainstOracle, run_simulate_sliceSim]
  have hsim : prog.simulate (sliceSim a H) =
      p.simulate (sliceSim a H) >>= fun s =>
        ProbOracleComp.query s >>= fun γ => pure (decide (bad s) && acc s γ) := by
    simp [prog, ProbOracleComp.simulate_bind, sliceSim]
  have hq : (p.simulate (sliceSim a H)).IsQueryBounded T :=
    hp.simulate (handler := sliceSim a H) fun x => by
      by_cases hx : x.1 = a
      · simp only [sliceSim, hx, ↓reduceIte]
        exact IsQueryBounded.query x.2
      · simp only [sliceSim, hx, ↓reduceIte]
        exact .pure _ 1
  rw [hinner, hsim, ← cylinderAcc_empty (uniformOracle Stmt F) (fun _ => Classical.arbitrary F)]
  simpa only [Finset.card_empty, pow_zero, div_one, mul_one] using
    cylinderAcc_badHit_le bad acc hSZ hq ∅ (fun _ => Classical.arbitrary F) (by simp)

end Cslib.Crypto.AIROM.SaltedPolyCommit
