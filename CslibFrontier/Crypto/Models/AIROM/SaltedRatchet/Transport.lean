/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRatchet.Defs
import CslibFrontier.Probability.PMF.Event

/-!
# Domain-Equivalence Transport into `SaltedSlice`

Internal helper module transporting `BitFixingOracle` distributions and `ProbOracleComp` programs
along a domain equivalence `e : D₁ ≃ D₂` (in particular
`sliceEquiv : RatchetDomain Salt K AD ≃ Salt x K x (AD + AD)`), enabling direct reuse of
`Cslib.Crypto.AIROM.bfrom_slice_avg_le` without duplicating slice-planting proofs.
-/

namespace Cslib.Crypto.AIROM.SaltedRatchet

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-- Reorder the salted ratchet oracle domain `Salt x ((K x AD) + (K x AD))` into the
`Salt x K x (AD + AD)` slice layout expected by `SaltedSlice.bfrom_slice_avg_le`. -/
@[expose] public def sliceEquiv {Salt K AD : Type} :
    RatchetDomain Salt K AD ≃ Salt × K × (AD ⊕ AD) where
  toFun
    | (a, Sum.inl (c, ad)) => (a, c, Sum.inl ad)
    | (a, Sum.inr (c, ad)) => (a, c, Sum.inr ad)
  invFun
    | (a, c, Sum.inl ad) => (a, Sum.inl (c, ad))
    | (a, c, Sum.inr ad) => (a, Sum.inr (c, ad))
  left_inv := by rintro ⟨a, ⟨c, ad⟩ | ⟨c, ad⟩⟩ <;> rfl
  right_inv := by rintro ⟨a, c, ad | ad⟩ <;> rfl

/-- Transport a `P`-bit-fixing oracle specification across a domain equivalence `e : D₁ ≃ D₂`. -/
@[expose] public def mapBitFixingOracle {D₁ D₂ R : Type} {P : ℕ} (e : D₁ ≃ D₂)
    (O : BitFixingOracle D₁ R P) : BitFixingOracle D₂ R P where
  fixed := O.fixed.map e.toEmbedding
  card_le := by simpa using O.card_le
  vals := O.vals ∘ e.symm

/-- Explicit pointwise probability mass of a `BitFixingOracle` distribution, derived from the
public `BitFixingOracle.mem_support_toPMF_iff` and `toPMF_cylinder_toReal` interface. -/
public theorem toPMF_apply_eq {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] [DecidableEq R] {P : ℕ} (O : BitFixingOracle D R P) (H : D → R) :
    (O.toPMF H).toReal =
      if ∀ x ∈ O.fixed, H x = O.vals x then
        1 / (Fintype.card R : ℝ) ^ (Fintype.card D - O.fixed.card)
      else 0 := by
  by_cases hH : ∀ x ∈ O.fixed, H x = O.vals x
  · rw [ite_eq_left hH]
    let J : Finset D := Finset.univ \ O.fixed
    have hdisj : Disjoint J O.fixed := disjoint_sdiff_self_left
    have hset : {H' : D → R | ∀ x ∈ J, H' x = H x} ∩ O.toPMF.support = {H} := by
      ext H'
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, O.mem_support_toPMF_iff,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨hJ, hF⟩ => funext fun x => ?_, fun h => by
        subst h
        exact ⟨fun _ _ => rfl, hH⟩⟩
      by_cases hx : x ∈ O.fixed
      · exact (hF x hx).trans (hH x hx).symm
      · exact hJ x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
    have hcyl := O.toPMF_cylinder_toReal hdisj H
    have hprob : Pr[O.toPMF, {H' | ∀ x ∈ J, H' x = H x}] = (O.toPMF H).toReal := by
      rw [Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_eq_single H]
      · simp [J]
      · intro H' _ hne
        by_cases hmem : H' ∈ {H' : D → R | ∀ x ∈ J, H' x = H x}
        · have hnot : H' ∉ O.toPMF.support := fun hs =>
            hne (Set.mem_singleton_iff.mp (hset ▸ ⟨hmem, hs⟩))
          rw [ite_eq_left hmem, (O.toPMF.apply_eq_zero_iff H').mpr hnot, ENNReal.toReal_zero]
        · exact ite_eq_right hmem
      · intro h
        exact absurd (Finset.mem_univ H) h
    have hcard : J.card = Fintype.card D - O.fixed.card := by simp [J, Finset.card_sdiff]
    rw [← hprob, hcyl, hcard]
  · rw [ite_eq_right hH]
    have hnot : H ∉ O.toPMF.support := fun hs => hH ((O.mem_support_toPMF_iff H).mp hs)
    rw [(O.toPMF.apply_eq_zero_iff H).mpr hnot, ENNReal.toReal_zero]

private theorem toPMF_map_comp_equiv {D₁ D₂ R : Type}
    [Fintype D₁] [DecidableEq D₁] [Fintype D₂] [DecidableEq D₂] [Fintype R] [Nonempty R]
    {P : ℕ} (e : D₁ ≃ D₂) (O : BitFixingOracle D₁ R P) :
    (mapBitFixingOracle e O).toPMF.map (fun H' => H' ∘ e) = O.toPMF := by
  classical
  ext H
  refine ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) |>.mp ?_
  let pe : (D₂ → R) ≃ (D₁ → R) := Equiv.arrowCongr e.symm (Equiv.refl R)
  rw [show (mapBitFixingOracle e O).toPMF.map (fun H' => H' ∘ e) =
      (mapBitFixingOracle e O).toPMF.map pe from rfl, PMF.map_apply, tsum_eq_single (pe.symm H)]
  · rw [ite_eq_left (pe.apply_symm_apply H).symm, toPMF_apply_eq, toPMF_apply_eq]
    have hiff : (∀ x ∈ (mapBitFixingOracle e O).fixed, pe.symm H x =
        (mapBitFixingOracle e O).vals x) ↔ ∀ x ∈ O.fixed, H x = O.vals x := by
      simp only [mapBitFixingOracle, Finset.mem_map, Equiv.toEmbedding_apply,
        Function.comp_apply, pe, Equiv.arrowCongr_symm, Equiv.symm_symm, Equiv.refl_symm,
        Equiv.arrowCongr_apply, Equiv.refl_apply]
      exact ⟨fun h x hx => by simpa using h (e x) ⟨x, hx, rfl⟩,
        fun h _ ⟨x, hx, heq⟩ => by simpa [← heq] using h x hx⟩
    have hcard : Fintype.card D₂ - (mapBitFixingOracle e O).fixed.card =
        Fintype.card D₁ - O.fixed.card := by
      simp [mapBitFixingOracle, Fintype.card_congr e]
    simp only [hiff, hcard]
  · intro H' hne
    exact ite_eq_right fun h => hne (pe.injective (h.symm.trans (pe.apply_symm_apply H).symm))

/-- Reindex external oracle queries of a `ProbOracleComp` along a domain equivalence `e`. -/
@[expose] public def reindexProg {D₁ D₂ R α : Type} (e : D₁ ≃ D₂)
    (p : ProbOracleComp (fun _ : D₁ => R) α) : ProbOracleComp (fun _ : D₂ => R) α :=
  ProbOracleComp.simulate (fun q => ProbOracleComp.query (e q)) p

private theorem reindexProg_inl {D₁ D₂ R α : Type} (e : D₁ ≃ D₂) (d : ℕ)
    (cont : Fin (d + 1) → ProbOracleComp (fun _ : D₁ => R) α) :
    reindexProg e (OracleComp.query (Sum.inl d) >>= cont) =
      ProbOracleComp.sample (ProbComp.unifFin d) >>= fun a => reindexProg e (cont a) := by
  have h := ProbOracleComp.simulate_bind
    (handler := fun q : D₁ => ProbOracleComp.query (spec := fun _ : D₂ => R) (e q))
    (program := (ProbOracleComp.sample (ProbComp.unifFin d) :
      ProbOracleComp (fun _ : D₁ => R) (Fin (d + 1))))
    (next := cont)
  rw [ProbOracleComp.simulate_sample] at h
  exact h

private theorem reindexProg_inr {D₁ D₂ R α : Type} (e : D₁ ≃ D₂) (q : D₁)
    (cont : R → ProbOracleComp (fun _ : D₁ => R) α) :
    reindexProg e (OracleComp.query (Sum.inr q) >>= cont) =
      ProbOracleComp.query (e q) >>= fun r => reindexProg e (cont r) := by
  have h := ProbOracleComp.simulate_bind
    (handler := fun q : D₁ => ProbOracleComp.query (spec := fun _ : D₂ => R) (e q))
    (program := (ProbOracleComp.query q : ProbOracleComp (fun _ : D₁ => R) R))
    (next := cont)
  rw [ProbOracleComp.simulate_query] at h
  exact h

/-- Reindexing external oracle queries along a domain equivalence preserves query bounds. -/
public theorem isQueryBounded_reindexProg {D₁ D₂ R α : Type} (e : D₁ ≃ D₂)
    {p : ProbOracleComp (fun _ : D₁ => R) α} {n : ℕ} (hp : p.IsQueryBounded n) :
    (reindexProg e p).IsQueryBounded n := by
  induction hp with
  | pure a m => exact .pure a m
  | liftBind q cont m _ ih =>
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      rw [reindexProg_inl]
      exact ((IsQueryBounded.sample (ProbComp.unifFin d)).bind ih).mono (by omega)
    | inr q =>
      simp only [Sum.elim_inr]
      rw [reindexProg_inr]
      exact ((IsQueryBounded.query (e q)).bind ih).mono (Nat.add_comm 1 m).le

/-- Running a reindexed program against `H'` agrees with running the original against `H' ∘ e`. -/
public theorem run_reindexProg {D₁ D₂ R α : Type} (e : D₁ ≃ D₂) (H' : D₂ → R)
    (p : ProbOracleComp (fun _ : D₁ => R) α) :
    (reindexProg e p).run (fun x => pure (H' x)) = p.run (fun q => pure (H' (e q))) := by
  induction p using OracleComp.induction with
  | pure a => rfl
  | query_bind q cont ih =>
    cases q with
    | inl d =>
      have hl := reindexProg_inl e d cont
      change ProbOracleComp.run
          (reindexProg e (OracleComp.query (Sum.inl d) >>= cont)) (fun x => pure (H' x)) =
        ProbOracleComp.run
          (OracleComp.query (Sum.inl d) >>= cont) (fun q => pure (H' (e q)))
      rw [hl, run_bind, run_sample, run_bind]
      exact congrArg (ProbComp.unifFin d >>= ·) (funext ih)
    | inr q =>
      have hl := reindexProg_inr e q cont
      change ProbOracleComp.run
          (reindexProg e (OracleComp.query (Sum.inr q) >>= cont)) (fun x => pure (H' x)) =
        ProbOracleComp.run
          (OracleComp.query (Sum.inr q) >>= cont) (fun q => pure (H' (e q)))
      rw [hl, run_bind, run_query, pure_bind, run_bind]
      change _ = (pure (H' (e q)) : ProbComp R) >>= fun r =>
        ProbOracleComp.run (cont r) (fun q => pure (H' (e q)))
      rw [pure_bind]
      exact ih (H' (e q))

/-- Evaluating a program against `O.toPMF` equals evaluating the reindexed program against the
transported bit-fixing oracle. -/
public theorem evalAgainstOracle_reindex {D₁ D₂ R : Type}
    [Fintype D₁] [DecidableEq D₁] [Fintype D₂] [DecidableEq D₂] [Fintype R] [Nonempty R]
    {P : ℕ} (e : D₁ ≃ D₂) (O : BitFixingOracle D₁ R P)
    (p : ProbOracleComp (fun _ : D₁ => R) Bool) :
    evalAgainstOracle O.toPMF p =
      evalAgainstOracle (mapBitFixingOracle e O).toPMF (reindexProg e p) := by
  rw [evalAgainstOracle, ← toPMF_map_comp_equiv e O, PMF.bind_map]
  exact congrArg ((mapBitFixingOracle e O).toPMF.bind ·)
    (funext fun H' => congrArg ProbComp.eval (run_reindexProg e H' p).symm)

end Cslib.Crypto.AIROM.SaltedRatchet
