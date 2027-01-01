/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.LazyCompose
import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.SpongeCollision
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Blind Keyed-Sponge PRF Indistinguishability Bound

This internal module proves the adaptive `q`-query PRF distinguishing bound between the keyed
sponge slice oracle `m ↦ fTag (absorbList fCh m.blocks)` (where `f : KmacInput Ch Block → Ch × Tag`
is uniform) and a single uniform random function `rf : KmacMsg Block L → Tag`:

```
Adv(fTag ∘ absorbList fCh, rf) ≤ (q * L + 1).choose 2 / |Ch|.
```

It combines `CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.LazyCompose` and
`CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.SpongeCollision` for all `q, L : ℕ` (including `q = 0`
and `L = 0`).
-/

namespace Cslib.Crypto.AIROM.SaltedKMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section SpongePRF

variable {Ch Block Tag : Type}

private theorem sum_map_mul_toReal {α β : Type} [Fintype α] [Fintype β]
    (μ : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b : β, ((μ.map f) b).toReal * g b = ∑ a : α, (μ a).toReal * g (f a) := by
  classical
  have hstep (b : β) : ((μ.map f) b).toReal * g b =
      ∑ a : α, (if b = f a then (μ a).toReal else 0) * g b := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ => by by_cases h : b = f a <;> simp [h, PMF.apply_ne_top],
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by by_cases h : b = f a <;> simp [h]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by
    rw [Finset.sum_eq_single (f a)]
    · simp
    · intro _ _ h; simp [h]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem sum_uniformOracle_kmacSplit
    [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    [Fintype Block] [DecidableEq Block]
    [Fintype Tag] [Nonempty Tag]
    (g : (Unit ⊕ (Ch × Block) → Ch) → (Ch → Tag) → ℝ) :
    ∑ f : KmacInput Ch Block → Ch × Tag,
      (uniformOracle (KmacInput Ch Block) (Ch × Tag) f).toReal *
        g (fun x => (f (Sum.inl x)).1) (fun s => (f (Sum.inr s)).2) =
      ∑ fCh : Unit ⊕ (Ch × Block) → Ch, (uniformOracle (Unit ⊕ (Ch × Block)) Ch fCh).toReal *
        ∑ fTag : Ch → Tag, (uniformOracle Ch Tag fTag).toReal * g fCh fTag := by
  classical
  let e : (KmacInput Ch Block → Ch × Tag) ≃
      ((Unit ⊕ (Ch × Block) → Ch) × (Ch → Tag)) × ((Unit ⊕ (Ch × Block) → Tag) × (Ch → Ch)) :=
    { toFun := fun f =>
        ((fun x => (f (.inl x)).1, fun s => (f (.inr s)).2),
         (fun x => (f (.inl x)).2, fun s => (f (.inr s)).1))
      invFun := fun ⟨⟨fCh, fTag⟩, ⟨g1, g2⟩⟩ q => match q with
        | .inl x => (fCh x, g1 x)
        | .inr s => (g2 s, fTag s)
      left_inv := fun f => funext fun q => by cases q <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hmap : (uniformOracle (KmacInput Ch Block) (Ch × Tag)).map
      (fun f => (fun x => (f (.inl x)).1, fun s => (f (.inr s)).2)) =
      (uniformOracle (Unit ⊕ (Ch × Block)) Ch).bind fun fCh =>
        (uniformOracle Ch Tag).map fun fTag => (fCh, fTag) := by
    change (uniformOracle (KmacInput Ch Block) (Ch × Tag)).map (Prod.fst ∘ e) = _
    rw [← PMF.map_comp, uniformOracle, Probability.PMF.uniformOfFintype_map_equiv,
      Probability.PMF.uniformOfFintype_prod_map_fst, ← Probability.PMF.uniformOfFintype_prod]
    rfl
  calc ∑ f, (uniformOracle (KmacInput Ch Block) (Ch × Tag) f).toReal *
          g (fun x => (f (.inl x)).1) (fun s => (f (.inr s)).2)
      = ∑ p, (((uniformOracle (KmacInput Ch Block) (Ch × Tag)).map
          (fun f => (fun x => (f (.inl x)).1, fun s => (f (.inr s)).2))) p).toReal *
          g p.1 p.2 := (sum_map_mul_toReal (uniformOracle (KmacInput Ch Block) (Ch × Tag))
            (fun f => (fun x => (f (.inl x)).1, fun s => (f (.inr s)).2))
            (Function.uncurry g)).symm
    _ = ∑ p, (((uniformOracle (Unit ⊕ (Ch × Block)) Ch).bind fun fCh =>
          (uniformOracle Ch Tag).map fun fTag => (fCh, fTag)) p).toReal * g p.1 p.2 := by rw [hmap]
    _ = ∑ fCh, (uniformOracle (Unit ⊕ (Ch × Block)) Ch fCh).toReal *
          ∑ fTag, (uniformOracle Ch Tag fTag).toReal * g fCh fTag := by
        simp_rw [Probability.PMF.bind_apply_toReal, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun fCh _ => ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
        exact congrArg (_ * ·) (sum_map_mul_toReal (uniformOracle Ch Tag)
          (fun fTag => (fCh, fTag)) (Function.uncurry g))

/-- **Blind Keyed-Sponge PRF Indistinguishability Bound.** Any `q`-query Boolean oracle program
distinguishes the uniform keyed-sponge slice oracle `m ↦ fTag (absorbList fCh m.blocks)` from a
single uniform random function `rf : KmacMsg Block L → Tag` with advantage at most
`(q * L + 1).choose 2 / |Ch|`, valid for all `q, L : ℕ` (including `q = 0` and `L = 0`). -/
public theorem advantage_kmacBlind_le
    [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    [Fintype Block] [DecidableEq Block]
    [Fintype Tag] [Nonempty Tag]
    {L q : ℕ} (P : ProbOracleComp (fun _ : KmacMsg Block L => Tag) Bool)
    (hP : P.IsQueryBounded q) :
    |(∑ f : KmacInput Ch Block → Ch × Tag,
        (uniformOracle (KmacInput Ch Block) (Ch × Tag) f).toReal *
          Pr[P.run fun m => pure
            (f (Sum.inr (absorbList (fun x => (f (Sum.inl x)).1) m.blocks))).2]) -
      ∑ rf : KmacMsg Block L → Tag,
        (uniformOracle (KmacMsg Block L) Tag rf).toReal *
          Pr[P.run fun m => pure (rf m)]| ≤
      (((q * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card Ch : ℝ) := by
  classical
  let sFun (fCh : Unit ⊕ (Ch × Block) → Ch) :=
    ∑ fTag : Ch → Tag, (uniformOracle Ch Tag fTag).toReal *
      Pr[P.run fun m => pure (fTag (absorbList fCh m.blocks))]
  let sRf := ∑ rf : KmacMsg Block L → Tag,
    (uniformOracle (KmacMsg Block L) Tag rf).toReal * Pr[P.run fun m => pure (rf m)]
  rw [sum_uniformOracle_kmacSplit (g := fun fCh fTag =>
    Pr[P.run fun m => pure (fTag (absorbList fCh m.blocks))]),
    show (∑ fCh, (uniformOracle (Unit ⊕ (Ch × Block)) Ch fCh).toReal * sFun fCh) - sRf =
      ∑ fCh, (uniformOracle (Unit ⊕ (Ch × Block)) Ch fCh).toReal * (sFun fCh - sRf) by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle _ _), one_mul]]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ fCh, |(uniformOracle _ _ fCh).toReal * (sFun fCh - sRf)|
      ≤ ∑ fCh, (uniformOracle _ _ fCh).toReal *
          (((runWith lazyIdH P []).map fun z =>
            decide (¬ (z.2.map fun p => absorbList fCh p.1.blocks).Nodup)) true).toReal :=
        Finset.sum_le_sum fun fCh _ => by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          simpa only [Game.coe_advantage, Game.coe_succProbability, sFun, sRf,
            Probability.PMF.bind_apply_toReal, Function.comp_def] using
            advantage_compose_det_le P (fun m => absorbList fCh m.blocks)
    _ = (((runWith lazyIdH P []).bind fun z =>
          (uniformOracle (Unit ⊕ (Ch × Block)) Ch).bind fun fCh =>
            PMF.pure (decide (¬ ((z.2.map fun p => p.1.blocks).map (absorbList fCh)).Nodup)))
          true).toReal := by
        have hswap := PMF.bind_comm (uniformOracle (Unit ⊕ (Ch × Block)) Ch)
          (runWith lazyIdH P []) (fun fCh z =>
            PMF.pure (decide (¬ (z.2.map fun p => absorbList fCh p.1.blocks).Nodup)))
        rw [show ∑ fCh, (uniformOracle (Unit ⊕ (Ch × Block)) Ch fCh).toReal *
              (((runWith lazyIdH P []).map fun z =>
                decide (¬ (z.2.map fun p => absorbList fCh p.1.blocks).Nodup)) true).toReal =
            (((uniformOracle (Unit ⊕ (Ch × Block)) Ch).bind fun fCh =>
              (runWith lazyIdH P []).bind fun z =>
                PMF.pure (decide (¬ (z.2.map fun p => absorbList fCh p.1.blocks).Nodup)))
              true).toReal by rw [Probability.PMF.bind_apply_toReal]; rfl]
        simp_rw [List.map_map, Function.comp_def]
        exact congrArg (fun μ => (μ true).toReal) hswap
    _ ≤ (((q * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card Ch : ℝ) := by
        have htop : ((((q * L + 1).choose 2 : ℕ) : ℝ≥0∞) / (Fintype.card Ch : ℝ≥0∞)) ≠ ⊤ :=
          ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        rw [← ENNReal.toReal_natCast, ← ENNReal.toReal_natCast, ← ENNReal.toReal_div]
        refine ENNReal.toReal_mono htop (Probability.PMF.bind_apply_le_on_support _ fun z hz => ?_)
        obtain ⟨⟨_, _, _⟩, hfl, hmap⟩ := (PMF.mem_support_map_iff _ _ _).mp
          ((runWith_withLatch_map_fst lazyIdH (detCollBad (id : KmacMsg Block L → _))
            P [] false).symm ▸ hz)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmap
        have hnd : (z.2.map fun p => p.1.blocks).Nodup := by
          rw [show (z.2.map fun p => p.1.blocks) = (z.2.map Prod.fst).map KmacMsg.blocks by
            simp [List.map_map, Function.comp_def]]
          exact (inv_lazyIdH_latch (id : KmacMsg Block L → _) P hfl).1.map KmacMsg.blocks_injective
        have hof := ENNReal.ofReal_le_ofReal (prob_absorb_not_nodup_le (Ch := Ch)
          (z.2.map fun p => p.1.blocks) hnd (by simpa using length_runWith_lazyIdH_le hP [] hz)
          fun _ hbs => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hbs; exact p.1.blocks_length_le)
        rwa [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
          ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos (α := Ch)),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at hof

end SpongePRF

end Cslib.Crypto.AIROM.SaltedKMAC
