/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.BitString.CoinFlips
public import CslibFrontier.Probability.MutualInformation.Measure
import CslibFrontier.Probability.Divergence.Decreasing
import CslibFrontier.Probability.Divergence.Mixture
import CslibFrontier.Probability.Divergence.Quantization
import CslibFrontier.Probability.MutualInformation.Projection
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Independence.ZeroOne

/-!
# Mutual information of decreasing observations

Condition on the unchanged variable first. Then each row of the resulting channel
can be compared with the marginal on the decreasing σ-algebras. This avoids
interchanging intersections and products of σ-algebras.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 83, (4.32).
-/

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal Topology

variable {X Y Z T : Type*} [m : MeasurableSpace X] [MeasurableSpace Y]
    [mz : MeasurableSpace Z] [mt : MeasurableSpace T]

private instance trimProbability (P : Measure X) [IsProbabilityMeasure P]
    {M : MeasurableSpace X} (h : M ≤ m) : IsProbabilityMeasure (P.trim h) :=
  ⟨by rw [trim_measurableSet_eq h MeasurableSet.univ, measure_univ]⟩

/-- Observing a statistic retains exactly the divergence on its generated σ-algebra. -/
private theorem klDiv_map_eq_trim (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : X → Z} (hf : Measurable f) :
    klDiv (P.map f) (Q.map f) = klDiv (P.trim hf.comap_le) (Q.trim hf.comap_le) := by
  refine le_antisymm ?_ ?_
  · have h : Measurable[mz.comap f] f := Measurable.of_comap_le le_rfl
    rw [← map_trim_comap (μ := P) hf, ← map_trim_comap (μ := Q) hf]
    exact klDiv_map_le _ _ h
  rw [@klDiv_eq_iSup_map_fin _ (mz.comap f) (P.trim hf.comap_le) (Q.trim hf.comap_le) _ _]
  refine iSup_le fun n => iSup_le fun g => iSup_le fun hg => ?_
  have : Nonempty (Fin n) := (Measure.nonempty_of_neZero P).map g
  obtain ⟨u, hu, rfl⟩ := hg.exists_eq_measurable_comp
  rw [trim_eq_map, trim_eq_map, Measure.map_map hg (measurable_id'' hf.comap_le),
    Measure.map_map hg (measurable_id'' hf.comap_le), Function.comp_id,
    ← Measure.map_map hu hf, ← Measure.map_map hu hf]
  exact klDiv_map_le _ _ hu

private lemma tendsto_trim_tail (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {F : ℕ → MeasurableSpace X} (h : Antitone F)
    (hm : ∀ k, F k ≤ m) {N : ℕ} (hk : klDiv (P.trim (hm N)) (Q.trim (hm N)) ≠ ⊤)
    {M : MeasurableSpace X} (hM : M ≤ m) (he : M = ⨅ n, F n) :
    Tendsto (fun n => klDiv (P.trim (hm n)) (Q.trim (hm n))) atTop
      (𝓝 (klDiv (P.trim hM) (Q.trim hM))) := by
  have ha : Antitone (fun n => F (n + N)) := fun _ _ hij => h (Nat.add_le_add_right hij N)
  have ht := (@antitone_and_tendsto_klDiv_trim_iInf X (F N) _ _ _ _ _ ha
    (fun n => h (Nat.le_add_left N n)) hk).2
  apply (tendsto_add_atTop_iff_nat N).mp
  rw [← h.iInf_nat_add N] at he
  subst M
  simpa only [trim_trim] using ht

variable (μ : Measure Y) [IsProbabilityMeasure μ] (κ : Kernel Y X) [IsMarkovKernel κ]

private theorem info_map [MeasurableSpace.CountableOrCountablyGenerated Y Z]
    {f : X → Z} (hf : Measurable f) :
    measureMutualInfo (μ ⊗ₘ κ.map f) =
      ∫⁻ y, klDiv ((κ y).map f) ((κ ∘ₘ μ).map f) ∂μ := by
  have : IsMarkovKernel (κ.map f) := Kernel.IsMarkovKernel.map _ hf
  simp only [measureMutualInfo_compProd_eq_lintegral, Measure.map_comp μ κ hf,
    Kernel.map_apply κ hf]

/-- Decreasing observations retain precisely the information in their common σ-algebra
when one observation has finite information. In (4.32) of [PolyanskiyWu2025], take
`κ` to be the law of the whole process given `Y`, `f n` to discard the first `n`
coordinates and `g` to generate the tail σ-algebra. A finite limit guarantees an
index `N` with finite information. -/
public theorem tendsto_measureMutualInfo_of_antitone
    [MeasurableSpace.CountableOrCountablyGenerated Y Z]
    [MeasurableSpace.CountableOrCountablyGenerated Y T]
    {f : ℕ → X → Z} {g : X → T} (hf : ∀ n, Measurable (f n))
    (h : Antitone fun n => mz.comap (f n)) (he : mt.comap g = ⨅ n, mz.comap (f n))
    {N : ℕ} (hN : measureMutualInfo (μ ⊗ₘ κ.map (f N)) ≠ ⊤) :
    Tendsto (fun n => measureMutualInfo (μ ⊗ₘ κ.map (f n))) atTop
      (𝓝 (measureMutualInfo (μ ⊗ₘ κ.map g))) := by
  have hg : Measurable g := Measurable.of_comap_le
    (he.le.trans ((iInf_le _ 0).trans (hf 0).comap_le))
  let F (n : ℕ) (y : Y) := klDiv ((κ y).map (f n)) ((κ ∘ₘ μ).map (f n))
  have hm (n) : Measurable (F n) := by
    have : IsMarkovKernel (κ.map (f n)) := Kernel.IsMarkovKernel.map _ (hf n)
    simpa only [F, Kernel.map_apply κ (hf n), Kernel.const_apply] using
      measurable_klDiv_kernel (κ.map (f n)) (Kernel.const Y ((κ ∘ₘ μ).map (f n)))
  rw [info_map μ κ (hf N)] at hN
  simp_rw [info_map μ κ hg, fun n => info_map μ κ (hf n)]
  apply (tendsto_add_atTop_iff_nat N).mp
  refine tendsto_lintegral_of_dominated_convergence (F N) (fun n => hm (n + N)) ?_ hN ?_
  · intro n
    refine ae_of_all _ fun y => ?_
    have hle := h (Nat.le_add_left N n)
    simp only [F, klDiv_map_eq_trim _ _ (hf _)]
    simpa only [trim_trim] using klDiv_trim_le (m := mz.comap (f N))
      ((κ y).trim (hf N).comap_le) ((κ ∘ₘ μ).trim (hf N).comap_le) hle
  filter_upwards [ae_lt_top (hm N) hN] with y hy
  apply (tendsto_add_atTop_iff_nat (f := fun n => F n y) N).mpr
  simp only [F, klDiv_map_eq_trim _ _ (hf _), klDiv_map_eq_trim _ _ hg] at hy ⊢
  exact tendsto_trim_tail (κ y) (κ ∘ₘ μ) h (fun n => (hf n).comap_le) hy.ne hg.comap_le he

-- The process formulation of (4.32). Disintegrate the given joint law, so
-- neither a conditional kernel nor a monotonicity certificate is an input.
private example [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace T]
    (P : Measure (Y × (ℕ → X))) [IsProbabilityMeasure P]
    {g : (ℕ → X) → T} :
    let f := fun (n : ℕ) (x : ℕ → X) (i : ℕ) => x (i + n)
    mt.comap g = (⨅ n, MeasurableSpace.pi.comap (f n)) →
    (∃ N, measureMutualInfo (P.map (Prod.map id (f N))) ≠ ⊤) →
    Tendsto (fun n => measureMutualInfo (P.map (Prod.map id (f n)))) atTop
      (𝓝 (measureMutualInfo (P.map (Prod.map id g)))) := by
  intro f he hfin
  obtain ⟨N, hN⟩ := hfin
  have hf (n) : Measurable (f n) := by unfold f; fun_prop
  have ha : Antitone fun n => MeasurableSpace.pi.comap (f n) := by
    intro i j hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    dsimp only
    rw [show f (i + k) = f k ∘ f i by
      ext x a
      exact congrArg x (by omega : a + (i + k) = a + k + i),
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hf k).comap_le
  have hmap (n) : P.fst ⊗ₘ P.condKernel.map (f n) = P.map (Prod.map id (f n)) := by
    rw [Measure.compProd_map (hf n), Measure.disintegrate]
  have hn : measureMutualInfo (P.fst ⊗ₘ P.condKernel.map (f N)) ≠ ⊤ := by
    rwa [hmap]
  have hg : Measurable g := Measurable.of_comap_le
    (he.le.trans ((iInf_le _ 0).trans (hf 0).comap_le))
  have ht := tendsto_measureMutualInfo_of_antitone P.fst P.condKernel hf ha he hn
  simpa only [Measure.compProd_map hg, hmap,
    Measure.disintegrate] using ht

open Cslib.BitString

local notation "Tape" => ℕ → Bool
local notation "dropBits" n:max => fun x : Tape => fun i : ℕ => x (i + n)

/-- In the fair-bit example after (4.32), every suffix shares infinite information
with the full tape. Every measurable tail observable shares zero information with it.
The latter assertion does not assume that a single standard Borel observable
generates the entire tail σ-algebra. -/
public theorem coinFlips_tail_information :
    (∀ n : ℕ, measureMutualInfo (coinFlips.map fun x => (x, (dropBits n) x)) = ⊤) ∧
    (∀ {U : Type*} [mu : MeasurableSpace U] (g : Tape → U),
      mu.comap g ≤ ⨅ n : ℕ, MeasurableSpace.pi.comap (dropBits n) →
      measureMutualInfo (coinFlips.map fun x => (x, g x)) = 0) := by
  constructor
  · intro n
    have hp := measurePreserving_coinFlips (f := fun i => i + n) (fun _ _ => Nat.add_right_cancel)
    have hm := measurable_id.prodMk hp.measurable
    have : IsProbabilityMeasure (coinFlips.map fun x => (id x, (dropBits n) x)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    have h := measureMutualInfo_map_le (coinFlips.map fun x => (id x, (dropBits n) x))
      hp.measurable measurable_id
    rw [Measure.map_map (hp.measurable.prodMap measurable_id) hm] at h
    change measureMutualInfo (coinFlips.map ((fun x => (id x, id x)) ∘ (dropBits n))) ≤ _ at h
    rw [← Measure.map_map (measurable_id.prodMk measurable_id) hp.measurable, hp.map_eq] at h
    have hd := measureMutualInfo_diagonal coinFlips fun s hs => by
      simp [prob_compl_eq_one_sub hs.measurableSet, hs.measure_zero]
    exact top_unique (hd.2.ge.trans h)
  intro U mu g hg
  let B (i : ℕ) := (inferInstance : MeasurableSpace Bool).comap (fun x : Tape => x i)
  have hB : ∀ i, B i ≤ MeasurableSpace.pi := fun i => (measurable_pi_apply i).comap_le
  have he : (⨅ n : ℕ, MeasurableSpace.pi.comap (dropBits n)) = limsup B atTop := by
    rw [limsup_eq_iInf_iSup_of_nat']
    apply iInf_congr
    intro n
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  rw [he] at hg
  have hi := indep_iSup_limsup (f := atTop) (p := BddAbove) (ns := Set.Iic)
    hB iIndepFun_coinFlips (fun _ ⟨b, hb⟩ => Filter.eventually_atTop.2
      ⟨b + 1, fun k hk h => Nat.not_le.mpr hk (hb h)⟩)
    (Monotone.directed_le fun _ _ h => Set.Iic_subset_Iic.mpr h)
    (fun _ => bddAbove_Iic) (fun n => ⟨n, Set.mem_Iic.mpr le_rfl⟩)
  have hind : IndepFun id g coinFlips := by
    rw [IndepFun_iff_Indep, MeasurableSpace.comap_id]
    exact indep_of_indep_of_le_right hi hg
  have hgm : Measurable g := Measurable.of_comap_le
    (hg.trans (limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall hB)))
  have : IsProbabilityMeasure (coinFlips.map fun x => (id x, g x)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMk hgm).aemeasurable).mpr inferInstance
  change measureMutualInfo (coinFlips.map fun x => (id x, g x)) = 0
  rw [measureMutualInfo_eq_zero_iff, Measure.fst_map_prodMk measurable_id hgm,
    Measure.snd_map_prodMk measurable_id hgm]
  exact hind.map_prod_eq_prod_map_map measurable_id.aemeasurable hgm.aemeasurable

/-- On the full bit tape the exact tail σ-algebra in (4.32) has no generator
taking values in a space with measurable equality, in particular no standard
Borel generator. Every eventual-equality class is a null tail event, yet a
single tail observable with measurable equality is almost surely constant. -/
public theorem coinFlips_comap_ne_tail [MeasurableEq T] (g : Tape → T) :
    mt.comap g ≠ ⨅ n : ℕ, MeasurableSpace.pi.comap (dropBits n) := by
  intro hg
  have hm : Measurable g := Measurable.of_comap_le (hg.le.trans
    ((iInf_le _ 0).trans (show Measurable (dropBits 0) by fun_prop).comap_le))
  have hp := measurable_id.prodMk hm
  have : IsProbabilityMeasure (coinFlips.map fun x => (id x, g x)) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have h := (measureMutualInfo_eq_zero_iff (coinFlips.map fun x => (id x, g x))).mp
    (coinFlips_tail_information.2 g hg.le)
  simp only [Measure.fst_map_prodMk measurable_id hm, Measure.snd_map_prodMk measurable_id hm,
    Measure.map_id] at h
  have he : ∀ᵐ z ∂coinFlips.prod (coinFlips.map g), (g ∘ Prod.fst) z = z.2 := by
    rw [← h, ae_map_iff hp.aemeasurable
      (measurableSet_eq_fun (hm.comp measurable_fst) measurable_snd)]
    exact ae_of_all _ fun _ => rfl
  obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod he).exists
  have hx' := ae_of_ae_map hm.aemeasurable hx
  let E := {y : Tape | ∃ n : ℕ, (dropBits n) y = (dropBits n) x}
  have hE : MeasurableSet[mt.comap g] E := by
    rw [hg, MeasurableSpace.measurableSet_iInf]
    intro k
    refine MeasurableSpace.measurableSet_comap.mpr
      ⟨{z | ∃ n : ℕ, (dropBits n) z = (dropBits n) ((dropBits k) x)}, ?_, ?_⟩
    · simp only [Set.ofPred_exists]
      exact MeasurableSet.iUnion fun n =>
        measurableSet_eq_fun (by fun_prop) measurable_const
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, funext_iff]
    constructor
    · rintro ⟨n, h⟩
      exact ⟨n + k, fun i => by simpa [Nat.add_assoc] using h i⟩
    · rintro ⟨n, h⟩
      exact ⟨n, fun i => by simpa [Nat.add_right_comm i k n] using h (i + k)⟩
  have hn : coinFlips E = 0 := by
    simp only [E, Set.ofPred_exists]
    refine measure_iUnion_null fun n => ?_
    have hd := measurePreserving_coinFlips (f := fun i => i + n) (fun _ _ => Nat.add_right_cancel)
    exact (hd.measure_preimage (measurableSet_singleton ((dropBits n) x)).nullMeasurableSet).trans
      (measure_singleton _)
  obtain ⟨A, _, hA⟩ := MeasurableSpace.measurableSet_comap.mp hE
  have ha : ∀ᵐ y ∂coinFlips, y ∉ E := by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hn
  obtain ⟨y, hy, hne⟩ := (hx'.and ha).exists
  change g x = g y at hy
  apply hne
  rw [← hA, Set.mem_preimage, ← hy, ← Set.mem_preimage, hA]
  exact ⟨0, rfl⟩

end Cslib.Probability
