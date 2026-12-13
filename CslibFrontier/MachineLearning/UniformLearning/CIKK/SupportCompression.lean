/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.CountingBound
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.MachineLearning.UniformLearning.CIKK.Circuit
public import CslibFrontier.MachineLearning.UniformLearning.CIKK.PPoly
import CslibFrontier.Computability.Circuit.Boolean.BinaryCost
import CslibFrontier.Computability.Circuit.Boolean.Combinators
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Computability.Circuit.Support
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Data.Finset.Density
import Mathlib.Data.Fintype.BigOperators

/-!
# Support Compression and Influence-Based Lifting for Circuit Learners

This module proves that every Boolean function of De Morgan circuit complexity at most `s` depends
on at most `s + 1` input coordinates
(`Cslib.MachineLearning.UniformLearning.exists_dependsOn_card_le_of_mem_computableFunctions`),
constructs deterministic heavy-influence coordinate detection samples
(`Cslib.MachineLearning.UniformLearning.exists_heavy_influence_samples`), and builds a
non-adaptive support-compressed wrapper around `cikkLearner` that hashes active high-influence
coordinates into `m₀ = O(s ^ 2)` buckets
(`Cslib.MachineLearning.UniformLearning.cikkCompressedBase`).

The influence-based support-compression and bucket-hashing construction here is original to this
library, built atop the library's `cikkLearner` steps after
[Carmosino, Impagliazzo, Kabanets and Kolokolova, Theorem 5.1, p. 10:19]
[CarmosinoImpagliazzoKabanetsKolokolova2016] and the non-adaptive circuit model
`QueryLearner.HasCircuit` after [Chen et al., Definition 3, p. 12]
[ChenHiraharaOliveiraPichRajgopalSanthanam2020].

Model boundaries and open gaps:
* **Non-uniform detector `xs`.** `exists_heavy_influence_samples` proves the existence of a
  deterministic sample family `xs` by the probabilistic method; `cikkCompressedBase` takes `xs` as
  a fixed parameter rather than sampling it uniformly.
* **Noncomputable learner and per-seed evaluation circuit.** `cikkCompressedBase` is noncomputable;
  `hasCircuit_cikkCompressedBase` produces a per-seed De Morgan evaluation circuit with no depth
  or uniform running-time (`IsOraclePPTOn`) certification (open on
  [#798](https://github.com/cslib-community/cslib-frontier/issues/798) and
  [#4634](https://github.com/cslib-community/cslib-frontier/issues/4634)).
* **Constant confidence on a single slice.** `learns_cikkCompressedBase` gives error `ε / 2` and
  failure at most `3 / 4` (success probability at least `1 / 4`) on a single input length `n` from
  a single dense hard slice `D` on `ℓ` bits; confidence boosting and asymptotic natural-property
  corollaries stay open on
  [#798](https://github.com/cslib-community/cslib-frontier/issues/798) and
  [#4635](https://github.com/cslib-community/cslib-frontier/issues/4635).

## Main definitions

* `Cslib.MachineLearning.UniformLearning.CikkCompressedSeed`: seed record for
  `cikkCompressedBase`, bundling the bucket hash, padding bits, and inner `cikkLearner` seed.
* `Cslib.MachineLearning.UniformLearning.cikkCompressedBase`: single-run non-adaptive
  support-compressed CIKK learner.
* `Cslib.MachineLearning.UniformLearning.cikkCompressedSeed`: seed distribution for
  `cikkCompressedBase`.

## Main results

* `Cslib.MachineLearning.UniformLearning.exists_dependsOn_card_le_of_mem_computableFunctions`:
  every function of De Morgan circuit complexity `≤ s` depends on at most `s + 1` variables.
* `Cslib.MachineLearning.UniformLearning.exists_heavy_influence_samples`: deterministic
  sample set detecting all coordinates of influence `≥ τ` across bounded-size circuits.
* `Cslib.MachineLearning.UniformLearning.hasCircuit_cikkCompressedBase`: non-adaptive
  circuit bound for `cikkCompressedBase`.
* `Cslib.MachineLearning.UniformLearning.learns_cikkCompressedBase`: constant-confidence
  (`1 / 4`) learning guarantee for `cikkCompressedBase`.

## References

* [M. L. Carmosino, R. Impagliazzo, V. Kabanets and A. Kolokolova,
  *Learning Algorithms from Natural Proofs*][CarmosinoImpagliazzoKabanetsKolokolova2016]
* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal and R. Santhanam,
  *Beyond Natural Proofs: Hardness Magnification and Locality*]
  [ChenHiraharaOliveiraPichRajgopalSanthanam2020]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MachineLearning.UniformLearning
open Cslib.Probability Finset
open scoped BigOperators

/-! ### Coordinate support bound for De Morgan circuits -/

/-- Every `n`-bit Boolean function of De Morgan circuit complexity `≤ s` depends on at most
`s + 1` input coordinates. -/
theorem exists_dependsOn_card_le_of_mem_computableFunctions {n s : ℕ} {f : BooleanFunction n}
    (hf : f ∈ Boolean.computableFunctions n s) :
    ∃ S : Finset (Fin n), #S ≤ s + 1 ∧ DependsOn f (S : Set (Fin n)) := by
  obtain ⟨c, hc_comp, hc_size⟩ := Boolean.mem_computableFunctions.1 hf
  refine ⟨c.inputSupport, ?_, fun x y hxy => congrFun (hc_comp.dependsOn hxy) 0⟩
  have h1 := c.card_inputSupport_le_cost_binaryCost
  have h2 := c.program.cost_binaryCost_le
  have h3 : c.size = _ := rfl
  omega

/-! ### Hybrid influence bound, collision probability, and heavy-influence detection -/

private theorem uniformError_eq_card_div {n : ℕ} (f g : BooleanFunction n) :
    uniformError f g = (#{x : BitString n | f x ≠ g x} : ℝ) / (Fintype.card (BitString n) : ℝ) := by
  rw [uniformError, hammingDist_comm, hammingDist, BitString.card, Fintype.card_fin]
  push_cast
  rfl

private theorem uniformError_eq_expect {n : ℕ} (f g : BooleanFunction n) :
    uniformError f g = 𝔼 x, (if f x ≠ g x then 1 else 0 : ℝ) := by
  rw [Fintype.expect_boole, Finset.nnratCast_dens, uniformError_eq_card_div]

private theorem uniformError_tri {n : ℕ} (f g h : BooleanFunction n) :
    uniformError f h ≤ uniformError f g + uniformError g h := by
  simp only [uniformError, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Nat.cast_add, Nat.cast_le, add_comm]
  exact hammingDist_triangle h g f

private def restrictCoords {n : ℕ} (f : BooleanFunction n) (T : Finset (Fin n))
    (r : BitString n) : BooleanFunction n :=
  fun x => f fun i => if i ∈ T then x i else r i

private theorem expect_uniformError_restrictCoords_le {n : ℕ} (f : BooleanFunction n)
    (S T : Finset (Fin n)) (hdep : DependsOn f (S : Set (Fin n))) :
    (∑ r : BitString n, uniformError f (restrictCoords f T r)) /
      (Fintype.card (BitString n) : ℝ) ≤
      ∑ i ∈ S \ T, BitString.influence i (fun x => BitString.signVal (f x)) := by
  classical
  rw [← Fintype.expect_eq_sum_div_card]
  generalize hU : S \ T = U
  induction U using Finset.induction_on generalizing T with
  | empty =>
    have hsame (r : BitString n) : restrictCoords f T r = f :=
      funext fun x => hdep fun i hi => by simp [Finset.sdiff_eq_empty_iff_subset.1 hU hi]
    simp [hsame, uniformError_self]
  | @insert i U hi ih =>
    let T' := insert i T
    have hiT : i ∉ T := (Finset.mem_sdiff.1 (hU.symm ▸ Finset.mem_insert_self i U)).2
    have hT' : S \ T' = U := by
      rw [show T' = insert i T from rfl, Finset.sdiff_insert, hU, Finset.erase_insert hi]
    let mix (r x : BitString n) : BitString n := fun j => if j ∈ T' then x j else r j
    let swapFun (p : BitString n × BitString n) := (mix p.1 p.2, mix p.2 p.1)
    have hswap : Function.Involutive swapFun := fun ⟨r, x⟩ =>
      Prod.ext (funext fun j => by by_cases hj : j ∈ T' <;> simp [swapFun, mix, hj])
        (funext fun j => by by_cases hj : j ∈ T' <;> simp [swapFun, mix, hj])
    let disagreement (p : BitString n × BitString n) : ℝ :=
      if restrictCoords f T' p.1 p.2 ≠ restrictCoords f T p.1 p.2 then 1 else 0
    let sensitive (y : BitString n) : ℝ :=
      if BitString.derivative i (fun x => BitString.signVal (f x)) y ≠ 0 then 1 else 0
    have hpoint (p : BitString n × BitString n) : disagreement p ≤ sensitive (swapFun p).1 := by
      obtain ⟨r, x⟩ := p
      dsimp only [disagreement, sensitive, swapFun]
      split_ifs with hne hs
      · exact le_rfl
      · exfalso
        refine hs ((BitString.derivative_signVal_ne_zero_iff f i (mix r x)).2 ?_)
        have hbit : x i ≠ r i := fun heq => hne <| congrArg f <| funext fun j => by
          by_cases hj : j = i
          · subst hj
            simp [T', hiT, heq]
          · simp [T', hj]
        have hflip : Function.update (mix r x) i (!(mix r x i)) =
            fun j => if j ∈ T then x j else r j := funext fun j => by
          by_cases hj : j = i
          · subst hj
            simp only [Function.update_self, mix, T', Finset.mem_insert_self, ite_true, hiT,
              ite_false]
            cases hx : x j <;> cases hr : r j <;> simp_all
          · simp [mix, T', hj]
        exact hflip.symm ▸ hne.symm
      · norm_num
      · exact le_rfl
    have hstep :
        (𝔼 r, uniformError (restrictCoords f T' r) (restrictCoords f T r)) ≤
          BitString.influence i (fun x => BitString.signVal (f x)) := by
      simp_rw [uniformError_eq_expect]
      change (𝔼 r, 𝔼 x, disagreement (r, x)) ≤ _
      rw [← Fintype.expect_prod_type disagreement, BitString.influence_signVal_eq_dens,
        ← Fintype.expect_boole]
      calc (𝔼 p, disagreement p)
          ≤ 𝔼 p, sensitive (swapFun p).1 := Finset.expect_le_expect fun p _ => hpoint p
        _ = 𝔼 p : BitString n × BitString n, sensitive p.1 :=
            Fintype.expect_equiv hswap.toPerm _ _ fun _ => rfl
        _ = 𝔼 y, sensitive y := Fintype.expect_comp_fst sensitive
    calc (𝔼 r, uniformError f (restrictCoords f T r))
        ≤ 𝔼 r, (uniformError (restrictCoords f T' r) (restrictCoords f T r) +
            uniformError f (restrictCoords f T' r)) :=
          Finset.expect_le_expect fun r _ => (uniformError_tri f _ _).trans_eq (add_comm _ _)
      _ = (𝔼 r, uniformError (restrictCoords f T' r) (restrictCoords f T r)) +
            𝔼 r, uniformError f (restrictCoords f T' r) := Finset.expect_add_distrib _ _ _
      _ ≤ BitString.influence i (fun x => BitString.signVal (f x)) +
            ∑ j ∈ U, BitString.influence j (fun x => BitString.signVal (f x)) :=
          add_le_add hstep (ih T' hT')
      _ = ∑ j ∈ insert i U, BitString.influence j (fun x => BitString.signVal (f x)) := by
          rw [Finset.sum_insert hi]

private theorem card_not_injOn_le {n m₀ J : ℕ} (S : Finset (Fin n)) (hSJ : #S ≤ J) :
    (#{h : Fin n → Fin m₀ | ¬Set.InjOn h (S : Set (Fin n))} : ℝ) * (m₀ : ℝ) ≤
      (J : ℝ) ^ 2 * (Fintype.card (Fin n → Fin m₀) : ℝ) := by
  classical
  let pairs : Finset (Fin n × Fin n) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
  have hsub : (Finset.univ.filter fun h : Fin n → Fin m₀ => ¬Set.InjOn h (S : Set (Fin n))) ⊆
      pairs.biUnion fun p => Finset.univ.filter fun h : Fin n → Fin m₀ => h p.1 = h p.2 := by
    intro h hh
    have hnot := (Finset.mem_filter.1 hh).2
    simp only [Set.InjOn, Finset.mem_coe, not_forall, exists_prop] at hnot
    obtain ⟨u, hu, v, hv, heq, hne⟩ := hnot
    exact Finset.mem_biUnion.2 ⟨(u, v),
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, hne⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩⟩
  have hpair_card : ∀ p ∈ pairs,
      #{h : Fin n → Fin m₀ | h p.1 = h p.2} * m₀ = Fintype.card (Fin n → Fin m₀) := by
    intro ⟨u, v⟩ hp
    have huv : u ≠ v := (Finset.mem_filter.1 hp).2
    let e : {h : Fin n → Fin m₀ // h u = h v} × Fin m₀ ≃ (Fin n → Fin m₀) :=
      { toFun := fun ⟨⟨h, _⟩, y⟩ => Function.update h v y
        invFun := fun g => (⟨Function.update g v (g u), by simp [huv]⟩, g v)
        left_inv := fun ⟨⟨h, hh⟩, y⟩ =>
          Prod.ext (Subtype.ext (by simp [Function.update_of_ne huv, hh])) (by simp)
        right_inv := fun g => by simp }
    calc #{h : Fin n → Fin m₀ | h u = h v} * m₀
        = Fintype.card ({h : Fin n → Fin m₀ // h u = h v} × Fin m₀) := by
          rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fin]
      _ = Fintype.card (Fin n → Fin m₀) := Fintype.card_congr e
  have hnat : #{h : Fin n → Fin m₀ | ¬Set.InjOn h (S : Set (Fin n))} * m₀ ≤
      J ^ 2 * Fintype.card (Fin n → Fin m₀) :=
    calc #{h : Fin n → Fin m₀ | ¬Set.InjOn h (S : Set (Fin n))} * m₀
        ≤ (∑ p ∈ pairs, #{h : Fin n → Fin m₀ | h p.1 = h p.2}) * m₀ :=
          Nat.mul_le_mul_right m₀ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ p ∈ pairs, #{h : Fin n → Fin m₀ | h p.1 = h p.2} * m₀ := Finset.sum_mul _ _ _
      _ = #pairs * Fintype.card (Fin n → Fin m₀) := by
          rw [Finset.sum_congr rfl hpair_card, Finset.sum_const, smul_eq_mul]
      _ ≤ J ^ 2 * Fintype.card (Fin n → Fin m₀) := by
          refine Nat.mul_le_mul_right _ ?_
          calc #pairs ≤ #(S ×ˢ S) := Finset.card_filter_le _ _
            _ = #S * #S := Finset.card_product _ _
            _ ≤ J * J := Nat.mul_le_mul hSJ hSJ
            _ = J ^ 2 := (sq J).symm
  exact_mod_cast hnat

/-- Existence of a deterministic influence-estimation sample set `xs : Fin M → BitString n`
catching every coordinate with influence `≥ τ` for every `f ∈ Boolean.computableFunctions n s`. -/
theorem exists_heavy_influence_samples (n s : ℕ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    let M := ⌈((computableFunctionsLogBound n s : ℝ) + (n : ℝ) + 2) / τ⌉₊
    ∃ xs : Fin M → BitString n,
      ∀ f ∈ Boolean.computableFunctions n s, ∀ i : Fin n,
        τ ≤ BitString.influence i (fun x => BitString.signVal (f x)) →
          ∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t) := by
  classical
  intro M
  let C := Boolean.computableFunctions n s
  have hfin : C.Finite := Set.toFinite C
  let heavy : Finset (BooleanFunction n × Fin n) :=
    (hfin.toFinset ×ˢ Finset.univ).filter fun fi =>
      τ ≤ BitString.influence fi.2 (fun x => BitString.signVal (fi.1 x))
  let BadFi (fi : BooleanFunction n × Fin n) : Finset (Fin M → BitString n) :=
    Finset.univ.filter fun xs =>
      ∀ t : Fin M, fi.1 (Function.update (xs t) fi.2 (!(xs t fi.2))) = fi.1 (xs t)
  let Bad : Finset (Fin M → BitString n) := heavy.biUnion BadFi
  have hBad_lt : (#Bad : ℝ) < (Fintype.card (Fin M → BitString n) : ℝ) := by
    have hcardM : (0 : ℝ) < Fintype.card (Fin M → BitString n) := Nat.cast_pos.2 Fintype.card_pos
    have hexp : (1 - τ) ^ M ≤
        Real.exp (-((computableFunctionsLogBound n s : ℝ) + (n : ℝ) + 2)) :=
      Real.one_sub_pow_le_exp hτ1 (by
        have := (div_le_iff₀ hτ0).1 (Nat.le_ceil
          (((computableFunctionsLogBound n s : ℝ) + (n : ℝ) + 2) / τ))
        linarith)
    have hterm : ∀ fi ∈ heavy,
        (#(BadFi fi) : ℝ) / (Fintype.card (Fin M → BitString n) : ℝ) ≤ (1 - τ) ^ M := by
      intro ⟨f, i⟩ hfi
      have hinf : τ ≤ BitString.influence i (fun x => BitString.signVal (f x)) :=
        (Finset.mem_filter.1 hfi).2
      have hnum : #(BadFi (f, i)) =
          (#{x : BitString n | f (Function.update x i (!x i)) = f x}) ^ M := by
        rw [← Fintype.card_subtype,
          Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun _ (x : BitString n) =>
            f (Function.update x i (!x i)) = f x)),
          Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype]
      have hcard_eq : (#(BadFi (f, i)) : ℝ) / (Fintype.card (Fin M → BitString n) : ℝ) =
          (1 - BitString.influence i (fun x => BitString.signVal (f x))) ^ M := by
        rw [hnum, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, ← div_pow]
        congr 1
        have hsplit : (#{x : BitString n | f (Function.update x i (!x i)) = f x} : ℝ) +
            (#{x : BitString n | f (Function.update x i (!x i)) ≠ f x} : ℝ) =
            (Fintype.card (BitString n) : ℝ) := by
          exact_mod_cast Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (fun x : BitString n => f (Function.update x i (!x i)) = f x)
        have hinf_eq : BitString.influence i (fun x => BitString.signVal (f x)) =
            (#{x : BitString n | f (Function.update x i (!x i)) ≠ f x} : ℝ) /
              (Fintype.card (BitString n) : ℝ) := by
          rw [BitString.influence_signVal_eq_dens, Finset.nnratCast_dens]
          congr 3
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            BitString.derivative_signVal_ne_zero_iff]
        have hpos : (0 : ℝ) < Fintype.card (BitString n) := Nat.cast_pos.2 Fintype.card_pos
        rw [hinf_eq, eq_sub_iff_add_eq, ← add_div, hsplit, div_self hpos.ne']
      rw [hcard_eq]
      exact pow_le_pow_left₀ (by linarith [BitString.influence_signVal_le_one f i]) (by linarith) M
    have hcard_heavy : (#heavy : ℝ) ≤ (2 : ℝ) ^ (computableFunctionsLogBound n s + n) := by
      have hnat : #heavy ≤ 2 ^ (computableFunctionsLogBound n s + n) :=
        calc #heavy ≤ #(hfin.toFinset ×ˢ (Finset.univ : Finset (Fin n))) :=
              Finset.card_filter_le _ _
          _ = C.ncard * n := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
              ← Set.ncard_eq_toFinset_card C hfin]
          _ ≤ 2 ^ computableFunctionsLogBound n s * 2 ^ n :=
              Nat.mul_le_mul (card_computableFunctions_le_two_pow n s) (Nat.lt_two_pow_self).le
          _ = 2 ^ (computableFunctionsLogBound n s + n) := (pow_add _ _ _).symm
      exact_mod_cast hnat
    refine (div_lt_one hcardM).1 ?_
    calc (#Bad : ℝ) / (Fintype.card (Fin M → BitString n) : ℝ)
        ≤ (∑ fi ∈ heavy, (#(BadFi fi) : ℝ)) / (Fintype.card (Fin M → BitString n) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_biUnion_le) hcardM.le
      _ = ∑ fi ∈ heavy, (#(BadFi fi) : ℝ) / (Fintype.card (Fin M → BitString n) : ℝ) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ _fi ∈ heavy, (1 - τ) ^ M := Finset.sum_le_sum hterm
      _ = (#heavy : ℝ) * (1 - τ) ^ M := by simp
      _ ≤ (2 : ℝ) ^ (computableFunctionsLogBound n s + n) *
            Real.exp (-((computableFunctionsLogBound n s : ℝ) + (n : ℝ) + 2)) :=
          mul_le_mul hcard_heavy hexp (pow_nonneg (by linarith) M) (by positivity)
      _ ≤ Real.exp ((computableFunctionsLogBound n s : ℝ) + (n : ℝ)) *
            Real.exp (-((computableFunctionsLogBound n s : ℝ) + (n : ℝ) + 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          calc (2 : ℝ) ^ (computableFunctionsLogBound n s + n)
              ≤ (Real.exp 1) ^ (computableFunctionsLogBound n s + n) :=
                pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
            _ = Real.exp ((computableFunctionsLogBound n s : ℝ) + (n : ℝ)) := by
                rw [← Real.exp_natCast_mul, mul_one, Nat.cast_add]
      _ = Real.exp (-2) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ < Real.exp 0 := Real.exp_lt_exp.2 (by norm_num)
      _ = 1 := Real.exp_zero
  obtain ⟨xs, hxs⟩ : ∃ xs : Fin M → BitString n, xs ∉ Bad := by
    by_contra hall
    push Not at hall
    rw [Finset.eq_univ_iff_forall.2 hall, Finset.card_univ] at hBad_lt
    exact lt_irrefl _ hBad_lt
  refine ⟨xs, fun f hf i hinf => ?_⟩
  by_contra hall
  push Not at hall
  exact hxs (Finset.mem_biUnion.2 ⟨(f, i),
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hfin.mem_toFinset.2 hf, Finset.mem_univ i⟩, hinf⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hall⟩⟩)

/-! ### Bucket lifting map and compressed CIKK base learner -/

/-- Bucket lifting map: maps `x : BitString n` to `BitString m₀` by routing each active coordinate
`i` (`inT i = true`) to bucket `h i`, filling empty buckets with `r b`. -/
private def liftInput {n m₀ : ℕ} (h : Fin n → Fin m₀) (inT : BitString n) (r : BitString m₀)
    (x : BitString n) : BitString m₀ :=
  fun b =>
    if ∃ i : Fin n, h i = b ∧ inT i = true then
      decide (∃ i : Fin n, h i = b ∧ inT i = true ∧ x i = true)
    else
      r b

/-- Exact error decomposition for `liftInput`: if `f` depends on `S`, `h` is injective on `S`, and
`inT` is supported inside `S`, then `𝔼 r, uniformError f (g ∘ liftInput h inT r) ≤
uniformError (fun y => f (y ∘ h)) g + ∑ i ∈ S \ T, influence i f`. -/
private theorem expect_uniformError_liftInput_le {n m₀ : ℕ} (f : BooleanFunction n)
    (g : BooleanFunction m₀) (S : Finset (Fin n)) (hdep : DependsOn f (S : Set (Fin n)))
    (h : Fin n → Fin m₀) (hinj : Set.InjOn h (S : Set (Fin n))) (inT : BitString n)
    (hTsub : ∀ i, inT i = true → i ∈ S) :
    let T : Finset (Fin n) := Finset.univ.filter fun i => inT i = true
    (∑ r : BitString m₀, uniformError f (fun x => g (liftInput h inT r x))) /
      (Fintype.card (BitString m₀) : ℝ) ≤
      uniformError (fun y => f (y ∘ h)) g +
        ∑ i ∈ S \ T, BitString.influence i (fun x => BitString.signVal (f x)) := by
  classical
  intro T
  rw [← Fintype.expect_eq_sum_div_card]
  have hlift (r : BitString m₀) (x : BitString n) (i : Fin n) (hi : i ∈ S) :
      liftInput h inT r x (h i) = if i ∈ T then x i else r (h i) := by
    unfold liftInput
    by_cases hiT : i ∈ T
    · have hinTi : inT i = true := (Finset.mem_filter.1 hiT).2
      have hex : ∃ j : Fin n, h j = h i ∧ inT j = true := ⟨i, rfl, hinTi⟩
      simp only [hiT, hex, ite_true]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      exact ⟨fun ⟨j, hjh, hjT, hjx⟩ => hinj (hTsub j hjT) hi hjh ▸ hjx,
        fun hx => ⟨i, rfl, hinTi, hx⟩⟩
    · have hno : ¬∃ j : Fin n, h j = h i ∧ inT j = true := fun ⟨j, hjh, hjT⟩ =>
        hiT (Finset.mem_filter.2 ⟨Finset.mem_univ _, hinj (hTsub j hjT) hi hjh ▸ hjT⟩)
      simp only [hiT, hno, ite_false]
  let fh : BooleanFunction m₀ := fun y => f (y ∘ h)
  have hcomp (r : BitString m₀) : fh ∘ liftInput h inT r = restrictCoords f T (r ∘ h) :=
    funext fun x => hdep fun i hi => hlift r x i hi
  have hpush_g :
      (𝔼 r, uniformError (fh ∘ liftInput h inT r) (g ∘ liftInput h inT r)) =
        uniformError fh g := by
    let readback (r : BitString m₀) (x : BitString n) : BitString n :=
      fun i => if i ∈ T then r (h i) else x i
    let swapFun (p : BitString m₀ × BitString n) := (liftInput h inT p.1 p.2, readback p.1 p.2)
    have hswap : Function.Involutive swapFun := fun ⟨r, x⟩ =>
      Prod.ext (funext fun b => by
        by_cases hb : ∃ i : Fin n, h i = b ∧ inT i = true
        · obtain ⟨i, rfl, hi⟩ := hb
          have hiT : i ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
          simp only [swapFun, hlift _ _ i (hTsub i hi), hiT, ite_true, readback]
        · simp only [swapFun, liftInput, hb, ite_false])
      (funext fun i => by
        by_cases hiT : i ∈ T
        · simp only [swapFun, readback, hiT, ite_true,
            hlift r x i (hTsub i (Finset.mem_filter.1 hiT).2)]
        · simp only [swapFun, readback, hiT, ite_false])
    let error (y : BitString m₀) : ℝ := if fh y ≠ g y then 1 else 0
    simp_rw [uniformError_eq_expect]
    change (𝔼 r, 𝔼 x, error (swapFun (r, x)).1) = 𝔼 y, error y
    rw [← Fintype.expect_prod_type (fun p => error (swapFun p).1)]
    exact (Fintype.expect_equiv hswap.toPerm _ _ fun _ => rfl).trans
      (Fintype.expect_comp_fst error)
  have hpush_r :
      (𝔼 r : BitString m₀, uniformError f (restrictCoords f T (r ∘ h))) =
        𝔼 r' : BitString n, uniformError f (restrictCoords f T r') := by
    let error (u : S → Bool) : ℝ :=
      uniformError f (restrictCoords f T fun i => if hi : i ∈ S then u ⟨i, hi⟩ else false)
    have hrestrict (r : BitString n) :
        uniformError f (restrictCoords f T r) = error (fun i => r i) :=
      congrArg (uniformError f) (funext fun x => hdep fun i hi => by
        have hi' : i ∈ S := hi
        simp only [dite_eq_left hi'])
    have pullback {ι : Type} [Fintype ι] [DecidableEq ι] (e : S ↪ ι) :
        (𝔼 r : ι → Bool, error (fun i => r (e i))) = 𝔼 u, error u := by
      have hmap := PMF.sum_uniformOfFintype_map_mul (fun (r : ι → Bool) i => r (e i)) error
      rw [PMF.uniformOfFintype_pi_map_comp_embedding (α := Bool) e] at hmap
      simpa only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        inv_mul_eq_div, ← Finset.sum_div, ← Fintype.expect_eq_sum_div_card] using hmap.symm
    let e : S ↪ Fin m₀ :=
      ⟨fun i => h i, fun i j hij => Subtype.ext (hinj i.property j.property hij)⟩
    simp_rw [hrestrict]
    exact (pullback e).trans (pullback ⟨Subtype.val, Subtype.val_injective⟩).symm
  calc (𝔼 r, uniformError f (g ∘ liftInput h inT r))
      ≤ 𝔼 r, (uniformError (fh ∘ liftInput h inT r) (g ∘ liftInput h inT r) +
          uniformError f (restrictCoords f T (r ∘ h))) :=
        Finset.expect_le_expect fun r _ => by
          rw [← hcomp r, add_comm]
          exact uniformError_tri f _ _
    _ = (𝔼 r, uniformError (fh ∘ liftInput h inT r) (g ∘ liftInput h inT r)) +
          𝔼 r, uniformError f (restrictCoords f T (r ∘ h)) := Finset.expect_add_distrib _ _ _
    _ ≤ uniformError fh g +
          ∑ i ∈ S \ T, BitString.influence i (fun x => BitString.signVal (f x)) := by
        rw [hpush_g, hpush_r, Fintype.expect_eq_sum_div_card]
        exact add_le_add le_rfl (expect_uniformError_restrictCoords_le f S T hdep)

/-- Seed for `cikkCompressedBase`: a bucket hash routing each of the `n` input coordinates into
`m₀` buckets, random padding bits for empty buckets, and an inner seed for `cikkLearner` on `m₀`
bits at confidence parameter `3`. -/
structure CikkCompressedSeed (n m₀ ℓ e' g : ℕ) where
  /-- Bucket hash assigning each input coordinate to one of `m₀` buckets. -/
  hash : Fin n → Fin m₀
  /-- Padding bits used for empty buckets. -/
  pad : BitString m₀
  /-- Inner seed for `cikkLearner m₀ ℓ e' g 3`. -/
  inner : CikkSeedType m₀ ℓ e' g 3

private noncomputable def cikkQueryPts (m₀ ℓ e' g : ℕ) (test : BitString (2 ^ ℓ) → Bool)
    (ω : CikkSeedType m₀ ℓ e' g 3) : List (BitString m₀) :=
  List.ofFn (hasCircuit_cikkLearner_two_pow m₀ ℓ e' g 3 test ω).choose

private theorem eval_cikkLearner_congr {m₀ ℓ e' g : ℕ}
    (test : BitString (2 ^ ℓ) → Bool) (ω : CikkSeedType m₀ ℓ e' g 3)
    {f₁ f₂ : BooleanFunction m₀}
    (h : ∀ y ∈ cikkQueryPts m₀ ℓ e' g test ω, f₁ y = f₂ y) :
    (cikkLearner m₀ ℓ e' g 3 test ω).eval f₁ =
      (cikkLearner m₀ ℓ e' g 3 test ω).eval f₂ := by
  obtain ⟨Fc, _, hFc⟩ := (hasCircuit_cikkLearner_two_pow m₀ ℓ e' g 3 test ω).choose_spec
  funext x
  rw [hFc, hFc]
  congr 2
  funext a
  exact h _ (List.mem_ofFn.2 ⟨a, rfl⟩)

/-- Single-run non-adaptive support-compressed CIKK base learner (with inner confidence parameter
`h_inner = 3`, failure `≤ 1 / 8`). -/
noncomputable def cikkCompressedBase {n m₀ M ℓ e' g : ℕ}
    (xs : Fin M → BitString n) (test : BitString (2 ^ ℓ) → Bool) :
    QueryLearner (Fin n) (CikkCompressedSeed n m₀ ℓ e' g) :=
  QueryLearner.ofNonadaptive
    (fun seed =>
      let pts_est : List (BitString n) :=
        List.ofFn xs ++
          (List.finRange M).flatMap fun t =>
            (List.finRange n).map fun i => Function.update (xs t) i (!(xs t i))
      pts_est ++ (cikkQueryPts m₀ ℓ e' g test seed.inner).map (· ∘ seed.hash))
    (fun f seed =>
      let inT : BitString n := fun i =>
        decide (∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t))
      let g_hyp : BooleanFunction m₀ :=
        (cikkLearner m₀ ℓ e' g 3 test seed.inner).eval (fun y => f (y ∘ seed.hash))
      fun x => g_hyp (liftInput seed.hash inT seed.pad x))

/-- Seed distribution for `cikkCompressedBase`. -/
noncomputable def cikkCompressedSeed (n m₀ ℓ e' g : ℕ) [NeZero m₀] :
    PMF (CikkCompressedSeed n m₀ ℓ e' g) :=
  (PMF.uniformOfFintype (Fin n → Fin m₀)).bind fun h =>
    (cikkSeed m₀ ℓ e' g 3).bind fun ω =>
      (PMF.uniformOfFintype (BitString m₀)).map fun r => ⟨h, r, ω⟩

private theorem eval_cikkCompressedBase {n m₀ M ℓ e' g : ℕ}
    (xs : Fin M → BitString n) (test : BitString (2 ^ ℓ) → Bool)
    (f : BooleanFunction n) (seed : CikkCompressedSeed n m₀ ℓ e' g) :
    (cikkCompressedBase (m₀ := m₀) (ℓ := ℓ) (e' := e') (g := g) xs test seed).eval f =
      let inT : BitString n := fun i =>
        decide (∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t))
      let g_hyp : BooleanFunction m₀ :=
        (cikkLearner m₀ ℓ e' g 3 test seed.inner).eval (fun y => f (y ∘ seed.hash))
      fun x => g_hyp (liftInput seed.hash inT seed.pad x) := by
  refine QueryLearner.eval_ofNonadaptive (fun s f₁ f₂ hEq => ?_) f seed
  have h1 : ∀ t : Fin M, f₁ (xs t) = f₂ (xs t) := fun t =>
    hEq (xs t) (List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨t, rfl⟩)))
  have h2 : ∀ (t : Fin M) (i : Fin n),
      f₁ (Function.update (xs t) i (!(xs t i))) = f₂ (Function.update (xs t) i (!(xs t i))) :=
    fun t i => hEq _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨t, List.mem_finRange t,
        List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩⟩)))
  have hinT : (fun i : Fin n =>
      decide (∃ t : Fin M, f₁ (Function.update (xs t) i (!(xs t i))) ≠ f₁ (xs t))) =
      (fun i : Fin n =>
        decide (∃ t : Fin M, f₂ (Function.update (xs t) i (!(xs t i))) ≠ f₂ (xs t))) :=
    funext fun i => by simp only [h1, h2]
  have hg : (cikkLearner m₀ ℓ e' g 3 test s.inner).eval (fun y => f₁ (y ∘ s.hash)) =
      (cikkLearner m₀ ℓ e' g 3 test s.inner).eval (fun y => f₂ (y ∘ s.hash)) :=
    eval_cikkLearner_congr test s.inner fun y hy =>
      hEq _ (List.mem_append_right _ (List.mem_map.2 ⟨y, hy, rfl⟩))
  funext x
  simp only [hinT, hg]

private theorem hasCircuit_cikkCompressedBase_of {n m₀ M ℓ e' g qC SC : ℕ}
    (xs : Fin M → BitString n) (test : BitString (2 ^ ℓ) → Bool)
    (hC : (cikkLearner m₀ ℓ e' g 3 test).HasCircuit qC SC) :
    (cikkCompressedBase (m₀ := m₀) (ℓ := ℓ) (e' := e') (g := g) xs test).HasCircuit
      (M + M * n + qC)
      (SC + m₀ * (2 * (n * (M * 6 + 4) + 1) + 5)) := by
  intro ⟨h, r, ω_cikk⟩
  obtain ⟨ptsC, FC, hFC_comp, hFC_eval⟩ := hC ω_cikk
  let pts : Fin (M + M * n + qC) → BitString n :=
    Fin.append
      (Fin.append xs fun p =>
        let ti := finProdFinEquiv.symm p
        Function.update (xs ti.1) ti.2 (!(xs ti.1 ti.2)))
      (fun a => ptsC a ∘ h)
  let ansBase (zx : BitString ((M + M * n + qC) + n)) (t : Fin M) : Bool :=
    zx (Fin.castAdd n (Fin.castAdd qC (Fin.castAdd (M * n) t)))
  let ansFlip (zx : BitString ((M + M * n + qC) + n)) (t : Fin M) (i : Fin n) : Bool :=
    zx (Fin.castAdd n (Fin.castAdd qC (Fin.natAdd M (finProdFinEquiv (t, i)))))
  let inT_fn (i : Fin n) : BooleanFunction ((M + M * n + qC) + n) := fun zx =>
    decide (∃ t ∈ (Finset.univ : Finset (Fin M)), (ansFlip zx t i ^^ ansBase zx t) = true)
  have hinT_comp (i : Fin n) : complexity interpretation (single (inT_fn i)) ≤ M * 5 + 1 := by
    have h := complexity_decide_exists_mem_le (Finset.univ : Finset (Fin M))
      (fun t zx => ansFlip zx t i ^^ ansBase zx t) (c := 4) fun t _ => by
        simpa only [ansFlip, ansBase, complexity_single_proj, zero_add] using
          complexity_xor_le (fun zx => ansFlip zx t i) (fun zx => ansBase zx t)
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  let bucket (b : Fin m₀) : BooleanFunction ((M + M * n + qC) + n) := fun zx =>
    if decide (∃ i ∈ (Finset.univ.filter fun i : Fin n => h i = b), inT_fn i zx = true) then
      decide (∃ i ∈ (Finset.univ.filter fun i : Fin n => h i = b),
        (inT_fn i zx && zx (Fin.natAdd (M + M * n + qC) i)) = true)
    else
      r b
  have hbucket_comp (b : Fin m₀) :
      complexity interpretation (single (bucket b)) ≤ 2 * (n * (M * 6 + 4) + 1) + 5 := by
    let S_b := Finset.univ.filter fun i : Fin n => h i = b
    have hSb : #S_b ≤ n := (Finset.card_le_univ S_b).trans_eq (Fintype.card_fin n)
    have hcond : complexity interpretation (single fun zx =>
        decide (∃ i ∈ S_b, inT_fn i zx = true)) ≤ n * (M * 6 + 4) + 1 :=
      (complexity_decide_exists_mem_le S_b inT_fn (c := M * 5 + 1) fun i _ => hinT_comp i).trans
        (Nat.add_le_add_right (Nat.mul_le_mul hSb (by omega)) 1)
    have hthen : complexity interpretation (single fun zx =>
        decide (∃ i ∈ S_b, (inT_fn i zx && zx (Fin.natAdd (M + M * n + qC) i)) = true)) ≤
        n * (M * 6 + 4) + 1 :=
      (complexity_decide_exists_mem_le S_b
        (fun i zx => inT_fn i zx && zx (Fin.natAdd (M + M * n + qC) i)) (c := M * 5 + 2)
        fun i _ => by
          have hand := complexity_and_le (inT_fn i) (fun zx => zx (Fin.natAdd (M + M * n + qC) i))
          rw [complexity_single_proj, add_zero] at hand
          exact hand.trans (Nat.add_le_add_right (hinT_comp i) 1)).trans
        (Nat.add_le_add_right (Nat.mul_le_mul hSb (by omega)) 1)
    have helse : complexity interpretation
        (single fun _ : BitString ((M + M * n + qC) + n) => r b) ≤ 1 :=
      (Synthesis.const (r b)).complexity_le
    calc complexity interpretation (single (bucket b))
        ≤ complexity interpretation (single fun zx => decide (∃ i ∈ S_b, inT_fn i zx = true)) +
          complexity interpretation (single fun zx =>
            decide (∃ i ∈ S_b, (inT_fn i zx && zx (Fin.natAdd (M + M * n + qC) i)) = true)) +
          complexity interpretation (single fun _ => r b) + 4 :=
          complexity_ite_le _ _ _
      _ ≤ (n * (M * 6 + 4) + 1) + (n * (M * 6 + 4) + 1) + 1 + 4 := by gcongr
      _ = 2 * (n * (M * 6 + 4) + 1) + 5 := by ring
  let Ftot : BooleanFunction ((M + M * n + qC) + n) := fun zx =>
    FC (Fin.append (fun a => zx (Fin.castAdd n (Fin.natAdd (M + M * n) a)))
      (fun b => bucket b zx))
  have hFtot_comp : complexity interpretation (single Ftot) ≤
      SC + m₀ * (2 * (n * (M * 6 + 4) + 1) + 5) := by
    have hright : complexity interpretation (fun zx : BitString ((M + M * n + qC) + n) =>
        fun b : Fin m₀ => bucket b zx) ≤ m₀ * (2 * (n * (M * 6 + 4) + 1) + 5) :=
      (complexity_pi_le (I := interpretation) bucket).trans
        ((Finset.sum_le_sum fun b _ => hbucket_comp b).trans_eq (by simp))
    have happ := complexity_append_le (I := interpretation)
      (fun zx : BitString ((M + M * n + qC) + n) =>
        zx ∘ fun a : Fin qC => Fin.castAdd n (Fin.natAdd (M + M * n) a))
      (fun zx : BitString ((M + M * n + qC) + n) => fun b : Fin m₀ => bucket b zx)
    rw [complexity_wiring, zero_add] at happ
    have hcomp := complexity_comp_le (I := interpretation)
      (fun zx : BitString ((M + M * n + qC) + n) =>
        Fin.append (zx ∘ fun a : Fin qC => Fin.castAdd n (Fin.natAdd (M + M * n) a))
          (fun b => bucket b zx))
      (single FC)
    exact hcomp.trans ((Nat.add_le_add (happ.trans hright) hFC_comp).trans_eq (Nat.add_comm _ _))
  refine ⟨pts, Ftot, hFtot_comp, fun f x => ?_⟩
  rw [eval_cikkCompressedBase]
  dsimp only
  rw [hFC_eval]
  simp only [Ftot]
  congr 1
  funext u
  refine Fin.addCases (fun a => by simp [pts]) (fun b => ?_) u
  have hinT_val (i : Fin n) :
      inT_fn i (Fin.append (fun p => f (pts p)) x) =
        decide (∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t)) := by
    rw [Bool.eq_iff_iff]
    simp only [inT_fn, ansFlip, ansBase, Fin.append_left, pts, Fin.append_right,
      Equiv.symm_apply_apply, decide_eq_true_eq, Finset.mem_univ, true_and, bne_iff_ne]
  simp only [Fin.append_right, bucket, liftInput, hinT_val]
  by_cases h1 : ∃ i : Fin n, h i = b ∧
      decide (∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t)) = true
  · have h2 : decide (∃ i ∈ Finset.univ.filter fun i => h i = b,
        decide (∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t)) = true) =
        true := by simpa using h1
    simp only [h1, h2, ↓reduceIte]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
  · simp

/-- `cikkCompressedBase` has a small per-seed non-adaptive De Morgan evaluation circuit. -/
theorem hasCircuit_cikkCompressedBase {n m₀ M ℓ e' g : ℕ}
    (xs : Fin M → BitString n) (test : BitString (2 ^ ℓ) → Bool) :
    (cikkCompressedBase (m₀ := m₀) (ℓ := ℓ) (e' := e') (g := g) xs test).HasCircuit
      (M + M * n + 2 ^ (2 * ℓ + 10 * g + 6 * e' + 61))
      (2 ^ (58 * g + 38 * e' + 3 * ℓ + 354) * (complexity interpretation (single test) + 1) +
        m₀ * (2 * (n * (M * 6 + 4) + 1) + 5)) := by
  have h := hasCircuit_cikkCompressedBase_of xs test
    (hasCircuit_cikkLearner_two_pow m₀ ℓ e' g 3 test)
  refine (h.pad (le_of_eq ?_)).mono (le_of_eq ?_)
  · rw [show (3 + 1 : ℕ) = 2 ^ 2 by norm_num, ← pow_add,
      show 2 + (2 * ℓ + 10 * g + 6 * e' + 59) = 2 * ℓ + 10 * g + 6 * e' + 61 by omega]
  · rw [show (3 + 1 : ℕ) ^ 5 = 2 ^ 10 by norm_num, ← pow_add,
      show 10 + (58 * g + 38 * e' + 3 * ℓ + 344) = 58 * g + 38 * e' + 3 * ℓ + 354 by omega]

/-- **Constant-confidence learning guarantee for `cikkCompressedBase`**:
given a fixed heavy-influence detector `xs` catching all coordinates of influence `≥ τ` with
`(s_tgt + 1) * τ ≤ ε / 8`, bucket count `m₀ ≥ 8 * (s_tgt + 1) ^ 2`, inner error
`1 / 2 ^ e' ≤ ε / 8`, and a dense slice `D` useful against `cikkPPolyBound m₀ ℓ e' g s_tgt`,
the noncomputable learner `cikkCompressedBase` learns `Boolean.computableFunctions n s_tgt` up to
error `ε / 2` with failure probability `≤ 3 / 4` (success probability `≥ 1 / 4`). -/
theorem learns_cikkCompressedBase {n m₀ M ℓ e' g s_tgt : ℕ} [NeZero m₀]
    {xs : Fin M → BitString n} {D : Set (BooleanFunction ℓ)} {ε τ : ℝ}
    (hε0 : 0 < ε) (hτ0 : 0 ≤ τ)
    (hm₀_big : 8 * (s_tgt + 1) ^ 2 ≤ m₀)
    (hJτ : ((s_tgt + 1 : ℕ) : ℝ) * τ ≤ ε / 8)
    (he' : (1 : ℝ) / 2 ^ e' ≤ ε / 8)
    (hxs : ∀ f ∈ Boolean.computableFunctions n s_tgt, ∀ i : Fin n,
      τ ≤ BitString.influence i (fun x => BitString.signVal (f x)) →
        ∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t))
    (hdense : 2 ^ 2 ^ ℓ * 2 ^ (ℓ + 1) ≤ 2 ^ g * D.ncard)
    (huse : ∀ F ∈ D, cikkPPolyBound m₀ ℓ e' g s_tgt < complexity interpretation (single F)) :
    (cikkCompressedBase (m₀ := m₀) (ℓ := ℓ) (e' := e') (g := g) xs (truthTableTest D)).Learns
      (cikkCompressedSeed n m₀ ℓ e' g)
      (Boolean.computableFunctions n s_tgt) (ε / 2) (1 - 1 / 4) := by
  classical
  rw [QueryLearner.learns_iff]
  intro f hf
  obtain ⟨S, hSJ, hdep⟩ := exists_dependsOn_card_le_of_mem_computableFunctions hf
  let inT : BitString n := fun i =>
    decide (∃ t : Fin M, f (Function.update (xs t) i (!(xs t i))) ≠ f (xs t))
  let T : Finset (Fin n) := Finset.univ.filter fun i => inT i = true
  have hTsub : ∀ i : Fin n, inT i = true → i ∈ S := fun i hi => by
    by_contra hiS
    obtain ⟨t, ht⟩ := of_decide_eq_true hi
    exact ht (hdep fun j hj => by simp [Function.update_of_ne (fun heq : j = i => hiS (heq ▸ hj))])
  have hinf_sum :
      ∑ i ∈ S \ T, BitString.influence i (fun x => BitString.signVal (f x)) ≤ ε / 8 := by
    have hlt : ∀ i ∈ S \ T, BitString.influence i (fun x => BitString.signVal (f x)) ≤ τ := by
      intro i hi
      by_contra hgt
      obtain ⟨t, ht⟩ := hxs f hf i (le_of_not_ge hgt)
      exact (Finset.mem_sdiff.1 hi).2
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true ⟨t, ht⟩⟩)
    calc ∑ i ∈ S \ T, BitString.influence i (fun x => BitString.signVal (f x))
        ≤ (#(S \ T) : ℝ) * τ := by simpa using Finset.sum_le_sum hlt
      _ ≤ ((s_tgt + 1 : ℕ) : ℝ) * τ := by
          gcongr
          exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hSJ
      _ ≤ ε / 8 := hJτ
  let Ev : Set (CikkCompressedSeed n m₀ ℓ e' g) :=
    {seed | ε / 2 < uniformError f
      ((cikkCompressedBase (m₀ := m₀) (ℓ := ℓ) (e' := e') (g := g)
        xs (truthTableTest D) seed).eval f)}
  let goodH : Set (Fin n → Fin m₀) := {h | Set.InjOn h (S : Set (Fin n))}
  have hbadH : (PMF.uniformOfFintype (Fin n → Fin m₀)).toOuterMeasure goodHᶜ ≤
      ENNReal.ofReal (1 / 8) := by
    ennreal_to_real
    rw [PMF.toOuterMeasure_uniformOfFintype_toReal]
    simp only [goodH, Set.mem_compl_iff, Set.mem_ofPred_eq]
    have hm0_pos : (0 : ℝ) < m₀ := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m₀))
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → Fin m₀) := Nat.cast_pos.2 Fintype.card_pos
    have hcoll := card_not_injOn_le (m₀ := m₀) S hSJ
    have hm0_R : 8 * ((s_tgt + 1 : ℕ) : ℝ) ^ 2 ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_big
    rw [div_le_div_iff₀ hcard_pos (by norm_num)]
    nlinarith
  have hinner_learns :=
    learns_cikkLearner_of_lt_complexity (n := m₀) s_tgt e' g 3 hdense huse
  have hstep1 : ∀ h ∈ (PMF.uniformOfFintype (Fin n → Fin m₀)).support, h ∈ goodH →
      ((cikkSeed m₀ ℓ e' g 3).bind fun ω =>
        (PMF.uniformOfFintype (BitString m₀)).map fun r =>
          (⟨h, r, ω⟩ : CikkCompressedSeed n m₀ ℓ e' g)).toOuterMeasure Ev ≤
      ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 2) := by
    intro h _ hh
    let fh : BooleanFunction m₀ := fun y => f (y ∘ h)
    have hfh_comp : complexity interpretation (single fh) ≤ s_tgt := by
      have hcomp :=
        complexity_comp_le (I := interpretation) (fun y : BitString m₀ => y ∘ h) (single f)
      rw [complexity_wiring, zero_add] at hcomp
      exact hcomp.trans (mem_computableFunctions_iff_complexity_le.1 hf)
    let goodΩ : Set (CikkSeedType m₀ ℓ e' g 3) :=
      {ω | uniformError fh ((cikkLearner m₀ ℓ e' g 3 (truthTableTest D) ω).eval fh) ≤
        1 / 2 ^ e'}
    have hbadΩ : (cikkSeed m₀ ℓ e' g 3).toOuterMeasure goodΩᶜ ≤ ENNReal.ofReal (1 / 8) := by
      simpa only [goodΩ, Set.compl_ofPred, not_le, show (1 / 2 ^ 3 : ℝ) = 1 / 8 by norm_num] using
        QueryLearner.learns_iff.1 hinner_learns fh hfh_comp
    have hstep2 : ∀ ω ∈ (cikkSeed m₀ ℓ e' g 3).support, ω ∈ goodΩ →
        ((PMF.uniformOfFintype (BitString m₀)).map fun r =>
          (⟨h, r, ω⟩ : CikkCompressedSeed n m₀ ℓ e' g)).toOuterMeasure Ev ≤
        ENNReal.ofReal (1 / 2) := by
      intro ω _ hω
      let g_hyp : BooleanFunction m₀ :=
        (cikkLearner m₀ ℓ e' g 3 (truthTableTest D) ω).eval fh
      let err (r : BitString m₀) : ℝ := uniformError f (fun x => g_hyp (liftInput h inT r x))
      rw [PMF.toOuterMeasure_map_apply,
        show (fun r => (⟨h, r, ω⟩ : CikkCompressedSeed n m₀ ℓ e' g)) ⁻¹' Ev = {r | ε / 2 < err r}
          from Set.ext fun r => by
            simp only [Set.mem_preimage, Ev, Set.mem_ofPred_eq, eval_cikkCompressedBase, err]
            rfl]
      ennreal_to_real
      rw [PMF.toOuterMeasure_uniformOfFintype_toReal]
      simp only [Set.mem_ofPred_eq, ← Finset.nnratCast_dens]
      have hdens_le : (Finset.dens {r : BitString m₀ | ε / 2 < err r} : ℝ) ≤
          (Finset.dens {r : BitString m₀ | ε / 2 ≤ err r} : ℝ) := by
        exact_mod_cast Finset.dens_le_dens
          (s := Finset.univ.filter fun r : BitString m₀ => ε / 2 < err r)
          (t := Finset.univ.filter fun r : BitString m₀ => ε / 2 ≤ err r) fun r hr =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hr).2.le⟩
      have hmarkov :=
        Fintype.mul_dens_filter_le_expect (f := err) (fun r => uniformError_nonneg _ _) (ε / 2)
      have hexp := expect_uniformError_liftInput_le f g_hyp S hdep h hh inT hTsub
      rw [Fintype.expect_eq_sum_div_card] at hmarkov
      have hω' : uniformError fh g_hyp ≤ ε / 8 := hω.trans he'
      have hmul : ε / 2 * (Finset.dens {r : BitString m₀ | ε / 2 < err r} : ℝ) ≤ ε / 4 :=
        ((mul_le_mul_of_nonneg_left hdens_le (by positivity)).trans hmarkov).trans (by linarith)
      nlinarith only [hmul, hε0]
    exact (PMF.toOuterMeasure_bind_failure_le _ _ goodΩ _ _ hstep2).trans
      (add_le_add hbadΩ le_rfl)
  have hstep := PMF.toOuterMeasure_bind_failure_le _ _ goodH _ _ hstep1
  dsimp only [cikkCompressedSeed]
  ennreal_to_real at hstep hbadH ⊢
  linarith

end Cslib.MachineLearning.UniformLearning
