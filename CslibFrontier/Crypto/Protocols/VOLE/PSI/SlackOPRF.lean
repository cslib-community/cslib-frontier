/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VOLE.PSI
public import CslibFrontier.Probability.StatisticalDistance

import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.PMF.UniformExtend
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.NormNum.Prime

/-!
# The VOLE-OPRF over a slack OKVS: unmatched outputs are uniform

In the VOLE-based OPRF [RindalSchoppmann2021] the receiver encodes `H` on its keys into a linear
OKVS store `P` and both parties use one length-`m` VOLE correlation. When the store is a random
encoding with slack (`Cslib.Crypto.OKVS.encodeDist`), every sender key whose OKVS row lies outside
the span of the receiver's rows (`Cslib.Crypto.OKVS.LinearOKVS.RowOutsideSpan`) gets an OPRF
output that is close to uniform given the receiver's whole view. Structure-aware PSI
[GarimellaRosulekSingh2022] uses this to hide every sender key that matches no receiver key.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.PSI.slackOPRFExecDist`: a random encoding `P` of `H` on the
  receiver's keys together with one ideal VOLE correlation.

## Main results

* `Cslib.Crypto.Protocols.VOLE.PSI.slackOPRF_unmatched_closeTo_uniform`: for one unmatched key,
  the receiver's view `(P, u, v)` together with the sender's OPRF output is within `1 / |F|` of
  the view together with an independent uniform value.
* `Cslib.Crypto.Protocols.VOLE.PSI.voleIdealDist_senderOPRF_eq_senderOPRF_prob`: two keys with
  distinct rows get equal sender outputs with probability exactly `1 / |F|`.
* `Cslib.Crypto.Protocols.VOLE.PSI.slackOPRF_multiKey_closeTo_uniform`: after an outer random
  function `H₂ : F → Tag`, the tags of `nX` unmatched keys with pairwise distinct rows are within
  `(nX * n + nX.choose 2) / |F|` of independent uniform tags, jointly with the receiver's view and
  its own tags.

## References

* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021]
* [G. Garimella, M. Rosulek, J. Singh, *Structure-Aware Private Set Intersection, with Applications
  to Fuzzy Matching*][GarimellaRosulekSingh2022]
-/

public section

open Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE Cslib.Probability
open scoped ENNReal Cslib.Probability.PMF

namespace Cslib.Crypto.Protocols.VOLE.PSI

variable {K F : Type*} [Field F] [Fintype F] {m n : ℕ}

/-- A random encoding `P ← encodeDist` of `H` on the receiver's keys (with right inverse `R`),
paired with one ideal VOLE correlation `c ← voleIdealDist F m`. -/
@[expose] noncomputable def slackOPRFExecDist (O : LinearOKVS K F m) (H : K → F) (keys : Fin n → K)
    (R : Matrix (Fin m) (Fin n) F) : PMF ((Fin m → F) × VOLECorrelation F m) :=
  (encodeDist (O.rowMatrix keys) R (H ∘ keys)).bind fun P => (voleIdealDist F m).map (P, ·)

/-- **One unmatched OPRF output is close to uniform.** If `RowOutsideSpan O keys x`, the
receiver's view `(P, c.senderView)` together with `senderOPRF O H c P x` is within `1 / |F|` of
the same view together with an independent uniform element of `F`. -/
theorem slackOPRF_unmatched_closeTo_uniform (O : LinearOKVS K F m) (H : K → F)
    (keys : Fin n → K) (R : Matrix (Fin m) (Fin n) F) {x : K} (hx : O.RowOutsideSpan keys x) :
    dist ((slackOPRFExecDist O H keys R).map fun p =>
          (p.1, p.2.senderView, senderOPRF O H p.2 p.1 x))
        ((slackOPRFExecDist O H keys R).bind fun p =>
          (PMF.uniformOfFintype F).map fun r => (p.1, p.2.senderView, r)) ≤
      1 / Fintype.card F := by
  let base : PMF ((Fin m → F) × (Fin m → F) × (Fin m → F)) :=
    (encodeDist (O.rowMatrix keys) R (H ∘ keys)).bind fun P =>
      (PMF.uniformOfFintype (Fin m → F)).bind fun u =>
        (PMF.uniformOfFintype (Fin m → F)).map fun v => (P, u, v)
  let reassoc : ((Fin m → F) × (Fin m → F) × (Fin m → F)) × F →
      (Fin m → F) × ((Fin m → F) × (Fin m → F)) × F := fun q => (q.1.1, q.1.2, q.2)
  have hreal : (slackOPRFExecDist O H keys R).map
        (fun p => (p.1, p.2.senderView, senderOPRF O H p.2 p.1 x)) =
      (base.bind fun t => ((PMF.uniformOfFintype F).map fun Δ =>
        senderOPRF O H (voleSample t.2.1 t.2.2 Δ) t.1 x).map (t, ·)).map reassoc := by
    simp only [slackOPRFExecDist, base, voleIdealDist, reassoc, pmf_norm]
    rfl
  have hideal : (slackOPRFExecDist O H keys R).bind (fun p =>
        (PMF.uniformOfFintype F).map fun r => (p.1, p.2.senderView, r)) =
      (base.bind fun t => (PMF.uniformOfFintype F).map (t, ·)).map reassoc := by
    simp only [slackOPRFExecDist, base, voleIdealDist, reassoc, pmf_norm,
      VOLECorrelation.senderView, voleSample_u, voleSample_v, PMF.bind_const]
  have hbad : (base.toOuterMeasure {t | O.decode t.1 x ≠ H x}ᶜ).toReal ≤ 1 / Fintype.card F := by
    have hfst : base.map Prod.fst = encodeDist (O.rowMatrix keys) R (H ∘ keys) := by
      simp only [base, pmf_norm, PMF.map, Function.comp_def, PMF.bind_const, PMF.bind_pure]
    rw [← encodeDist_decode_eq_prob O keys R (H ∘ keys) hx (H x), ← hfst,
      PMF.toOuterMeasure_map_apply]
    exact le_of_eq (congrArg _ (congrArg _ (Set.ext fun t => by simp)))
  rw [hreal, hideal]
  refine (PMF.dist_map_le _ _ reassoc).trans ((PMF.dist_bind_pair_le_of_compl_le base _ _
    {t | O.decode t.1 x ≠ H x} le_rfl hbad fun t ht _ => ?_).trans_eq (add_zero _))
  rw [senderOPRF_uniform O H t.2.1 t.2.2 t.1 ht, dist_self]

/-- A nonzero linear functional of a uniform vector is uniform. -/
private theorem uniformOfFintype_map_dotProduct {a : Fin m → F} (ha : a ≠ 0) :
    (PMF.uniformOfFintype (Fin m → F)).map (fun v => a ⬝ᵥ v) = PMF.uniformOfFintype F := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
  exact PMF.uniformOfFintype_map_addHom ⟨⟨fun v => a ⬝ᵥ v, dotProduct_zero a⟩, dotProduct_add a⟩
    fun t => ⟨Pi.single j (t / a j), by simp [dotProduct_single, mul_div_cancel₀ _ hj]⟩

/-- **Sender self-collision.** For any store `P` and keys `x₁, x₂` with distinct rows, the sender's
outputs at `x₁` and `x₂` agree with probability exactly `1 / |F|` over `c ← voleIdealDist F m`. -/
theorem voleIdealDist_senderOPRF_eq_senderOPRF_prob (O : LinearOKVS K F m) (H : K → F)
    (P : Fin m → F) {x₁ x₂ : K} (hrow : O.row x₁ ≠ O.row x₂) :
    (voleIdealDist F m).toOuterMeasure {c | senderOPRF O H c P x₁ = senderOPRF O H c P x₂} =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let g : VOLECorrelation F m → F := fun c => senderOPRF O H c P x₁ - senderOPRF O H c P x₂
  have hmap : (voleIdealDist F m).map g = PMF.uniformOfFintype F := by
    have h1 : (voleIdealDist F m).map g =
        (PMF.uniformOfFintype (Fin m → F)).bind fun u => (PMF.uniformOfFintype F).bind fun Δ =>
          (PMF.uniformOfFintype (Fin m → F)).map fun v => g (voleSample u v Δ) := by
      simp only [voleIdealDist, pmf_norm, PMF.map]
      pmf_swap
    have h2 : ∀ (u : Fin m → F) (Δ : F),
        (PMF.uniformOfFintype (Fin m → F)).map (fun v => g (voleSample u v Δ)) =
          PMF.uniformOfFintype F := fun u Δ => by
      let c₀ : F := Δ * ((O.decode P x₁ - H x₁) - (O.decode P x₂ - H x₂))
      have hfun : (fun v : Fin m → F => g (voleSample u v Δ)) =
          Equiv.addRight c₀ ∘ fun v => (O.row x₁ - O.row x₂) ⬝ᵥ v := by
        funext v
        simp only [g, c₀, Function.comp_apply, Equiv.coe_addRight,
          senderOPRF_eq O H (valid_voleSample u v Δ), receiverOPRF, voleSample_v,
          voleSample_delta, LinearOKVS.decode, sub_dotProduct]
        ring
      rw [hfun, ← PMF.map_comp, uniformOfFintype_map_dotProduct (sub_ne_zero.mpr hrow),
        PMF.uniformOfFintype_map_equiv]
    simp only [h1, h2, PMF.bind_const]
  rw [show {c | senderOPRF O H c P x₁ = senderOPRF O H c P x₂} = g ⁻¹' {0} from
      Set.ext fun c => by simp [g, sub_eq_zero],
    ← PMF.toOuterMeasure_map_apply, hmap, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply]

omit [Field F] in
/-- Reading a uniform function on an injective tuple disjoint from another tuple gives fresh
uniform values, independent of the values on the other tuple. -/
private theorem uniformOfFintype_map_pair_of_disjoint {Tag : Type*} [DecidableEq F]
    [Fintype Tag] [Nonempty Tag] {nX : ℕ} {ys : Fin n → F} {xs : Fin nX → F}
    (hinj : Function.Injective xs) (hdisj : ∀ a j, xs a ≠ ys j) :
    (PMF.uniformOfFintype (F → Tag)).map (fun H₂ => (H₂ ∘ ys, H₂ ∘ xs)) =
      (PMF.uniformOfFintype (F → Tag)).bind fun H₂ =>
        (PMF.uniformOfFintype (Fin nX → Tag)).map fun r => (H₂ ∘ ys, r) := by
  have hext : ∀ (f : F → Tag) (t : Fin nX → Tag),
      (Function.extend xs t f ∘ ys, Function.extend xs t f ∘ xs) = (f ∘ ys, t) := fun f t =>
    Prod.ext (funext fun j => Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hdisj a j ha)
      (funext fun a => hinj.extend_apply t f a)
  rw [PMF.map, ← PMF.uniformOfFintype_bind_bind_extend xs]
  simp only [Function.comp_def] at hext ⊢
  simp only [hext]
  rfl

/-- With pairwise distinct rows outside the span, some unmatched key collides with a receiver key
or with another unmatched key with probability at most `(nX * n + nX.choose 2) / |F|`. -/
private theorem voleIdealDist_collision_le (O : LinearOKVS K F m) (H : K → F) (keys : Fin n → K)
    (P : Fin m → F) {nX : ℕ} (xs : Fin nX → K) (hspan : ∀ a, O.RowOutsideSpan keys (xs a))
    (hpair : ∀ a b, a ≠ b → O.row (xs a) ≠ O.row (xs b)) :
    (voleIdealDist F m).toOuterMeasure
        {c | (∃ a j, senderOPRF O H c P (xs a) = receiverOPRF O c (keys j)) ∨
          ∃ a b, a < b ∧ senderOPRF O H c P (xs a) = senderOPRF O H c P (xs b)} ≤
      ((nX * n + nX.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  let E₁ : Set (VOLECorrelation F m) :=
    ⋃ a : Fin nX, ⋃ j : Fin n, {c | senderOPRF O H c P (xs a) = receiverOPRF O c (keys j)}
  let pairs : Finset (Fin nX × Fin nX) := Finset.univ.filter fun q => q.1 < q.2
  let E₂ : Set (VOLECorrelation F m) :=
    ⋃ q ∈ pairs, {c | senderOPRF O H c P (xs q.1) = senderOPRF O H c P (xs q.2)}
  have hsub : {c | (∃ a j, senderOPRF O H c P (xs a) = receiverOPRF O c (keys j)) ∨
      ∃ a b, a < b ∧ senderOPRF O H c P (xs a) = senderOPRF O H c P (xs b)} ⊆ E₁ ∪ E₂ := by
    rintro c (⟨a, j, h⟩ | ⟨a, b, hlt, h⟩)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨j, h⟩⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨(a, b), Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, h⟩⟩)
  have hE₁ : (voleIdealDist F m).toOuterMeasure E₁ ≤ ((nX * n : ℕ) : ℝ≥0∞) / Fintype.card F := by
    calc (voleIdealDist F m).toOuterMeasure E₁
        ≤ ∑ a : Fin nX, ∑ j : Fin n, (voleIdealDist F m).toOuterMeasure
            {c | senderOPRF O H c P (xs a) = receiverOPRF O c (keys j)} :=
          (MeasureTheory.measure_iUnion_fintype_le _ _).trans
            (Finset.sum_le_sum fun a _ => MeasureTheory.measure_iUnion_fintype_le _ _)
      _ = ∑ _a : Fin nX, ∑ _j : Fin n, (Fintype.card F : ℝ≥0∞)⁻¹ :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
            voleIdealDist_senderOPRF_eq_receiverOPRF_prob O H (Or.inr fun he =>
              hspan a (he ▸ Submodule.subset_span ⟨j, rfl⟩))
      _ = ((nX * n : ℕ) : ℝ≥0∞) / Fintype.card F := by
          simp [Finset.sum_const, Finset.card_univ, div_eq_mul_inv, mul_assoc]
  have hE₂ : (voleIdealDist F m).toOuterMeasure E₂ ≤
      ((nX.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
    calc (voleIdealDist F m).toOuterMeasure E₂
        ≤ ∑ q ∈ pairs, (voleIdealDist F m).toOuterMeasure
            {c | senderOPRF O H c P (xs q.1) = senderOPRF O H c P (xs q.2)} :=
          MeasureTheory.measure_biUnion_finset_le pairs _
      _ = ∑ _q ∈ pairs, (Fintype.card F : ℝ≥0∞)⁻¹ :=
          Finset.sum_congr rfl fun q hq => voleIdealDist_senderOPRF_eq_senderOPRF_prob O H P
            (hpair q.1 q.2 (Finset.mem_filter.mp hq).2.ne)
      _ = ((nX.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
          simp [Finset.sum_const, pairs, Fintype.card_product_filter_lt, div_eq_mul_inv]
  calc (voleIdealDist F m).toOuterMeasure _
      ≤ (voleIdealDist F m).toOuterMeasure (E₁ ∪ E₂) := (voleIdealDist F m).toOuterMeasure.mono hsub
    _ ≤ (voleIdealDist F m).toOuterMeasure E₁ + (voleIdealDist F m).toOuterMeasure E₂ :=
        MeasureTheory.measure_union_le E₁ E₂
    _ ≤ _ := (add_le_add hE₁ hE₂).trans_eq (by rw [← ENNReal.add_div, Nat.cast_add])

/-- **Many unmatched OPRF tags are close to uniform.** Let `H₂ : F → Tag` be a uniform random
function and `xs : Fin nX → K` keys with rows outside the receiver's span and pairwise distinct.
Jointly with the receiver's view `(P, c.senderView)` and its own tags `H₂ ∘ receiverOPRF ∘ keys`,
the sender's tags `H₂ (senderOPRF c P (xs a))` are within `(nX * n + nX.choose 2) / |F|` of
independent uniform tags. -/
theorem slackOPRF_multiKey_closeTo_uniform {Tag : Type*} [DecidableEq F] [Fintype Tag]
    [Nonempty Tag] (O : LinearOKVS K F m) (H : K → F) (keys : Fin n → K)
    (R : Matrix (Fin m) (Fin n) F) {nX : ℕ} (xs : Fin nX → K)
    (hspan : ∀ a, O.RowOutsideSpan keys (xs a))
    (hpair : ∀ a b, a ≠ b → O.row (xs a) ≠ O.row (xs b)) :
    dist ((slackOPRFExecDist O H keys R).bind fun p =>
          (PMF.uniformOfFintype (F → Tag)).map fun H₂ =>
            (p.1, p.2.senderView, fun j => H₂ (receiverOPRF O p.2 (keys j)),
              fun a => H₂ (senderOPRF O H p.2 p.1 (xs a))))
        ((slackOPRFExecDist O H keys R).bind fun p =>
          (PMF.uniformOfFintype (F → Tag)).bind fun H₂ =>
            (PMF.uniformOfFintype (Fin nX → Tag)).map fun r =>
              (p.1, p.2.senderView, fun j => H₂ (receiverOPRF O p.2 (keys j)), r)) ≤
      ((nX * n + nX.choose 2 : ℕ) : ℝ) / Fintype.card F := by
  let Bad : Set ((Fin m → F) × VOLECorrelation F m) := {p |
    (∃ a j, senderOPRF O H p.2 p.1 (xs a) = receiverOPRF O p.2 (keys j)) ∨
      ∃ a b, a < b ∧ senderOPRF O H p.2 p.1 (xs a) = senderOPRF O H p.2 p.1 (xs b)}
  have hbad : ((slackOPRFExecDist O H keys R).toOuterMeasure Badᶜᶜ).toReal ≤
      ((nX * n + nX.choose 2 : ℕ) : ℝ) / Fintype.card F := by
    have hle : (slackOPRFExecDist O H keys R).toOuterMeasure Bad ≤
        ((nX * n + nX.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
      rw [slackOPRFExecDist, PMF.toOuterMeasure_bind_apply]
      calc ∑' P, encodeDist (O.rowMatrix keys) R (H ∘ keys) P * _
          ≤ ∑' P, encodeDist (O.rowMatrix keys) R (H ∘ keys) P *
              (((nX * n + nX.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F) :=
            tsum_le_tsum fun P => mul_le_mul_of_nonneg_left
              ((PMF.toOuterMeasure_map_apply _ _ _).trans_le
                (voleIdealDist_collision_le O H keys P xs hspan hpair)) zero_le
        _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [compl_compl]
    ennreal_to_real using hle
  refine (PMF.dist_bind_le_of_compl_le _ _ _ Badᶜ le_rfl hbad fun p hp _ => ?_).trans_eq
    (add_zero _)
  simp only [Bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_exists, not_and] at hp
  have hinj : Function.Injective fun a => senderOPRF O H p.2 p.1 (xs a) := fun a b hab => by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab (hp.2 a b hlt)
    · rfl
    · exact absurd hab.symm (hp.2 b a hgt)
  have hsplit := congrArg (PMF.map fun q : (Fin n → Tag) × (Fin nX → Tag) =>
    (p.1, p.2.senderView, q.1, q.2))
    (uniformOfFintype_map_pair_of_disjoint (Tag := Tag) hinj hp.1)
  simp only [PMF.map_comp, PMF.map_bind, Function.comp_def] at hsplit
  rw [hsplit, dist_self]

/-- A concrete slack instance: the polynomial OKVS over `ZMod 17` with `4` slots storing the keys
`1, 2`, and the unmatched key `3`; the unmatched-output bound is `1 / 17 < 1`. -/
private example :
    letI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    ∃ R : Matrix (Fin 4) (Fin 2) (ZMod 17),
      (vandermondeOKVS (ZMod 17) 4).rowMatrix ![1, 2] * R = 1 ∧
      dist ((slackOPRFExecDist (vandermondeOKVS (ZMod 17) 4) (· ^ 2) ![1, 2] R).map fun p =>
          (p.1, p.2.senderView, senderOPRF (vandermondeOKVS (ZMod 17) 4) (· ^ 2) p.2 p.1 3))
        ((slackOPRFExecDist (vandermondeOKVS (ZMod 17) 4) (· ^ 2) ![1, 2] R).bind fun p =>
          (PMF.uniformOfFintype (ZMod 17)).map fun r => (p.1, p.2.senderView, r)) ≤ 1 / 17 := by
  let : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  obtain ⟨R, hR⟩ := vandermondeOKVS_exists_rightInv (F := ZMod 17) (m := 4)
    (keys := ![1, 2]) (by decide) (by omega)
  have hx : (3 : ZMod 17) ∉ Set.range ![(1 : ZMod 17), 2] := by
    rintro ⟨i, hi⟩
    fin_cases i <;> exact absurd hi (by decide)
  refine ⟨R, hR, ?_⟩
  simpa [ZMod.card] using
    slackOPRF_unmatched_closeTo_uniform _ _ _ R (vandermondeOKVS_rowOutsideSpan (by omega) hx)

end Cslib.Crypto.Protocols.VOLE.PSI
