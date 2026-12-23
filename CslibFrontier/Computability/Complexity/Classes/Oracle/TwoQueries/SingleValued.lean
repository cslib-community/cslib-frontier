/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Refinement
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Lowness
public import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.Refinement
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Projection
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Single-valued refinements and `NP = UP^(NP ∩ coNP)` from one query

If `P^{NP[1]} = P^{NP[2]}`, then `P^NP = P^{NP[1]}` ([Fortnow2026, Theorem 2], due to Buhrman
and Fortnow, not proved here), and
the refinement `Cslib.Complexity.TwoQueries.exists_refinement` of a polynomial-time relation
`W (x, y)` gives two consequences stated in [Fortnow2026, Theorem 19]:

* every `NPMV` function has an `NPSV` refinement, `NPMV ⊆c NPSV`;
* `NP = UP^(NP ∩ coNP)`: the oracle is the graph of the refinement of a verifier of the language.

Both theorems assume `Cslib.Complexity.TwoQueries.PNPCollapse`, the content of that equality of
classes, together with the two-queries hypothesis. They are conditional on the cited theorem and say
nothing about the collapse itself.

## Main results

* `Cslib.Complexity.TwoQueries.NPMV_refinement`: `NPMV ⊆c NPSV` under the hypotheses.
* `Cslib.Complexity.TwoQueries.iUnion_UPWithOracle_eq_NP`: `NP = UP^(NP ∩ coNP)` under the
  hypotheses.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

section UP

/-- The pairs of a relation in `NP ∩ coNP`, as words, form an oracle in `NP ∩ coNP`. -/
private theorem pairs_mem {G : Set (Str × Str)} (hG : G ∈ NP (encProd encBits encBits))
    (hGc : G ∈ coNP (encProd encBits encBits)) :
    (encProd encBits encBits) '' G ∈ NP encBits ∩ coNP encBits := by
  have D : Decoder (encProd encBits encBits) := Decoder.bits.pair Decoder.bits
  refine ⟨mem_NP_image D hG, ?_⟩
  rw [mem_coNP]
  have huniv : (Set.univ : Set (Str × Str)) ∈ P (encProd encBits encBits) := by
    simpa using compl_mem_P (empty_mem_P (enc := encProd encBits encBits))
  have hcompl : ((encProd encBits encBits) '' G)ᶜ =
      (encProd encBits encBits) '' Gᶜ ∪ ((encProd encBits encBits) '' Set.univ)ᶜ := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · intro hz
      by_cases hzr : ∃ r, encProd encBits encBits r = z
      · obtain ⟨r, rfl⟩ := hzr
        exact Or.inl ⟨r, fun hr => hz ⟨r, hr, rfl⟩, rfl⟩
      · exact Or.inr hzr
    · rintro (⟨r, hr, rfl⟩ | hz) ⟨r', hr', hrr'⟩
      · exact hr ((encProd encBits encBits).injective hrr' ▸ hr')
      · exact hz ⟨r', hrr'⟩
  rw [hcompl]
  exact union_mem_NP (mem_NP_image D hGc)
    (P_subset_NP (compl_mem_P (mem_P_image D huniv)))

private theorem acceptCount_le_one {V : Str × Str → Bool} {a : Str} {n : ℕ}
    (h : ∀ y y' : Str, y.length = n → y'.length = n → V (a, y) = true → V (a, y') = true →
      y = y') : acceptCount V a n ≤ 1 := by
  rw [acceptCount, Finset.card_le_one]
  intro w₁ h₁ w₂ h₂
  exact List.ofFn_injective (h _ _ List.length_ofFn List.length_ofFn
    (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2)

open Classical in
/-- **[Fortnow2026, Theorem 19]**, `NP ⊆ UP^(NP ∩ coNP)`. Under `P^{NP[1]} = P^{NP[2]}`,
through `TwoQueryHypothesis` and `PNPCollapse` (the latter by [Fortnow2026, Theorem 2]), every
language in `NP` is in `UP` relative to an oracle in `NP ∩ coNP`: the oracle is the graph of the
single-valued refinement `exists_refinement` of a verifier of the language, and the unambiguous
machine guesses the witness and checks it with a query. -/
theorem NP_subset_iUnion_UPWithOracle (H : TwoQueryHypothesis) (HP : PNPCollapse) :
    NP encBits ⊆ ⋃ A ∈ NP encBits ∩ coNP encBits, UPWithOracle A encBits := by
  intro L hL
  obtain ⟨q, V, hV, hLV⟩ := mem_NP.mp hL
  simp only [encBits_apply] at hLV
  let W : Set (Str × Str) := {r | r.2.length = q.eval r.1.length ∧ V r = true}
  have hWP : W ∈ P (encProd encBits encBits) := by
    refine mem_P.mpr ⟨fun r => decide (r.2.length = q.eval r.1.length) && V r, ?_, fun r => ?_⟩
    · have h1 : ComputableInPolyTime (fun r : Str × Str => q.eval r.1.length)
          (encProd encBits encBits) encUnary :=
        (unary_eval q).comp ((encoding_length encBits).comp (fst encBits encBits))
      have h2 := hV
      polytime
    · simp [W]
  obtain ⟨G, hGW, hGNP, hGco, hGu⟩ :=
    exists_refinement H HP hWP (ℓ := q) fun x y hxy => hxy.1
  refine Set.mem_iUnion₂.mpr ⟨_, pairs_mem hGNP hGco, ?_⟩
  let Vo : Str × Str → Bool := fun r => decide (encProd encBits encBits r ∈
    (encProd encBits encBits) '' G)
  have hVo : ComputableInPolyTimeWithOracle ((encProd encBits encBits) '' G) Vo
      (encProd encBits encBits) encBool :=
    (computableInPolyTimeWithOracle_mem _).preprocess
      (g := fun r : Str × Str => encProd encBits encBits r) (.of_eq fun _ => rfl)
  have hVoG : ∀ r, Vo r = true ↔ r ∈ G := fun r => by
    simp only [Vo, decide_eq_true_eq]
    exact ⟨fun ⟨r', hr', h⟩ => (encProd encBits encBits).injective h ▸ hr',
      fun h => ⟨r, h, rfl⟩⟩
  have hle : ∀ a, acceptCount Vo a (q.eval a.length) ≤ 1 := fun a =>
    acceptCount_le_one fun y y' hy hy' h h' => by
      have hxy := hGW ((hVoG _).mp h)
      obtain ⟨y₀, -, hu⟩ := hGu a ⟨y, hxy⟩
      exact (hu y ((hVoG _).mp h)).trans (hu y' ((hVoG _).mp h')).symm
  refine ⟨fun a => acceptCount Vo a (q.eval a.length), ⟨q, Vo, hVo, fun a => by
    rw [encBits_apply]⟩, hle, fun a => ?_⟩
  rw [hLV a]
  constructor
  · rintro ⟨w, hw, hVw⟩
    obtain ⟨y₀, hy₀, -⟩ := hGu a ⟨w, hw, hVw⟩
    have hpos : 0 < acceptCount Vo a (q.eval a.length) :=
      acceptCount_pos_iff.mpr ⟨y₀, (hGW hy₀).1, (hVoG _).mpr hy₀⟩
    exact le_antisymm (hle a) hpos
  · intro h
    have h' : acceptCount Vo a (q.eval a.length) = 1 := h
    have hpos : 0 < acceptCount Vo a (q.eval a.length) := by omega
    obtain ⟨y, hy, hVy⟩ := acceptCount_pos_iff.mp hpos
    exact ⟨y, hy, (hGW ((hVoG _).mp hVy)).2⟩

/-- **[Fortnow2026, Theorem 19]**, `NP = UP^(NP ∩ coNP)`. Under `TwoQueryHypothesis` and
`PNPCollapse` (the latter by [Fortnow2026, Theorem 2]), the union over the oracles in `NP ∩ coNP` of
`UP` relative to the oracle is `NP`. The inclusion `UP^A ⊆ NP^A = NP` holds unconditionally. -/
theorem iUnion_UPWithOracle_eq_NP (H : TwoQueryHypothesis) (HP : PNPCollapse) :
    (⋃ A ∈ NP encBits ∩ coNP encBits, UPWithOracle A encBits) = NP encBits :=
  Set.Subset.antisymm
    (Set.iUnion₂_subset fun A hA L hL => by
      have h := UPWithOracle_subset_NPWithOracle A encBits hL
      rwa [NPWithOracle_eq_NP_of_mem_NP_of_mem_coNP hA.1 hA.2] at h)
    (NP_subset_iUnion_UPWithOracle H HP)

end UP

section NPMV

/-- **[Fortnow2026, Theorem 19]**, `NPMV ⊆c NPSV`. Under `TwoQueryHypothesis` and `PNPCollapse`
(the latter by [Fortnow2026, Theorem 2]), every `NPMV` function `R` (a relation with polynomially
bounded values whose graph is in `NP`) has a refinement in `NPSV` (a single-valued function of
the same kind): it has at most one value at each instance, every value is a value of `R`, and it
has a value wherever `R` has one. Plain `NPMV` and `NPSV` are the classes relative to the empty
oracle. -/
theorem NPMV_refinement (H : TwoQueryHypothesis) (HP : PNPCollapse) {R : Str → Str → Prop}
    (hR : R ∈ NPMVWithOracle (∅ : Set (List Bool)) encBits) :
    ∃ R' ∈ NPSVWithOracle (∅ : Set (List Bool)) encBits,
      (∀ a w, R' a w → R a w) ∧ ∀ a, (∃ w, R a w) → ∃ w, R' a w := by
  obtain ⟨⟨p, hp⟩, hgraph⟩ := mem_NPMVWithOracle.1 hR
  rw [NPWithOracle_eq_NP_of_mem_NP_of_mem_coNP (P_subset_NP empty_mem_P)
    (P_subset_coNP empty_mem_P)] at hgraph
  obtain ⟨q, V, hV, hqV⟩ := mem_NP.mp hgraph
  simp only [encBits_apply] at hp
  -- a witness: a value `w`, framed, then a certificate `c`, framed, then padding to a fixed length
  set ℓ : Polynomial ℕ := 2 * p + 2 * q.comp (2 * Polynomial.X + 1 + p) + 2 with hℓdef
  let qn : Str × Str → ℕ := fun r => q.eval (encProd encBits encBits (r.1, undelimit r.2)).length
  let W : Set (Str × Str) := {r | r.2.length = ℓ.eval r.1.length ∧
    (undelimit r.2).length ≤ p.eval r.1.length ∧
    (undelimit (dropDelimited r.2)).length = qn r ∧
    V ((r.1, undelimit r.2), undelimit (dropDelimited r.2)) = true}
  have hWP : W ∈ P (encProd encBits encBits) := by
    have hpair : ComputableInPolyTime (fun r : Str × Str => (r.1, undelimit r.2))
        (encProd encBits encBits) (encProd encBits encBits) := by fun_prop
    have hqn : ComputableInPolyTime qn (encProd encBits encBits) encUnary :=
      (unary_eval q).comp ((encoding_length (encProd encBits encBits)).comp hpair)
    have hℓn : ComputableInPolyTime (fun r : Str × Str => ℓ.eval r.1.length)
        (encProd encBits encBits) encUnary :=
      (unary_eval ℓ).comp ((encoding_length encBits).comp (fst encBits encBits))
    have hpn : ComputableInPolyTime (fun r : Str × Str => p.eval r.1.length)
        (encProd encBits encBits) encUnary :=
      (unary_eval p).comp ((encoding_length encBits).comp (fst encBits encBits))
    have h2 := hV
    refine mem_P.mpr ⟨fun r => decide (r.2.length = ℓ.eval r.1.length) &&
      decide ((undelimit r.2).length ≤ p.eval r.1.length) &&
      decide ((undelimit (dropDelimited r.2)).length = qn r) &&
      V ((r.1, undelimit r.2), undelimit (dropDelimited r.2)), ?_, fun r => ?_⟩
    · polytime
    · simp only [W, Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  have hWR : ∀ a y, (a, y) ∈ W → R a (undelimit y) := fun a y h =>
    (hqV (a, undelimit y)).mpr ⟨undelimit (dropDelimited y), h.2.2.1, h.2.2.2⟩
  have hWex : ∀ a w, R a w → ∃ y, (a, y) ∈ W := by
    intro a w hw
    obtain ⟨c, hc, hVc⟩ := (hqV (a, w)).mp hw
    have hwp : w.length ≤ p.eval a.length := hp a w hw
    have hcl : c.length ≤ q.eval (2 * a.length + 1 + p.eval a.length) := by
      rw [hc]
      refine q.eval_mono ?_
      enc_len
    have hbound : 2 * w.length + 1 + (2 * c.length + 1) ≤ ℓ.eval a.length := by
      simp only [hℓdef, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
        Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
      omega
    refine ⟨delimit w ++ (delimit c ++ List.replicate
      (ℓ.eval a.length - (2 * w.length + 1 + (2 * c.length + 1))) false), ?_⟩
    simp only [W, Set.mem_ofPred_eq, undelimit_delimit_append, dropDelimited_delimit_append,
      List.length_append, length_delimit, List.length_replicate, qn]
    refine ⟨by omega, hwp, hc, hVc⟩
  obtain ⟨G, hGW, hGNP, hGco, hGu⟩ :=
    exists_refinement H HP hWP (ℓ := ℓ) fun x y hxy => hxy.1
  refine ⟨fun a w => ∃ y, (a, y) ∈ G ∧ undelimit y = w, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine mem_NPMVWithOracle.2 ⟨⟨p, ?_⟩, ?_⟩
    · rintro a w ⟨y, hy, rfl⟩
      simpa only [encBits_apply] using (hGW hy).2.1
    · rw [NPWithOracle_eq_NP_of_mem_NP_of_mem_coNP (P_subset_NP empty_mem_P)
        (P_subset_coNP empty_mem_P)]
      have hB : {t : (Str × Str) × Str | (t.1.1, t.2) ∈ G ∧ undelimit t.2 = t.1.2} ∈
          NP (encProd (encProd encBits encBits) encBits) := by
        have h1 : {t : (Str × Str) × Str | (t.1.1, t.2) ∈ G} ∈
            NP (encProd (encProd encBits encBits) encBits) :=
          PolyTimeReducible.mem_NP ⟨fun t => (t.1.1, t.2), by fun_prop, fun _ => Iff.rfl⟩ hGNP
        have h2 : {t : (Str × Str) × Str | undelimit t.2 = t.1.2} ∈
            NP (encProd (encProd encBits encBits) encBits) :=
          P_subset_NP (mem_P.mpr ⟨fun t => decide (undelimit t.2 = t.1.2), by fun_prop,
            fun _ => by simp⟩)
        exact inter_mem_NP h1 h2
      have hex := mem_NP_setOf_exists_mem (enc := encProd encBits encBits) Decoder.bits hB ℓ
      convert hex using 1
      ext ⟨a, w⟩
      simp only [searchGraph, Set.mem_ofPred_eq, encBits_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y, ?_, hy, rfl⟩
        rw [(hGW hy).1]
        refine ℓ.eval_mono ?_
        have h2 := length_le_encProd_left encBits encBits (a, undelimit y)
        simp only [encBits_apply] at h2
        exact h2
      · rintro ⟨y, -, hy, hyw⟩
        exact ⟨y, hy, hyw⟩
  · rintro a w w' ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
    obtain ⟨y₀, -, hu⟩ := hGu a ⟨y, hGW hy⟩
    rw [hu y hy, hu y' hy']
  · rintro a w ⟨y, hy, rfl⟩
    exact hWR a y (hGW hy)
  · intro a ⟨w, hw⟩
    obtain ⟨y, hy⟩ := hWex a w hw
    obtain ⟨y₀, hy₀, -⟩ := hGu a ⟨y, hy⟩
    exact ⟨undelimit y₀, y₀, hy₀, rfl⟩

end NPMV

end Cslib.Complexity.TwoQueries
