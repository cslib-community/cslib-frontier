/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.PACLearning.VCDimension
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Pollard's Pseudo-Dimension

A real-valued hypothesis class `H : Set (α → ℝ)` *pseudo-shatters* a `d`-tuple of points
`x : Fin d → α` with real threshold witnesses `θ : Fin d → ℝ` (`PseudoShatters H x θ`) when
every binary threshold pattern `b : Fin d → Bool` is realized by `i ↦ decide (θ i ≤ h (x i))`
for some `h ∈ H` [AnthonyBartlett1999, §11.2, Definition 11.1, p. 152]. The *pseudo-dimension*
`pseudoDim H : ℕ∞` is the supremum of pseudo-shattered tuple sizes
[AnthonyBartlett1999, §11.2, Definition 11.2, pp. 152–153].

This module establishes the two equivalent characterizations given immediately after
Definition 11.2 in [AnthonyBartlett1999, §11.2, p. 153]: weak (`θ i ≤ h (x i)` versus
`h (x i) < θ i`) and strict open-orthant (`θ i < h (x i)` versus `h (x i) < θ i`)
pseudo-shattering agree on the same point tuples (`exists_pseudoShatters_iff_strict`), and
`pseudoDim H` coincides with the VC dimension `evcDim (subgraphClass H)` of the binary
region-below-or-on-the-graph (subgraph) indicator class on `α × ℝ`
(`pseudoDim_eq_evcDim_subgraphClass`).

## Main definitions

* `Cslib.MachineLearning.PACLearning.PseudoShatters`: pseudo-shattering of a `d`-tuple of
  points with real threshold witnesses [AnthonyBartlett1999, §11.2, Definition 11.1, p. 152].
* `Cslib.MachineLearning.PACLearning.pseudoDim`: Pollard's pseudo-dimension in `ℕ∞`
  [AnthonyBartlett1999, §11.2, Definition 11.2, pp. 152–153].
* `Cslib.MachineLearning.PACLearning.subgraphClass`: binary subgraph concept class
  `{(a, t) ↦ decide (t ≤ h a) | h ∈ H}` on `α × ℝ` [AnthonyBartlett1999, §11.2, p. 153].

## Main results

* `Cslib.MachineLearning.PACLearning.pseudoDim_eq_evcDim_subgraphClass`: Pollard's
  pseudo-dimension equals the VC dimension of `subgraphClass H`
  [AnthonyBartlett1999, §11.2, p. 153].
* `Cslib.MachineLearning.PACLearning.exists_pseudoShatters_iff_strict`: weak and strict
  open-orthant threshold shattering occur on the exact same point tuples
  [AnthonyBartlett1999, §11.2, p. 153].
* `Cslib.MachineLearning.PACLearning.pseudoDim_eq_top_iff`: characterization of infinite
  pseudo-dimension.
* `Cslib.MachineLearning.PACLearning.PseudoShatters.injective`: points in a pseudo-shattered
  tuple are pairwise distinct.

## References

* [M. Anthony, P. L. Bartlett, *Neural Network Learning: Theoretical
  Foundations*][AnthonyBartlett1999]
-/

public section

namespace Cslib.MachineLearning.PACLearning

variable {α : Type*}

/-- A real-valued function class `H` *pseudo-shatters* points `x : Fin d → α` with real
thresholds `θ : Fin d → ℝ` if every binary threshold pattern `b : Fin d → Bool` is realized
by `i ↦ decide (θ i ≤ h (x i))` for some `h ∈ H`
[AnthonyBartlett1999, §11.2, Definition 11.1, p. 152]. -/
@[expose] def PseudoShatters (H : Set (α → ℝ)) {d : ℕ} (x : Fin d → α) (θ : Fin d → ℝ) : Prop :=
  ∀ b : Fin d → Bool, ∃ h ∈ H, ∀ i : Fin d, decide (θ i ≤ h (x i)) = b i

/-- Pollard's *pseudo-dimension* (VC-subgraph dimension) of a real-valued function class
`H : Set (α → ℝ)`, valued in `ℕ∞`
[AnthonyBartlett1999, §11.2, Definition 11.2, pp. 152–153]. -/
noncomputable def pseudoDim (H : Set (α → ℝ)) : ℕ∞ :=
  ⨆ (d : ℕ) (_ : ∃ (x : Fin d → α) (θ : Fin d → ℝ), PseudoShatters H x θ), (d : ℕ∞)

/-- The binary subgraph (threshold-indicator) concept class
`{(a, t) ↦ decide (t ≤ h a) | h ∈ H}` on `α × ℝ`. -/
@[expose] noncomputable def subgraphClass (H : Set (α → ℝ)) : ConceptClass (α × ℝ) Bool :=
  (fun h (p : α × ℝ) => decide (p.snd ≤ h p.fst)) '' H

/-- Every pseudo-shattered `d`-tuple gives a lower bound `d ≤ pseudoDim H`. -/
theorem PseudoShatters.le_pseudoDim {H : Set (α → ℝ)} {d : ℕ}
    {x : Fin d → α} {θ : Fin d → ℝ} (h : PseudoShatters H x θ) :
    (d : ℕ∞) ≤ pseudoDim H :=
  le_iSup₂_of_le d ⟨x, θ, h⟩ le_rfl

/-- Upper-bound characterization of `pseudoDim`. -/
theorem pseudoDim_le_iff {H : Set (α → ℝ)} {m : ℕ∞} :
    pseudoDim H ≤ m ↔
      ∀ (d : ℕ) (x : Fin d → α) (θ : Fin d → ℝ), PseudoShatters H x θ → (d : ℕ∞) ≤ m := by
  simp only [pseudoDim, iSup₂_le_iff, forall_exists_index]

/-- `pseudoDim` is monotone in the function class. -/
theorem pseudoDim_mono {H H' : Set (α → ℝ)} (hsub : H ⊆ H') :
    pseudoDim H ≤ pseudoDim H' :=
  pseudoDim_le_iff.mpr fun _ _ _ hx =>
    PseudoShatters.le_pseudoDim fun b => let ⟨h, hh, hb⟩ := hx b; ⟨h, hsub hh, hb⟩

/-- A class has infinite pseudo-dimension iff it pseudo-shatters tuples of every finite size. -/
theorem pseudoDim_eq_top_iff {H : Set (α → ℝ)} :
    pseudoDim H = ⊤ ↔
      ∀ d : ℕ, ∃ (x : Fin d → α) (θ : Fin d → ℝ), PseudoShatters H x θ := by
  constructor
  · intro htop d
    rcases d with _ | d
    · have hlt : (0 : ℕ∞) < pseudoDim H := by simp [htop]
      simp only [pseudoDim, lt_iSup_iff] at hlt
      obtain ⟨_, ⟨_, _, hk⟩, -⟩ := hlt
      obtain ⟨h, hh, -⟩ := hk fun _ => false
      exact ⟨Fin.elim0, Fin.elim0, fun _ => ⟨h, hh, fun i => i.elim0⟩⟩
    · have hlt : (d : ℕ∞) < pseudoDim H := htop ▸ ENat.natCast_lt_top d
      simp only [pseudoDim, lt_iSup_iff] at hlt
      obtain ⟨k, ⟨x, θ, hk⟩, hdk⟩ := hlt
      let emb : Fin (d + 1) → Fin k := Fin.castLE (Nat.succ_le_of_lt (Nat.cast_lt.mp hdk))
      refine ⟨x ∘ emb, θ ∘ emb, fun b => ?_⟩
      obtain ⟨f, hf, hfb⟩ := hk fun j => if h : j.val < d + 1 then b ⟨j.val, h⟩ else false
      exact ⟨f, hf, fun i => by simpa [emb, i.isLt] using hfb (emb i)⟩
  · intro h
    by_contra hne
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne
    obtain ⟨_, _, hsh⟩ := h (d + 1)
    exact Nat.not_succ_le_self d (Nat.cast_le.mp (hd ▸ hsh.le_pseudoDim))

/-- Weak (`θ i ≤ h (x i)` versus `h (x i) < θ i`) and strict bilateral (`θ i < h (x i)` versus
`h (x i) < θ i`) pseudo-shattering admit threshold witnesses on the exact same tuples `x`. -/
theorem exists_pseudoShatters_iff_strict {H : Set (α → ℝ)} {d : ℕ} (x : Fin d → α) :
    (∃ θ : Fin d → ℝ, PseudoShatters H x θ) ↔
      ∃ θ : Fin d → ℝ, ∀ b : Fin d → Bool, ∃ h ∈ H, ∀ i : Fin d,
        (b i = true → θ i < h (x i)) ∧ (b i = false → h (x i) < θ i) := by
  classical
  constructor
  · rintro ⟨θ, hθ⟩
    choose f hf hfb using hθ
    let falses (i : Fin d) : Finset (Fin d → Bool) :=
      Finset.univ.filter fun b => b i = false
    have hne (i : Fin d) : (falses i).Nonempty :=
      ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let supFalse (i : Fin d) : ℝ := (falses i).sup' (hne i) fun b => f b (x i)
    refine ⟨fun i => (supFalse i + θ i) / 2, fun b => ⟨f b, hf b, fun i => ?_⟩⟩
    have hsup_lt : supFalse i < θ i := (Finset.sup'_lt_iff (hne i)).mpr fun b' hb' => by
      have := hfb b' i
      rwa [(Finset.mem_filter.mp hb').right, decide_eq_false_iff_not, not_le] at this
    refine ⟨fun hbi => ?_, fun hbi => ?_⟩
    · have hge : θ i ≤ f b (x i) := by simpa [hbi] using hfb b i
      linarith
    · have hle : f b (x i) ≤ supFalse i :=
        Finset.le_sup' (fun b' => f b' (x i)) (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbi⟩)
      linarith
  · rintro ⟨θ, hθ⟩
    refine ⟨θ, fun b => ?_⟩
    obtain ⟨h, hh, hhb⟩ := hθ b
    refine ⟨h, hh, fun i => ?_⟩
    cases hbi : b i
    · exact decide_eq_false (not_le_of_gt ((hhb i).right hbi))
    · exact decide_eq_true (le_of_lt ((hhb i).left hbi))

/-- Points in a pseudo-shattered tuple are pairwise distinct. -/
theorem PseudoShatters.injective {H : Set (α → ℝ)} {d : ℕ}
    {x : Fin d → α} {θ : Fin d → ℝ} (h : PseudoShatters H x θ) :
    Function.Injective x := by
  classical
  have hord : ∀ {u v : Fin d}, x u = x v → u ≠ v → ¬ θ u ≤ θ v := fun {u v} hxv huv hle => by
    obtain ⟨f, -, hfb⟩ := h fun k => decide (k = v)
    have hu : f (x u) < θ u := by
      have := hfb u
      simpa [huv] using this
    have hv : θ v ≤ f (x v) := by simpa using hfb v
    rw [hxv] at hu
    linarith
  intro i j hij
  by_contra hne
  exact (le_total (θ i) (θ j)).elim (hord hij hne) (hord hij.symm (Ne.symm hne))

/-- Pollard's pseudo-dimension coincides with the Vapnik–Chervonenkis dimension (`evcDim`) of
the binary subgraph class `subgraphClass H`
[AnthonyBartlett1999, §11.2, p. 153]. -/
theorem pseudoDim_eq_evcDim_subgraphClass (H : Set (α → ℝ)) :
    pseudoDim H = evcDim (subgraphClass H) := by
  classical
  apply le_antisymm
  · refine pseudoDim_le_iff.mpr fun d x θ hsh => ?_
    have hinj : Function.Injective (fun i : Fin d => (x i, θ i)) :=
      fun _ _ heq => hsh.injective (congrArg Prod.fst heq)
    let W : Finset (α × ℝ) := Finset.univ.image fun i : Fin d => (x i, θ i)
    have hW : SetShatters (subgraphClass H) (W : Set (α × ℝ)) := fun U hU => by
      obtain ⟨h, hh, hhb⟩ := hsh fun i => decide ((x i, θ i) ∈ U)
      refine ⟨fun p => decide (p.snd ≤ h p.fst), ⟨h, hh, rfl⟩, ?_⟩
      ext p
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe,
        W, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hp, i, hi⟩ => by subst hi; simpa [hhb i] using hp, fun hpU => ?_⟩
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hU hpU))
      subst hi
      exact ⟨by simpa [hpU] using hhb i, i, rfl⟩
    have hcard : W.card = d := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact hcard ▸ hW.card_le_evcDim
  · refine evcDim_le_iff.mpr fun W hW => ?_
    let e : Fin W.card ≃ ↥W := (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
    have hsh : PseudoShatters H (fun i => (e i).val.fst) (fun i => (e i).val.snd) := fun b => by
      let U : Set (α × ℝ) := {p ∈ (W : Set (α × ℝ)) | ∃ i, (e i).val = p ∧ b i = true}
      obtain ⟨_, ⟨h, hh, rfl⟩, hhU⟩ := hW U fun _ hp => hp.left
      refine ⟨h, hh, fun i => ?_⟩
      have hmem : decide ((e i).val.snd ≤ h (e i).val.fst) = true ↔ (e i).val ∈ U := by
        simpa [(e i).property] using congrArg ((e i).val ∈ ·) hhU
      have hbi : (e i).val ∈ U ↔ b i = true :=
        ⟨fun ⟨_, _, hj, hbj⟩ => (e.injective (Subtype.ext hj)) ▸ hbj,
          fun hbi => ⟨(e i).property, i, rfl, hbi⟩⟩
      rw [hbi] at hmem
      exact Bool.eq_iff_iff.mpr hmem
    exact hsh.le_pseudoDim

end Cslib.MachineLearning.PACLearning
