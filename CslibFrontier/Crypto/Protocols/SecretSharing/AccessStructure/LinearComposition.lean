/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SpanProgram.Composition
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
public import CslibFrontier.Crypto.Protocols.SecretSharing.BenalohLeichter
public import CslibFrontier.Crypto.Protocols.SecretSharing.Massey
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform.Translate
import Mathlib.Algebra.BigOperators.Fin

/-!
# Distributional MSP Composition, Constructive Recombination, and Formula Compilation

This module upgrades the algebraic monotone span program combinators
`MonotoneSpanProgram.{singleton, or, and}`
(`CslibFrontier/Computability/Circuit/SpanProgram/Composition.lean`) and their access-structure
bridges (`CslibFrontier/Crypto/Protocols/SecretSharing/Massey.lean`) to exact `PMF`-level
distributional composition laws, explicit constructive (zero-`Classical.choose`) recombination
combinators, and monotone Boolean formula (`PosFormula n`) compilation with exact distributional
equivalence to `BenalohLeichter` over any finite field (including `ZMod 2`), as a step toward
#5684.

## Scope

* **Distributional OR / AND composition:** Over any finite field `F`, under uniform randomness
  `uniformOfFintype`, sharing `secret` with `P₁.or P₂` decomposes (via `linearOrSharesEquiv` /
  `linearOrViewEquiv`) into independent sharings of `secret` under `P₁` and `P₂`
  (`shareDist_linearUniform_or`, `viewDist_linearUniform_or`, with block marginals
  `viewDist_linearUniform_or_fst`, `viewDist_linearUniform_or_snd`). Sharing `secret` with
  `P₁.and P₂` decomposes (via `linearAndSharesEquiv` / `linearAndViewEquiv`) into sampling a uniform
  additive mask `rSplit ← uniformOfFintype F` and independently sharing `secret - rSplit` under `P₁`
  and `rSplit` under `P₂` (`shareDist_linearUniform_and`, `viewDist_linearUniform_and`), so each
  individual block marginal is completely independent of `secret` even for coalitions authorized in
  one factor (`viewDist_linearUniform_and_fst`, `viewDist_linearUniform_and_snd`).
* **Constructive recombination (no `Classical.choose`):** `recombWeightsSingleton`,
  `recombWeightsOrLeft`, `recombWeightsOrRight`, and `recombWeightsAnd` propagate explicit
  row-weight witnesses through `singleton`, `or`, and `and`, yielding a fully constructive linear
  recombiner `PosFormula.recombWeights` / `PosFormula.reconstruct` for arbitrary monotone Boolean
  formulas over any field (with no minimum field-size condition, unlike Vandermonde threshold
  compilation in `ThresholdFormula.lean`).
* **Exact distributional equivalence with Benaloh–Leichter:** `PosFormula.toMonotoneSpanProgram`
  compiles `φ : PosFormula n` into an MSP of exact per-party row count `φ.partyLeafCount p`,
  total row count `φ.leafSize`, and auxiliary randomness dimension `φ.numAnd`. Over any finite
  field `F`, `shareDist_toMonotoneSpanProgram_eq_benalohLeichter` and
  `viewDist_toMonotoneSpanProgram_eq_benalohLeichter` prove exact `PMF` equality with
  `BenalohLeichter.uniformScheme φ F`, and `reconstruct_toMonotoneSpanProgram_eq_benalohLeichter`
  identifies their deterministic combiners on every authorized coalition.
* **Primary sources & efficiency:** `[BonehShoup2023]` locators follow
  `CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Linear.lean`
  (Construction 22.2, pp. 978–982). Primary-source theorem/section/page locators for Karchmer and
  Wigderson (1993) and Benaloh and Leichter (1988) are not verified here, and no uniform Turing
  machine or Word-RAM efficiency certificates (#5293) are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.linearOrSharesEquiv`,
  `Cslib.Crypto.Protocols.SecretSharing.linearOrViewEquiv`,
  `Cslib.Crypto.Protocols.SecretSharing.linearAndSharesEquiv`,
  `Cslib.Crypto.Protocols.SecretSharing.linearAndViewEquiv`: canonical block-splitting equivalences
  for full shares and coalition views of `P₁.or P₂` and `P₁.and P₂`.
* `Cslib.Crypto.Protocols.SecretSharing.recombWeightsSingleton`,
  `Cslib.Crypto.Protocols.SecretSharing.recombWeightsOrLeft`,
  `Cslib.Crypto.Protocols.SecretSharing.recombWeightsOrRight`,
  `Cslib.Crypto.Protocols.SecretSharing.recombWeightsAnd`: constructive row-weight combinators.
* `Cslib.Circuits.Boolean.PosFormula.toMonotoneSpanProgram`: recursive MSP compiler for
  constant-free monotone Boolean formulas over any field `F`.
* `Cslib.Circuits.Boolean.PosFormula.recombWeights`,
  `Cslib.Circuits.Boolean.PosFormula.reconstruct`,
  `Cslib.Circuits.Boolean.PosFormula.linearUniformAccessScheme`: constructive linear recombination
  and `AccessScheme` for compiled monotone Boolean formulas.
* `Cslib.Crypto.Protocols.SecretSharing.posFormulaShareEquiv`,
  `Cslib.Crypto.Protocols.SecretSharing.posFormulaKeyEquiv`: canonical share and randomness
  bijections between `φ.toMonotoneSpanProgram F` and `BenalohLeichter`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.shareDist_linearUniform_or`,
  `Cslib.Crypto.Protocols.SecretSharing.viewDist_linearUniform_or`,
  `Cslib.Crypto.Protocols.SecretSharing.viewDist_linearUniform_or_fst`,
  `Cslib.Crypto.Protocols.SecretSharing.viewDist_linearUniform_or_snd`: exact product distribution
  and marginals for uniform MSP OR-composition.
* `Cslib.Crypto.Protocols.SecretSharing.shareDist_linearUniform_and`,
  `Cslib.Crypto.Protocols.SecretSharing.viewDist_linearUniform_and`,
  `Cslib.Crypto.Protocols.SecretSharing.viewDist_linearUniform_and_fst`,
  `Cslib.Crypto.Protocols.SecretSharing.viewDist_linearUniform_and_snd`: exact additive-mask
  distribution and secret-independent block marginals for uniform MSP AND-composition.
* `Cslib.Crypto.Protocols.SecretSharing.sum_vecMul_recombWeightsSingleton`,
  `Cslib.Crypto.Protocols.SecretSharing.sum_vecMul_recombWeightsOrLeft`,
  `Cslib.Crypto.Protocols.SecretSharing.sum_vecMul_recombWeightsOrRight`,
  `Cslib.Crypto.Protocols.SecretSharing.sum_vecMul_recombWeightsAnd`,
  `Cslib.Crypto.Protocols.SecretSharing.sum_dotProduct_recombWeightsAnd_eq_add`: correctness of
  the constructive recombination combinators.
* `Cslib.Circuits.Boolean.PosFormula.rowDim_toMonotoneSpanProgram`,
  `Cslib.Circuits.Boolean.PosFormula.sum_rowDim_toMonotoneSpanProgram`,
  `Cslib.Circuits.Boolean.PosFormula.tailDim_toMonotoneSpanProgram`,
  `Cslib.Circuits.Boolean.PosFormula.accepts_toMonotoneSpanProgram_iff`,
  `Cslib.Circuits.Boolean.PosFormula.accessStructure_toMonotoneSpanProgram`: dimensions and exact
  access structure of `PosFormula.toMonotoneSpanProgram`.
* `Cslib.Circuits.Boolean.PosFormula.sum_vecMul_recombWeights`,
  `Cslib.Circuits.Boolean.PosFormula.reconstruct_linearShare`: constructive linear reconstruction
  for `PosFormula.toMonotoneSpanProgram`.
* `Cslib.Crypto.Protocols.SecretSharing.posFormulaShareEquiv_linearShare`,
  `Cslib.Crypto.Protocols.SecretSharing.shareDist_toMonotoneSpanProgram_eq_benalohLeichter`,
  `Cslib.Crypto.Protocols.SecretSharing.viewDist_toMonotoneSpanProgram_eq_benalohLeichter`,
  `Cslib.Crypto.Protocols.SecretSharing.reconstruct_toMonotoneSpanProgram_eq_benalohLeichter`:
  pointwise, distributional (`PMF`), and combiner equivalence between MSP formula compilation and
  `BenalohLeichter`.

## References

* [BonehShoup2023] Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, v0.6,
  Section 22.5.2, Construction 22.2, pp. 978–982.
* M. Karchmer and A. Wigderson, *On Span Programs*, Proceedings of Structure in Complexity Theory,
  pp. 102–111, 1993 (locator not verified).
* J. Benaloh and J. Leichter, *Generalized Secret Sharing and Monotone Functions*, CRYPTO 1988,
  LNCS 403, pp. 27–35 (locator not verified).
-/

public section

open scoped Matrix

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability Cslib.Probability.PMF

/-! ### Block-splitting equivalences and distributional OR / AND composition -/

section DistributionalComposition

variable {F Party : Type*} [Field F]

/-- Canonical splitting equivalence between a full share profile of `P₁.or P₂` and a pair of
share profiles for `P₁` and `P₂`. -/
@[expose] def linearOrSharesEquiv (P₁ P₂ : MonotoneSpanProgram F Party) :
    ((i : Party) → LinearShare (P₁.or P₂) i) ≃
      ((i : Party) → LinearShare P₁ i) × ((i : Party) → LinearShare P₂ i) where
  toFun sh :=
    (fun i r₁ => sh i (finSumFinEquiv (Sum.inl r₁)),
      fun i r₂ => sh i (finSumFinEquiv (Sum.inr r₂)))
  invFun p i r :=
    match finSumFinEquiv.symm r with
    | Sum.inl r₁ => p.fst i r₁
    | Sum.inr r₂ => p.snd i r₂
  left_inv sh := funext fun i => funext fun r => by
    rcases finSumFinEquiv.surjective r with ⟨r₁ | r₂, rfl⟩ <;> simp
  right_inv p := Prod.ext
    (funext fun i => funext fun r₁ => by simp)
    (funext fun i => funext fun r₂ => by simp)

/-- Canonical splitting equivalence between a coalition view of `P₁.or P₂` and a pair of coalition
views for `P₁` and `P₂`. -/
@[expose] def linearOrViewEquiv (P₁ P₂ : MonotoneSpanProgram F Party) (s : Finset Party) :
    ((i : s) → LinearShare (P₁.or P₂) i.val) ≃
      ((i : s) → LinearShare P₁ i.val) × ((i : s) → LinearShare P₂ i.val) where
  toFun v :=
    (fun i r₁ => v i (finSumFinEquiv (Sum.inl r₁)),
      fun i r₂ => v i (finSumFinEquiv (Sum.inr r₂)))
  invFun p i r :=
    match finSumFinEquiv.symm r with
    | Sum.inl r₁ => p.fst i r₁
    | Sum.inr r₂ => p.snd i r₂
  left_inv v := funext fun i => funext fun r => by
    rcases finSumFinEquiv.surjective r with ⟨r₁ | r₂, rfl⟩ <;> simp
  right_inv p := Prod.ext
    (funext fun i => funext fun r₁ => by simp)
    (funext fun i => funext fun r₂ => by simp)

/-- Canonical splitting equivalence between a full share profile of `P₁.and P₂` and a pair of
share profiles for `P₁` and `P₂`. -/
@[expose] def linearAndSharesEquiv (P₁ P₂ : MonotoneSpanProgram F Party) :
    ((i : Party) → LinearShare (P₁.and P₂) i) ≃
      ((i : Party) → LinearShare P₁ i) × ((i : Party) → LinearShare P₂ i) where
  toFun sh :=
    (fun i r₁ => sh i (finSumFinEquiv (Sum.inl r₁)),
      fun i r₂ => sh i (finSumFinEquiv (Sum.inr r₂)))
  invFun p i r :=
    match finSumFinEquiv.symm r with
    | Sum.inl r₁ => p.fst i r₁
    | Sum.inr r₂ => p.snd i r₂
  left_inv sh := funext fun i => funext fun r => by
    rcases finSumFinEquiv.surjective r with ⟨r₁ | r₂, rfl⟩ <;> simp
  right_inv p := Prod.ext
    (funext fun i => funext fun r₁ => by simp)
    (funext fun i => funext fun r₂ => by simp)

/-- Canonical splitting equivalence between a coalition view of `P₁.and P₂` and a pair of coalition
views for `P₁` and `P₂`. -/
@[expose] def linearAndViewEquiv (P₁ P₂ : MonotoneSpanProgram F Party) (s : Finset Party) :
    ((i : s) → LinearShare (P₁.and P₂) i.val) ≃
      ((i : s) → LinearShare P₁ i.val) × ((i : s) → LinearShare P₂ i.val) where
  toFun v :=
    (fun i r₁ => v i (finSumFinEquiv (Sum.inl r₁)),
      fun i r₂ => v i (finSumFinEquiv (Sum.inr r₂)))
  invFun p i r :=
    match finSumFinEquiv.symm r with
    | Sum.inl r₁ => p.fst i r₁
    | Sum.inr r₂ => p.snd i r₂
  left_inv v := funext fun i => funext fun r => by
    rcases finSumFinEquiv.surjective r with ⟨r₁ | r₂, rfl⟩ <;> simp
  right_inv p := Prod.ext
    (funext fun i => funext fun r₁ => by simp)
    (funext fun i => funext fun r₂ => by simp)

private def linearKeyOrEquiv (P₁ P₂ : MonotoneSpanProgram F Party) :
    (LinearKey P₁ × LinearKey P₂) ≃ LinearKey (P₁.or P₂) where
  toFun p := Fin.append p.fst p.snd
  invFun k :=
    (fun j₁ => k (Fin.castAdd P₂.tailDim j₁), fun j₂ => k (Fin.natAdd P₁.tailDim j₂))
  left_inv p := Prod.ext (funext fun j₁ => by simp) (funext fun j₂ => by simp)
  right_inv k := funext fun j => Fin.addCases (fun _ => by simp) (fun _ => by simp) j

private def linearKeyAndEquiv (P₁ P₂ : MonotoneSpanProgram F Party) :
    (F × (LinearKey P₁ × LinearKey P₂)) ≃ LinearKey (P₁.and P₂) where
  toFun p := Fin.cons (α := fun _ => F) p.fst (Fin.append p.snd.fst p.snd.snd)
  invFun (k : Fin ((P₁.tailDim + P₂.tailDim) + 1) → F) :=
    (k 0, (linearKeyOrEquiv P₁ P₂).symm (Fin.tail k))
  left_inv p := Prod.ext (by simp) ((linearKeyOrEquiv P₁ P₂).left_inv p.snd)
  right_inv (k : Fin ((P₁.tailDim + P₂.tailDim) + 1) → F) := by
    have htail : Fin.append ((linearKeyOrEquiv P₁ P₂).symm (Fin.tail k)).fst
        ((linearKeyOrEquiv P₁ P₂).symm (Fin.tail k)).snd = Fin.tail k :=
      (linearKeyOrEquiv P₁ P₂).right_inv (Fin.tail k)
    change Fin.cons (α := fun _ => F) (k 0) _ = k
    rw [htail]
    exact Fin.cons_self_tail k

variable [Fintype F]

/-- **Distributional OR-composition (full shares):** under uniform randomness, the share
distribution of `P₁.or P₂` (split into left and right blocks) is the exact independent product of
the uniform share distributions of `P₁` and `P₂` on the same `secret`. -/
theorem shareDist_linearUniform_or (P₁ P₂ : MonotoneSpanProgram F Party) (secret : F) :
    ((linearUniformAccessScheme (P₁.or P₂)).shareDist
        (uniformOfFintype (LinearKey (P₁.or P₂))) secret).map (linearOrSharesEquiv P₁ P₂) =
      ((linearUniformAccessScheme P₁).shareDist (uniformOfFintype (LinearKey P₁)) secret).bind
        fun sh₁ =>
          ((linearUniformAccessScheme P₂).shareDist (uniformOfFintype (LinearKey P₂)) secret).map
            fun sh₂ => (sh₁, sh₂) := by
  simp only [AccessScheme.shareDist, linearUniformAccessScheme, linearAccessScheme,
    AccessScheme.monoSources, PMF.bind_map, Function.comp_def]
  have hrhs :
      ((uniformOfFintype (LinearKey P₁)).bind fun k₁ =>
          ((uniformOfFintype (LinearKey P₂)).map fun k₂ => linearShare P₂ k₂ secret).map
            fun sh₂ => (linearShare P₁ k₁ secret, sh₂)) =
        (uniformOfFintype (LinearKey P₁ × LinearKey P₂)).map fun p =>
          (linearShare P₁ p.fst secret, linearShare P₂ p.snd secret) := by
    simp_rw [PMF.map_comp]
    exact uniformOfFintype_bind_map _
  rw [hrhs, PMF.map_comp, ← uniformOfFintype_map_equiv (linearKeyOrEquiv P₁ P₂), PMF.map_comp]
  congr 1
  funext ⟨k₁, k₂⟩
  exact Prod.ext
    (funext fun i => funext fun r₁ => linearShare_or_inl P₁ P₂ k₁ k₂ secret i r₁)
    (funext fun i => funext fun r₂ => linearShare_or_inr P₁ P₂ k₁ k₂ secret i r₂)

/-- **Distributional OR-composition (coalition views):** under uniform randomness, coalition `s`'s
view of `P₁.or P₂` (split into left and right blocks) is the exact independent product of `s`'s
views of `P₁` and `P₂` on the same `secret`. -/
theorem viewDist_linearUniform_or (P₁ P₂ : MonotoneSpanProgram F Party) (s : Finset Party)
    (secret : F) :
    ((linearUniformAccessScheme (P₁.or P₂)).viewDist
        (uniformOfFintype (LinearKey (P₁.or P₂))) s secret).map (linearOrViewEquiv P₁ P₂ s) =
      ((linearUniformAccessScheme P₁).viewDist (uniformOfFintype (LinearKey P₁)) s secret).bind
        fun v₁ =>
          ((linearUniformAccessScheme P₂).viewDist (uniformOfFintype (LinearKey P₂)) s secret).map
            fun v₂ => (v₁, v₂) := by
  have h := congrArg (PMF.map fun p : ((i : Party) → LinearShare P₁ i) ×
      ((i : Party) → LinearShare P₂ i) => (fun i : s => p.fst i.val, fun i : s => p.snd i.val))
    (shareDist_linearUniform_or P₁ P₂ secret)
  simp only [AccessScheme.viewDist, AccessStructure.viewDistOf, AccessScheme.shareDist,
    PMF.map_bind, PMF.bind_map, Function.comp_def] at h ⊢
  rw [PMF.map_comp, PMF.map_comp] at h
  rw [PMF.map_comp]
  have hinner : ∀ k₁ : LinearKey P₁,
      ((((uniformOfFintype (LinearKey P₂)).map fun k₂ =>
          (linearUniformAccessScheme P₂).share k₂ secret).map
            fun sh₂ => ((linearUniformAccessScheme P₁).share k₁ secret, sh₂)).map
            fun p : ((i : Party) → LinearShare P₁ i) ×
                ((i : Party) → LinearShare P₂ i) =>
              (fun i : s => p.fst i.val, fun i : s => p.snd i.val)) =
        (((uniformOfFintype (LinearKey P₂)).map fun k₂ (i : s) =>
          (linearUniformAccessScheme P₂).share k₂ secret i.val).map
            fun v₂ => (fun i : s => (linearUniformAccessScheme P₁).share k₁ secret i.val, v₂)) :=
    fun _ => by rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
  simp_rw [hinner] at h
  exact h

/-- Left-block marginal of a uniform `P₁.or P₂` coalition view equals `P₁`'s view of `secret`. -/
theorem viewDist_linearUniform_or_fst (P₁ P₂ : MonotoneSpanProgram F Party) (s : Finset Party)
    (secret : F) :
    ((linearUniformAccessScheme (P₁.or P₂)).viewDist
        (uniformOfFintype (LinearKey (P₁.or P₂))) s secret).map
        (fun v => (linearOrViewEquiv P₁ P₂ s v).fst) =
      (linearUniformAccessScheme P₁).viewDist (uniformOfFintype (LinearKey P₁)) s secret := by
  have h := congrArg (PMF.map Prod.fst) (viewDist_linearUniform_or P₁ P₂ s secret)
  rw [PMF.map_comp] at h
  simp only [PMF.map_bind, Function.comp_def] at h
  have hinner : ∀ v₁ : (i : s) → LinearShare P₁ i.val,
      (((linearUniformAccessScheme P₂).viewDist (uniformOfFintype (LinearKey P₂)) s secret).map
          (fun v₂ => (v₁, v₂))).map Prod.fst = PMF.pure v₁ := fun v₁ => by
    rw [PMF.map_comp]
    exact PMF.map_const _ v₁
  simpa only [hinner, PMF.bind_pure] using h

/-- Right-block marginal of a uniform `P₁.or P₂` coalition view equals `P₂`'s view of `secret`. -/
theorem viewDist_linearUniform_or_snd (P₁ P₂ : MonotoneSpanProgram F Party) (s : Finset Party)
    (secret : F) :
    ((linearUniformAccessScheme (P₁.or P₂)).viewDist
        (uniformOfFintype (LinearKey (P₁.or P₂))) s secret).map
        (fun v => (linearOrViewEquiv P₁ P₂ s v).snd) =
      (linearUniformAccessScheme P₂).viewDist (uniformOfFintype (LinearKey P₂)) s secret := by
  have h := congrArg (PMF.map Prod.snd) (viewDist_linearUniform_or P₁ P₂ s secret)
  rw [PMF.map_comp] at h
  simp only [PMF.map_bind, Function.comp_def] at h
  have hinner : ∀ v₁ : (i : s) → LinearShare P₁ i.val,
      (((linearUniformAccessScheme P₂).viewDist (uniformOfFintype (LinearKey P₂)) s secret).map
          (fun v₂ => (v₁, v₂))).map Prod.snd =
        (linearUniformAccessScheme P₂).viewDist (uniformOfFintype (LinearKey P₂)) s secret :=
    fun _ => by rw [PMF.map_comp]; exact PMF.map_id _
  simpa only [hinner, PMF.bind_const] using h

/-- **Distributional AND-composition (full shares):** under uniform randomness, the share
distribution of `P₁.and P₂` (split into left and right blocks) equals sampling a uniform mask
`rSplit ← uniformOfFintype F` and independently sharing `secret - rSplit` under `P₁` and `rSplit`
under `P₂`. -/
theorem shareDist_linearUniform_and (P₁ P₂ : MonotoneSpanProgram F Party) (secret : F) :
    ((linearUniformAccessScheme (P₁.and P₂)).shareDist
        (uniformOfFintype (LinearKey (P₁.and P₂))) secret).map (linearAndSharesEquiv P₁ P₂) =
      (uniformOfFintype F).bind fun rSplit =>
        ((linearUniformAccessScheme P₁).shareDist
            (uniformOfFintype (LinearKey P₁)) (secret - rSplit)).bind fun sh₁ =>
          ((linearUniformAccessScheme P₂).shareDist
              (uniformOfFintype (LinearKey P₂)) rSplit).map fun sh₂ => (sh₁, sh₂) := by
  simp only [AccessScheme.shareDist, linearUniformAccessScheme, linearAccessScheme,
    AccessScheme.monoSources, PMF.bind_map, Function.comp_def]
  have hinner : ∀ rSplit : F,
      ((uniformOfFintype (LinearKey P₁)).bind fun k₁ =>
          ((uniformOfFintype (LinearKey P₂)).map fun k₂ => linearShare P₂ k₂ rSplit).map
            fun sh₂ => (linearShare P₁ k₁ (secret - rSplit), sh₂)) =
        (uniformOfFintype (LinearKey P₁ × LinearKey P₂)).map fun p =>
          (linearShare P₁ p.fst (secret - rSplit), linearShare P₂ p.snd rSplit) := fun rSplit => by
    simp_rw [PMF.map_comp]
    exact uniformOfFintype_bind_map _
  simp_rw [hinner]
  rw [PMF.map_comp, uniformOfFintype_bind_map,
    ← uniformOfFintype_map_equiv (linearKeyAndEquiv P₁ P₂), PMF.map_comp]
  congr 1
  funext ⟨rSplit, k₁, k₂⟩
  exact Prod.ext
    (funext fun i => funext fun r₁ => linearShare_and_inl P₁ P₂ rSplit k₁ k₂ secret i r₁)
    (funext fun i => funext fun r₂ => linearShare_and_inr P₁ P₂ rSplit k₁ k₂ secret i r₂)

/-- **Distributional AND-composition (coalition views):** under uniform randomness, coalition `s`'s
view of `P₁.and P₂` (split into left and right blocks) equals sampling a uniform mask `rSplit` and
taking the independent pair of `s`'s views of `secret - rSplit` under `P₁` and `rSplit` under
`P₂`. -/
theorem viewDist_linearUniform_and (P₁ P₂ : MonotoneSpanProgram F Party) (s : Finset Party)
    (secret : F) :
    ((linearUniformAccessScheme (P₁.and P₂)).viewDist
        (uniformOfFintype (LinearKey (P₁.and P₂))) s secret).map (linearAndViewEquiv P₁ P₂ s) =
      (uniformOfFintype F).bind fun rSplit =>
        ((linearUniformAccessScheme P₁).viewDist
            (uniformOfFintype (LinearKey P₁)) s (secret - rSplit)).bind fun v₁ =>
          ((linearUniformAccessScheme P₂).viewDist
              (uniformOfFintype (LinearKey P₂)) s rSplit).map fun v₂ => (v₁, v₂) := by
  have h := congrArg (PMF.map fun p : ((i : Party) → LinearShare P₁ i) ×
      ((i : Party) → LinearShare P₂ i) => (fun i : s => p.fst i.val, fun i : s => p.snd i.val))
    (shareDist_linearUniform_and P₁ P₂ secret)
  simp only [AccessScheme.viewDist, AccessStructure.viewDistOf, AccessScheme.shareDist,
    PMF.map_bind, PMF.bind_map, Function.comp_def] at h ⊢
  rw [PMF.map_comp, PMF.map_comp] at h
  rw [PMF.map_comp]
  have hinner : ∀ (rSplit : F) (k₁ : LinearKey P₁),
      ((((uniformOfFintype (LinearKey P₂)).map fun k₂ =>
          (linearUniformAccessScheme P₂).share k₂ rSplit).map
            fun sh₂ => ((linearUniformAccessScheme P₁).share k₁ (secret - rSplit), sh₂)).map
            fun p : ((i : Party) → LinearShare P₁ i) ×
                ((i : Party) → LinearShare P₂ i) =>
              (fun i : s => p.fst i.val, fun i : s => p.snd i.val)) =
        (((uniformOfFintype (LinearKey P₂)).map fun k₂ (i : s) =>
          (linearUniformAccessScheme P₂).share k₂ rSplit i.val).map
            fun v₂ => (fun i : s => (linearUniformAccessScheme P₁).share k₁ (secret - rSplit) i.val,
              v₂)) := fun _ _ => by
    rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
    rfl
  simp_rw [hinner] at h
  exact h

/-- **Left-block marginal secrecy of AND-composition:** for *every* coalition `s` (even one
authorized in `P₁`), the `P₁`-block marginal of `P₁.and P₂` equals `P₁`'s view of a uniformly
random secret and is therefore independent of `secret`. -/
theorem viewDist_linearUniform_and_fst (P₁ P₂ : MonotoneSpanProgram F Party) (s : Finset Party)
    (secret : F) :
    ((linearUniformAccessScheme (P₁.and P₂)).viewDist
        (uniformOfFintype (LinearKey (P₁.and P₂))) s secret).map
        (fun v => (linearAndViewEquiv P₁ P₂ s v).fst) =
      (uniformOfFintype F).bind fun u =>
        (linearUniformAccessScheme P₁).viewDist (uniformOfFintype (LinearKey P₁)) s u := by
  have h := congrArg (PMF.map Prod.fst) (viewDist_linearUniform_and P₁ P₂ s secret)
  rw [PMF.map_comp] at h
  simp only [PMF.map_bind, Function.comp_def] at h
  have hinner : ∀ (rSplit : F) (v₁ : (i : s) → LinearShare P₁ i.val),
      (((linearUniformAccessScheme P₂).viewDist (uniformOfFintype (LinearKey P₂)) s rSplit).map
          (fun v₂ => (v₁, v₂))).map Prod.fst = PMF.pure v₁ := fun _ v₁ => by
    rw [PMF.map_comp]
    exact PMF.map_const _ v₁
  simp only [hinner, PMF.bind_pure] at h
  exact h.trans (uniformOfFintype_bind_sub_left secret _)

/-- **Right-block marginal secrecy of AND-composition:** for *every* coalition `s` (even one
authorized in `P₂`), the `P₂`-block marginal of `P₁.and P₂` equals `P₂`'s view of a uniformly
random secret and is therefore independent of `secret`. -/
theorem viewDist_linearUniform_and_snd (P₁ P₂ : MonotoneSpanProgram F Party) (s : Finset Party)
    (secret : F) :
    ((linearUniformAccessScheme (P₁.and P₂)).viewDist
        (uniformOfFintype (LinearKey (P₁.and P₂))) s secret).map
        (fun v => (linearAndViewEquiv P₁ P₂ s v).snd) =
      (uniformOfFintype F).bind fun r =>
        (linearUniformAccessScheme P₂).viewDist (uniformOfFintype (LinearKey P₂)) s r := by
  have h := congrArg (PMF.map Prod.snd) (viewDist_linearUniform_and P₁ P₂ s secret)
  rw [PMF.map_comp] at h
  simp only [PMF.map_bind, Function.comp_def] at h
  have hinner : ∀ (rSplit : F) (v₁ : (i : s) → LinearShare P₁ i.val),
      (((linearUniformAccessScheme P₂).viewDist (uniformOfFintype (LinearKey P₂)) s rSplit).map
          (fun v₂ => (v₁, v₂))).map Prod.snd =
        (linearUniformAccessScheme P₂).viewDist (uniformOfFintype (LinearKey P₂)) s rSplit :=
    fun _ _ => by rw [PMF.map_comp]; exact PMF.map_id _
  simpa only [hinner, PMF.bind_const] using h

end DistributionalComposition

/-! ### Constructive recombination combinators (zero `Classical.choose`) -/

section RecombinationCombinators

variable {F Party : Type*} [Field F]

/-- Explicit unit row-weight family for `MonotoneSpanProgram.singleton F p`. -/
@[expose] def recombWeightsSingleton (F : Type*) [Field F] {Party : Type*} [DecidableEq Party]
    (p : Party) (s : Finset Party) (i : s) :
    Fin ((MonotoneSpanProgram.singleton F p).rowDim i.val) → F :=
  fun _ => 1

/-- Correctness of `recombWeightsSingleton` whenever `p ∈ s`. -/
theorem sum_vecMul_recombWeightsSingleton [DecidableEq Party] (p : Party) {s : Finset Party}
    (hp : p ∈ s) :
    ∑ i : s, Matrix.vecMul (recombWeightsSingleton F p s i)
        ((MonotoneSpanProgram.singleton F p).matrix i.val) =
      (MonotoneSpanProgram.singleton F p).target := by
  ext j
  have hj : j = 0 := by
    apply Fin.ext
    have := j.isLt
    simp only [MonotoneSpanProgram.singleton, Nat.zero_add, Fin.val_zero] at this ⊢
    omega
  subst hj
  simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, MonotoneSpanProgram.target,
    Pi.single_eq_same]
  rw [Finset.sum_eq_single ⟨p, hp⟩]
  · change ∑ r : Fin (if p = p then 1 else 0), _ = 1
    simp [recombWeightsSingleton, MonotoneSpanProgram.singleton]
  · intro i _ hne
    have hp' : i.val ≠ p := fun h => hne (Subtype.ext h)
    change ∑ r : Fin (if i.val = p then 1 else 0), _ = 0
    simp [hp']
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- Pad a `P₁` row-weight family by `0` on the `P₂` block for `P₁.or P₂`. -/
@[expose] def recombWeightsOrLeft (P₁ P₂ : MonotoneSpanProgram F Party) {s : Finset Party}
    (w₁ : (i : s) → Fin (P₁.rowDim i.val) → F) (i : s) :
    Fin ((P₁.or P₂).rowDim i.val) → F :=
  fun r => match finSumFinEquiv.symm r with
    | Sum.inl r₁ => w₁ i r₁
    | Sum.inr _ => 0

/-- Pad a `P₂` row-weight family by `0` on the `P₁` block for `P₁.or P₂`. -/
@[expose] def recombWeightsOrRight (P₁ P₂ : MonotoneSpanProgram F Party) {s : Finset Party}
    (w₂ : (i : s) → Fin (P₂.rowDim i.val) → F) (i : s) :
    Fin ((P₁.or P₂).rowDim i.val) → F :=
  fun r => match finSumFinEquiv.symm r with
    | Sum.inl _ => 0
    | Sum.inr r₂ => w₂ i r₂

/-- Combine `P₁` and `P₂` row-weight families into a single row-weight family for `P₁.and P₂`. -/
@[expose] def recombWeightsAnd (P₁ P₂ : MonotoneSpanProgram F Party) {s : Finset Party}
    (w₁ : (i : s) → Fin (P₁.rowDim i.val) → F)
    (w₂ : (i : s) → Fin (P₂.rowDim i.val) → F) (i : s) :
    Fin ((P₁.and P₂).rowDim i.val) → F :=
  fun r => match finSumFinEquiv.symm r with
    | Sum.inl r₁ => w₁ i r₁
    | Sum.inr r₂ => w₂ i r₂

private theorem sum_finAdd_split {m₁ m₂ : ℕ} (f : Fin (m₁ + m₂) → F) :
    ∑ r : Fin (m₁ + m₂), f r =
      (∑ r₁ : Fin m₁, f (finSumFinEquiv (Sum.inl r₁))) +
        (∑ r₂ : Fin m₂, f (finSumFinEquiv (Sum.inr r₂))) := by
  rw [← Fintype.sum_equiv finSumFinEquiv (fun x => f (finSumFinEquiv x)) f (fun _ => rfl),
    Fintype.sum_sum_type]

private theorem cons_append_zero_eq_single (m₁ m₂ : ℕ) :
    Fin.cons (α := fun _ => F) (1 : F) (Fin.append (0 : Fin m₁ → F) (0 : Fin m₂ → F)) =
      Pi.single (0 : Fin ((m₁ + m₂) + 1)) (1 : F) := by
  ext j
  induction j using Fin.cases with
  | zero => simp
  | succ j =>
      refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;> simp

private theorem fin_tail_target (P : MonotoneSpanProgram F Party) : Fin.tail P.target = 0 := by
  ext j
  simp [MonotoneSpanProgram.target, Fin.tail]

private theorem fin_tail_zero (m : ℕ) : Fin.tail (0 : Fin (m + 1) → F) = 0 := rfl

private theorem sum_vecMul_or_combine (P₁ P₂ : MonotoneSpanProgram F Party) {s : Finset Party}
    (w : (i : s) → Fin ((P₁.or P₂).rowDim i.val) → F)
    (w₁ : (i : s) → Fin (P₁.rowDim i.val) → F)
    (w₂ : (i : s) → Fin (P₂.rowDim i.val) → F)
    (hwl : ∀ i r₁, w i (finSumFinEquiv (Sum.inl r₁)) = w₁ i r₁)
    (hwr : ∀ i r₂, w i (finSumFinEquiv (Sum.inr r₂)) = w₂ i r₂) :
    ∑ i : s, Matrix.vecMul (w i) ((P₁.or P₂).matrix i.val) =
      Fin.cons (α := fun _ => F)
        ((∑ i : s, Matrix.vecMul (w₁ i) (P₁.matrix i.val)) 0 +
          (∑ i : s, Matrix.vecMul (w₂ i) (P₂.matrix i.val)) 0)
        (Fin.append (Fin.tail (∑ i : s, Matrix.vecMul (w₁ i) (P₁.matrix i.val)))
          (Fin.tail (∑ i : s, Matrix.vecMul (w₂ i) (P₂.matrix i.val)))) := by
  ext j
  simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
  have hterm : ∀ i : s,
      ∑ r : Fin ((P₁.or P₂).rowDim i.val), w i r * (P₁.or P₂).matrix i.val r j =
        (∑ r₁ : Fin (P₁.rowDim i.val),
            w₁ i r₁ * (P₁.or P₂).matrix i.val (finSumFinEquiv (Sum.inl r₁)) j) +
          (∑ r₂ : Fin (P₂.rowDim i.val),
            w₂ i r₂ * (P₁.or P₂).matrix i.val (finSumFinEquiv (Sum.inr r₂)) j) := fun i => by
    change ∑ r : Fin (P₁.rowDim i.val + P₂.rowDim i.val), _ = _
    rw [sum_finAdd_split]
    simp only [hwl, hwr]
  simp_rw [hterm, Finset.sum_add_distrib, MonotoneSpanProgram.or_matrix_inl,
    MonotoneSpanProgram.or_matrix_inr]
  clear hterm
  revert j
  dsimp only [MonotoneSpanProgram.or]
  intro j
  induction j using Fin.cases with
  | zero => simp
  | succ j =>
      refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
      · simp [Fin.tail, Matrix.vecMul, dotProduct]
      · simp [Fin.tail, Matrix.vecMul, dotProduct]

/-- Correctness of `recombWeightsOrLeft`: any valid `P₁` witness lifts to `P₁.or P₂`. -/
theorem sum_vecMul_recombWeightsOrLeft (P₁ P₂ : MonotoneSpanProgram F Party) {s : Finset Party}
    (w₁ : (i : s) → Fin (P₁.rowDim i.val) → F)
    (hw₁ : ∑ i : s, Matrix.vecMul (w₁ i) (P₁.matrix i.val) = P₁.target) :
    ∑ i : s, Matrix.vecMul (recombWeightsOrLeft P₁ P₂ w₁ i) ((P₁.or P₂).matrix i.val) =
      (P₁.or P₂).target := by
  have h := sum_vecMul_or_combine P₁ P₂ (recombWeightsOrLeft P₁ P₂ w₁) w₁ (fun _ => 0)
    (fun _ _ => by simp [recombWeightsOrLeft]) (fun _ _ => by simp [recombWeightsOrLeft])
  have hzero : ∑ i : s, Matrix.vecMul (0 : Fin (P₂.rowDim i.val) → F) (P₂.matrix i.val) = 0 := by
    simp
  rw [hw₁, hzero, fin_tail_target, fin_tail_zero] at h
  refine h.trans ?_
  simp only [MonotoneSpanProgram.target, Pi.single_eq_same, Pi.zero_apply, add_zero]
  exact cons_append_zero_eq_single (F := F) P₁.tailDim P₂.tailDim

/-- Correctness of `recombWeightsOrRight`: any valid `P₂` witness lifts to `P₁.or P₂`. -/
theorem sum_vecMul_recombWeightsOrRight (P₁ P₂ : MonotoneSpanProgram F Party) {s : Finset Party}
    (w₂ : (i : s) → Fin (P₂.rowDim i.val) → F)
    (hw₂ : ∑ i : s, Matrix.vecMul (w₂ i) (P₂.matrix i.val) = P₂.target) :
    ∑ i : s, Matrix.vecMul (recombWeightsOrRight P₁ P₂ w₂ i) ((P₁.or P₂).matrix i.val) =
      (P₁.or P₂).target := by
  have h := sum_vecMul_or_combine P₁ P₂ (recombWeightsOrRight P₁ P₂ w₂) (fun _ => 0) w₂
    (fun _ _ => by simp [recombWeightsOrRight]) (fun _ _ => by simp [recombWeightsOrRight])
  have hzero : ∑ i : s, Matrix.vecMul (0 : Fin (P₁.rowDim i.val) → F) (P₁.matrix i.val) = 0 := by
    simp
  rw [hzero, hw₂, fin_tail_target, fin_tail_zero] at h
  refine h.trans ?_
  simp only [MonotoneSpanProgram.target, Pi.single_eq_same, Pi.zero_apply, zero_add]
  exact cons_append_zero_eq_single (F := F) P₁.tailDim P₂.tailDim

/-- Correctness of `recombWeightsAnd`: valid `P₁` and `P₂` witnesses combine into a valid witness
for `P₁.and P₂`. -/
theorem sum_vecMul_recombWeightsAnd (P₁ P₂ : MonotoneSpanProgram F Party) {s : Finset Party}
    (w₁ : (i : s) → Fin (P₁.rowDim i.val) → F)
    (w₂ : (i : s) → Fin (P₂.rowDim i.val) → F)
    (hw₁ : ∑ i : s, Matrix.vecMul (w₁ i) (P₁.matrix i.val) = P₁.target)
    (hw₂ : ∑ i : s, Matrix.vecMul (w₂ i) (P₂.matrix i.val) = P₂.target) :
    ∑ i : s, Matrix.vecMul (recombWeightsAnd P₁ P₂ w₁ w₂ i) ((P₁.and P₂).matrix i.val) =
      (P₁.and P₂).target := by
  ext j
  simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
  have hterm : ∀ i : s,
      ∑ r : Fin ((P₁.and P₂).rowDim i.val),
          recombWeightsAnd P₁ P₂ w₁ w₂ i r * (P₁.and P₂).matrix i.val r j =
        (∑ r₁ : Fin (P₁.rowDim i.val),
            w₁ i r₁ * (P₁.and P₂).matrix i.val (finSumFinEquiv (Sum.inl r₁)) j) +
          (∑ r₂ : Fin (P₂.rowDim i.val),
            w₂ i r₂ * (P₁.and P₂).matrix i.val (finSumFinEquiv (Sum.inr r₂)) j) := fun i => by
    change ∑ r : Fin (P₁.rowDim i.val + P₂.rowDim i.val), _ = _
    rw [sum_finAdd_split]
    simp [recombWeightsAnd]
  simp_rw [hterm, Finset.sum_add_distrib, MonotoneSpanProgram.and_matrix_inl,
    MonotoneSpanProgram.and_matrix_inr]
  clear hterm
  change (∑ i : s, ∑ r₁ : Fin (P₁.rowDim i.val),
        w₁ i r₁ * Fin.cons (α := fun _ => F) (P₁.matrix i.val r₁ 0)
          (Fin.cons (α := fun _ => F) (-P₁.matrix i.val r₁ 0)
            (Fin.append (Fin.tail (P₁.matrix i.val r₁)) 0)) j) +
      (∑ i : s, ∑ r₂ : Fin (P₂.rowDim i.val),
        w₂ i r₂ * Fin.cons (α := fun _ => F) 0
          (Fin.cons (α := fun _ => F) (P₂.matrix i.val r₂ 0)
            (Fin.append 0 (Fin.tail (P₂.matrix i.val r₂)))) j) =
    Pi.single (M := fun _ => F) (0 : Fin (((P₁.tailDim + P₂.tailDim) + 1) + 1)) 1 j
  revert j
  intro (j : Fin (((P₁.tailDim + P₂.tailDim) + 1) + 1))
  induction j using Fin.cases with
  | zero =>
      have h0 := congrFun hw₁ 0
      simpa only [Fin.cons_zero, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_apply,
        Matrix.vecMul, dotProduct, MonotoneSpanProgram.target, Pi.single_eq_same] using h0
  | succ j =>
      induction j using Fin.cases with
      | zero =>
          have h1 := congrFun hw₁ 0
          have h2 := congrFun hw₂ 0
          simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, MonotoneSpanProgram.target,
            Pi.single_eq_same] at h1 h2
          simp only [Fin.cons_succ, Fin.cons_zero, mul_neg, Finset.sum_neg_distrib, h1, h2,
            neg_add_cancel, Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
      | succ j =>
          refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
          · have hj₁ := congrFun hw₁ j₁.succ
            simpa only [Fin.cons_succ, Fin.append_left, Fin.tail, mul_zero, Finset.sum_const_zero,
              add_zero, Finset.sum_apply, Matrix.vecMul, dotProduct, MonotoneSpanProgram.target,
              Pi.single_eq_of_ne (Fin.succ_ne_zero _), Pi.zero_apply] using hj₁
          · have hj₂ := congrFun hw₂ j₂.succ
            simpa only [Fin.cons_succ, Fin.append_right, Fin.tail, mul_zero, Finset.sum_const_zero,
              zero_add, Finset.sum_apply, Matrix.vecMul, dotProduct, MonotoneSpanProgram.target,
              Pi.single_eq_of_ne (Fin.succ_ne_zero _), Pi.zero_apply] using hj₂

/-- The linear recombination induced by `recombWeightsAnd` sums the `P₁`-block recombination and
the `P₂`-block recombination. -/
theorem sum_dotProduct_recombWeightsAnd_eq_add (P₁ P₂ : MonotoneSpanProgram F Party)
    {s : Finset Party}
    (w₁ : (i : s) → Fin (P₁.rowDim i.val) → F)
    (w₂ : (i : s) → Fin (P₂.rowDim i.val) → F)
    (v : (i : s) → LinearShare (P₁.and P₂) i.val) :
    ∑ i : s, dotProduct (recombWeightsAnd P₁ P₂ w₁ w₂ i) (v i) =
      (∑ i : s, dotProduct (w₁ i) ((linearAndViewEquiv P₁ P₂ s v).fst i)) +
        (∑ i : s, dotProduct (w₂ i) ((linearAndViewEquiv P₁ P₂ s v).snd i)) := by
  have hterm : ∀ i : s,
      dotProduct (recombWeightsAnd P₁ P₂ w₁ w₂ i) (v i) =
        dotProduct (w₁ i) ((linearAndViewEquiv P₁ P₂ s v).fst i) +
          dotProduct (w₂ i) ((linearAndViewEquiv P₁ P₂ s v).snd i) := fun i => by
    change ∑ r : Fin (P₁.rowDim i.val + P₂.rowDim i.val), _ = _
    rw [sum_finAdd_split]
    simp only [recombWeightsAnd, Equiv.symm_apply_apply, linearAndViewEquiv, Equiv.coe_fn_mk,
      dotProduct]
  simp_rw [hterm, Finset.sum_add_distrib]

end RecombinationCombinators

end Cslib.Crypto.Protocols.SecretSharing

/-! ### Monotone Boolean formula (`PosFormula n`) MSP compiler -/

namespace Cslib.Circuits.Boolean.PosFormula

open Cslib.Circuits Cslib.Crypto.Protocols.SecretSharing Cslib.Probability Cslib.Probability.PMF

variable {n : ℕ}

/-- Compile a constant-free monotone Boolean formula `φ : PosFormula n` into a
`MonotoneSpanProgram F (Fin n)` over any field `F` using `singleton`, `or`, and `and` (after
Karchmer and Wigderson, 1993). Unlike Vandermonde threshold compilation (`ThresholdFormula.lean`),
no minimum field-size condition is required (the construction works over `ZMod 2`). -/
@[expose] def toMonotoneSpanProgram (F : Type*) [Field F] :
    PosFormula n → MonotoneSpanProgram F (Fin n)
  | .var i => MonotoneSpanProgram.singleton F i
  | .and L R => (L.toMonotoneSpanProgram F).and (R.toMonotoneSpanProgram F)
  | .or L R => (L.toMonotoneSpanProgram F).or (R.toMonotoneSpanProgram F)

/-- Party `p` holds exactly `φ.partyLeafCount p` rows in `φ.toMonotoneSpanProgram F`. -/
@[simp]
theorem rowDim_toMonotoneSpanProgram (F : Type*) [Field F] (p : Fin n) :
    ∀ φ : PosFormula n, (φ.toMonotoneSpanProgram F).rowDim p = φ.partyLeafCount p
  | .var i => by
      simp [toMonotoneSpanProgram, MonotoneSpanProgram.singleton, partyLeafCount, eq_comm]
  | .and L R | .or L R => by
      simp [toMonotoneSpanProgram, partyLeafCount, rowDim_toMonotoneSpanProgram F p L,
        rowDim_toMonotoneSpanProgram F p R]

/-- The total number of rows of `φ.toMonotoneSpanProgram F` equals `φ.leafSize`. -/
theorem sum_rowDim_toMonotoneSpanProgram (F : Type*) [Field F] (φ : PosFormula n) :
    ∑ p : Fin n, (φ.toMonotoneSpanProgram F).rowDim p = φ.leafSize := by
  simp_rw [rowDim_toMonotoneSpanProgram]
  exact sum_partyLeafCount φ

/-- The auxiliary randomness dimension of `φ.toMonotoneSpanProgram F` equals `φ.numAnd`. -/
@[simp]
theorem tailDim_toMonotoneSpanProgram (F : Type*) [Field F] :
    ∀ φ : PosFormula n, (φ.toMonotoneSpanProgram F).tailDim = φ.numAnd
  | .var _ => rfl
  | .and L R => by
      simp [toMonotoneSpanProgram, MonotoneSpanProgram.and, numAnd_and,
        tailDim_toMonotoneSpanProgram F L, tailDim_toMonotoneSpanProgram F R]
  | .or L R => by
      simp [toMonotoneSpanProgram, MonotoneSpanProgram.or, numAnd_or,
        tailDim_toMonotoneSpanProgram F L, tailDim_toMonotoneSpanProgram F R]

/-- `φ.toMonotoneSpanProgram F` accepts `S` iff `φ` evaluates to `true` on the indicator of `S`. -/
@[simp]
theorem accepts_toMonotoneSpanProgram_iff (F : Type*) [Field F] :
    ∀ (φ : PosFormula n) (S : Finset (Fin n)),
      (φ.toMonotoneSpanProgram F).Accepts S ↔ φ.eval (fun i => decide (i ∈ S)) = true
  | .var i, S => by
      simp [toMonotoneSpanProgram, eval_var]
  | .and L R, S => by
      simp [toMonotoneSpanProgram, eval_and, accepts_toMonotoneSpanProgram_iff F L S,
        accepts_toMonotoneSpanProgram_iff F R S]
  | .or L R, S => by
      simp [toMonotoneSpanProgram, eval_or, accepts_toMonotoneSpanProgram_iff F L S,
        accepts_toMonotoneSpanProgram_iff F R S]

/-- `φ.toMonotoneSpanProgram F` recognizes `φ.accessStructure`. -/
theorem accessStructure_toMonotoneSpanProgram (F : Type*) [Field F] (φ : PosFormula n) :
    (φ.toMonotoneSpanProgram F).accessStructure = φ.accessStructure := by
  ext S
  rw [MonotoneSpanProgram.accessStructure_authorized_iff, authorized_accessStructure_iff]
  exact accepts_toMonotoneSpanProgram_iff F φ S

/-- Constructive (zero-`Classical.choose`) row-weight family for `φ.toMonotoneSpanProgram F` on
coalition `S`. -/
@[expose] def recombWeights (F : Type*) [Field F] :
    (φ : PosFormula n) → (S : Finset (Fin n)) →
    (i : S) → Fin ((φ.toMonotoneSpanProgram F).rowDim i.val) → F
  | .var p, S => recombWeightsSingleton F p S
  | .and L R, S =>
      recombWeightsAnd (L.toMonotoneSpanProgram F) (R.toMonotoneSpanProgram F)
        (L.recombWeights F S) (R.recombWeights F S)
  | .or L R, S =>
      if L.eval (fun i => decide (i ∈ S)) then
        recombWeightsOrLeft (L.toMonotoneSpanProgram F) (R.toMonotoneSpanProgram F)
          (L.recombWeights F S)
      else
        recombWeightsOrRight (L.toMonotoneSpanProgram F) (R.toMonotoneSpanProgram F)
          (R.recombWeights F S)

/-- On every authorized coalition `S`, `φ.recombWeights F S` linearly combines the rows of
`φ.toMonotoneSpanProgram F` to the target vector. -/
theorem sum_vecMul_recombWeights (F : Type*) [Field F] :
    ∀ (φ : PosFormula n) {S : Finset (Fin n)},
      φ.eval (fun i => decide (i ∈ S)) = true →
      ∑ i : S, Matrix.vecMul (φ.recombWeights F S i)
          ((φ.toMonotoneSpanProgram F).matrix i.val) =
        (φ.toMonotoneSpanProgram F).target
  | .var p, S, hS => by
      simp only [eval_var, decide_eq_true_eq] at hS
      exact sum_vecMul_recombWeightsSingleton p hS
  | .and L R, S, hS => by
      simp only [eval_and, Bool.and_eq_true] at hS
      exact sum_vecMul_recombWeightsAnd (L.toMonotoneSpanProgram F) (R.toMonotoneSpanProgram F)
        (L.recombWeights F S) (R.recombWeights F S)
        (sum_vecMul_recombWeights F L hS.left) (sum_vecMul_recombWeights F R hS.right)
  | .or L R, S, hS => by
      simp only [eval_or, Bool.or_eq_true] at hS
      by_cases hL : L.eval (fun i => decide (i ∈ S)) = true
      · simp only [recombWeights, toMonotoneSpanProgram, hL, ↓reduceIte]
        exact sum_vecMul_recombWeightsOrLeft (L.toMonotoneSpanProgram F)
          (R.toMonotoneSpanProgram F) (L.recombWeights F S) (sum_vecMul_recombWeights F L hL)
      · have hR : R.eval (fun i => decide (i ∈ S)) = true := hS.resolve_left hL
        have hLf : L.eval (fun i => decide (i ∈ S)) = false := Bool.eq_false_iff.mpr hL
        simp only [recombWeights, hLf, Bool.false_eq_true, ↓reduceIte]
        exact sum_vecMul_recombWeightsOrRight (L.toMonotoneSpanProgram F)
          (R.toMonotoneSpanProgram F) (R.recombWeights F S) (sum_vecMul_recombWeights F R hR)

/-- Constructive (computable, zero-`Classical.choose`) linear combiner for
`φ.toMonotoneSpanProgram F`. -/
@[expose] def reconstruct (F : Type*) [Field F] (φ : PosFormula n) (S : Finset (Fin n))
    (v : (i : S) → LinearShare (φ.toMonotoneSpanProgram F) i.val) : F :=
  ∑ i : S, dotProduct (φ.recombWeights F S i) (v i)

/-- Every authorized coalition deterministically reconstructs `secret` via `φ.reconstruct F`. -/
theorem reconstruct_linearShare (F : Type*) [Field F] (φ : PosFormula n)
    (k : LinearKey (φ.toMonotoneSpanProgram F)) (secret : F) {S : Finset (Fin n)}
    (hS : φ.accessStructure.authorized S) :
    φ.reconstruct F S (fun i => linearShare (φ.toMonotoneSpanProgram F) k secret i.val) =
      secret :=
  sum_dotProduct_linearShare_eq_secret (φ.toMonotoneSpanProgram F) k secret (φ.recombWeights F S)
    (sum_vecMul_recombWeights F φ ((authorized_accessStructure_iff φ S).mp hS))

/-- Constructive finite-field `AccessScheme` for `φ.toMonotoneSpanProgram F` using the explicit
computable linear combiner `φ.reconstruct F` (avoiding `Classical.choose`) and exact `PMF` privacy
under uniform randomness. -/
@[expose] noncomputable def linearUniformAccessScheme (F : Type*) [Field F] [Fintype F]
    (φ : PosFormula n) :
    AccessScheme F (LinearKey (φ.toMonotoneSpanProgram F)) (Fin n)
      (LinearShare (φ.toMonotoneSpanProgram F)) where
  access := φ.accessStructure
  sources := SourceClass.singleton (uniformOfFintype (LinearKey (φ.toMonotoneSpanProgram F)))
  share := linearShare (φ.toMonotoneSpanProgram F)
  reconstruct := φ.reconstruct F
  correct k secret _ hS := reconstruct_linearShare F φ k secret hS
  view_indist P hP S hS secret₀ secret₁ := by
    rw [Set.mem_singleton_iff.mp hP]
    have hnot : ¬ (φ.toMonotoneSpanProgram F).Accepts S := by
      simpa [accessStructure_toMonotoneSpanProgram] using hS
    exact linearView_eq_of_not_accepts (φ.toMonotoneSpanProgram F)
      (SourceClass.uniformOfFintype_mem_translationInvariant _) hnot secret₀ secret₁

end Cslib.Circuits.Boolean.PosFormula

/-! ### Exact distributional & combiner equivalence with `BenalohLeichter` -/

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability Cslib.Probability.PMF

section BenalohLeichterBridge

variable {n : ℕ}

private def finAddArrowEquiv {α : Type*} {m₁ m₂ : ℕ} :
    (Fin (m₁ + m₂) → α) ≃ (Fin m₁ → α) × (Fin m₂ → α) where
  toFun f := (fun r₁ => f (finSumFinEquiv (Sum.inl r₁)), fun r₂ => f (finSumFinEquiv (Sum.inr r₂)))
  invFun p r :=
    match finSumFinEquiv.symm r with
    | Sum.inl r₁ => p.fst r₁
    | Sum.inr r₂ => p.snd r₂
  left_inv f := funext fun r => by
    rcases finSumFinEquiv.surjective r with ⟨r₁ | r₂, rfl⟩ <;> simp
  right_inv p := Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)

private def singletonShareEquiv (F : Type*) [Field F] (i p : Fin n) :
    LinearShare (MonotoneSpanProgram.singleton F i) p ≃ BenalohLeichter.Share F p (.var i) where
  toFun v h := v ⟨0, by simp [MonotoneSpanProgram.singleton, h.down.symm]⟩
  invFun f r :=
    if h : i = p then f ⟨h⟩
    else False.elim (Nat.not_lt_zero r.val (by
      simpa [MonotoneSpanProgram.singleton, Ne.symm h] using r.isLt))
  left_inv v := funext fun r => by
    by_cases h : i = p
    · simp only [h, ↓reduceDIte]
      congr 1
      exact Fin.ext
        (Nat.lt_one_iff.mp (by simpa [MonotoneSpanProgram.singleton, h] using r.isLt)).symm
    · exact False.elim (Nat.not_lt_zero r.val (by
        simpa [MonotoneSpanProgram.singleton, Ne.symm h] using r.isLt))
  right_inv f := funext fun ⟨h⟩ => by simp [h]

/-- Canonical per-party share equivalence between `φ.toMonotoneSpanProgram F` and
`BenalohLeichter.Share F p φ`. -/
def posFormulaShareEquiv (F : Type*) [Field F] :
    (φ : PosFormula n) → (p : Fin n) →
    LinearShare (φ.toMonotoneSpanProgram F) p ≃ BenalohLeichter.Share F p φ
  | .var i, p => singletonShareEquiv F i p
  | .and L R, p =>
      finAddArrowEquiv.trans
        (Equiv.prodCongr (posFormulaShareEquiv F L p) (posFormulaShareEquiv F R p))
  | .or L R, p =>
      finAddArrowEquiv.trans
        (Equiv.prodCongr (posFormulaShareEquiv F L p) (posFormulaShareEquiv F R p))

/-- Secret-parameterized affine randomness bijection between `LinearKey (φ.toMonotoneSpanProgram F)`
and `BenalohLeichter.Randomness F φ` (flipping `rSplit ↦ secret - rSplit` at each `.and` gate to
match the two mask sign conventions). -/
def posFormulaKeyEquiv (F : Type*) [Field F] :
    (φ : PosFormula n) → F →
    LinearKey (φ.toMonotoneSpanProgram F) ≃ BenalohLeichter.Randomness F φ
  | .var _, _ =>
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => Fin.elim0
        left_inv := fun k => funext fun j => Fin.elim0 j
        right_inv := fun _ => rfl }
  | .or L R, secret =>
      (linearKeyOrEquiv (L.toMonotoneSpanProgram F) (R.toMonotoneSpanProgram F)).symm.trans
        (Equiv.prodCongr (posFormulaKeyEquiv F L secret) (posFormulaKeyEquiv F R secret))
  | .and L R, secret =>
      let splitKey : LinearKey ((L.toMonotoneSpanProgram F).and (R.toMonotoneSpanProgram F)) ≃
          (F × (LinearKey (L.toMonotoneSpanProgram F) × LinearKey (R.toMonotoneSpanProgram F))) :=
        (linearKeyAndEquiv (L.toMonotoneSpanProgram F) (R.toMonotoneSpanProgram F)).symm
      let flip :
          (F × (LinearKey (L.toMonotoneSpanProgram F) × LinearKey (R.toMonotoneSpanProgram F))) ≃
            (F × (BenalohLeichter.Randomness F L × BenalohLeichter.Randomness F R)) :=
        { toFun := fun ⟨rSplit, kL, kR⟩ =>
            (secret - rSplit,
              posFormulaKeyEquiv F L (secret - rSplit) kL,
              posFormulaKeyEquiv F R rSplit kR)
          invFun := fun ⟨g, rL, rR⟩ =>
            (secret - g,
              (posFormulaKeyEquiv F L g).symm rL,
              (posFormulaKeyEquiv F R (secret - g)).symm rR)
          left_inv := fun ⟨rSplit, kL, kR⟩ => by
            dsimp only
            have hs : secret - (secret - rSplit) = rSplit := sub_sub_cancel secret rSplit
            refine Prod.ext hs (Prod.ext (Equiv.symm_apply_apply _ _) ?_)
            rw [hs]
            exact Equiv.symm_apply_apply _ _
          right_inv := fun ⟨g, rL, rR⟩ => by
            dsimp only
            have hg : secret - (secret - g) = g := sub_sub_cancel secret g
            refine Prod.ext hg (Prod.ext ?_ (Equiv.apply_symm_apply _ _))
            rw [hg]
            exact Equiv.apply_symm_apply _ _ }
      splitKey.trans flip

/-- Pointwise share identity: under `posFormulaShareEquiv` and `posFormulaKeyEquiv`, MSP linear
sharing of `φ.toMonotoneSpanProgram F` agrees identically with `BenalohLeichter.share`. -/
theorem posFormulaShareEquiv_linearShare (F : Type*) [Field F] :
    ∀ (φ : PosFormula n) (k : LinearKey (φ.toMonotoneSpanProgram F)) (secret : F) (p : Fin n),
      posFormulaShareEquiv F φ p (linearShare (φ.toMonotoneSpanProgram F) k secret p) =
        BenalohLeichter.share (posFormulaKeyEquiv F φ secret k) secret p
  | .var i, k, secret, p => by
      funext ⟨h⟩
      change linearShare (MonotoneSpanProgram.singleton F i) k secret p
          ⟨0, by simp [MonotoneSpanProgram.singleton, h.symm]⟩ = secret
      simp only [linearShare, MonotoneSpanProgram.singleton, Matrix.mulVec, dotProduct, one_mul]
      exact Fin.sum_univ_one (Fin.cons secret k)
  | .or L R, k, secret, p => by
      let pK := (linearKeyOrEquiv (L.toMonotoneSpanProgram F) (R.toMonotoneSpanProgram F)).symm k
      have hk : Fin.append pK.fst pK.snd = k :=
        (linearKeyOrEquiv (L.toMonotoneSpanProgram F)
          (R.toMonotoneSpanProgram F)).apply_symm_apply k
      have hL := posFormulaShareEquiv_linearShare F L pK.fst secret p
      have hR := posFormulaShareEquiv_linearShare F R pK.snd secret p
      refine Prod.ext ?_ ?_
      · change posFormulaShareEquiv F L p
            (fun r₁ => linearShare ((L.toMonotoneSpanProgram F).or (R.toMonotoneSpanProgram F)) k
              secret p (finSumFinEquiv (Sum.inl r₁))) =
          BenalohLeichter.share (posFormulaKeyEquiv F L secret pK.fst) secret p
        rw [← hk]
        simpa only [linearShare_or_inl] using hL
      · change posFormulaShareEquiv F R p
            (fun r₂ => linearShare ((L.toMonotoneSpanProgram F).or (R.toMonotoneSpanProgram F)) k
              secret p (finSumFinEquiv (Sum.inr r₂))) =
          BenalohLeichter.share (posFormulaKeyEquiv F R secret pK.snd) secret p
        rw [← hk]
        simpa only [linearShare_or_inr] using hR
  | .and L R, k, secret, p => by
      let pK := (linearKeyAndEquiv (L.toMonotoneSpanProgram F) (R.toMonotoneSpanProgram F)).symm k
      have hk : Fin.cons (α := fun _ => F) pK.fst (Fin.append pK.snd.fst pK.snd.snd) = k :=
        (linearKeyAndEquiv (L.toMonotoneSpanProgram F)
          (R.toMonotoneSpanProgram F)).apply_symm_apply k
      have hL := posFormulaShareEquiv_linearShare F L pK.snd.fst (secret - pK.fst) p
      have hR := posFormulaShareEquiv_linearShare F R pK.snd.snd pK.fst p
      have hsub : secret - (secret - pK.fst) = pK.fst := sub_sub_cancel secret pK.fst
      refine Prod.ext ?_ ?_
      · change posFormulaShareEquiv F L p
            (fun r₁ => linearShare ((L.toMonotoneSpanProgram F).and (R.toMonotoneSpanProgram F)) k
              secret p (finSumFinEquiv (Sum.inl r₁))) =
          BenalohLeichter.share (posFormulaKeyEquiv F L (secret - pK.fst) pK.snd.fst)
            (secret - pK.fst) p
        rw [← hk]
        simpa only [linearShare_and_inl] using hL
      · change posFormulaShareEquiv F R p
            (fun r₂ => linearShare ((L.toMonotoneSpanProgram F).and (R.toMonotoneSpanProgram F)) k
              secret p (finSumFinEquiv (Sum.inr r₂))) =
          BenalohLeichter.share (posFormulaKeyEquiv F R pK.fst pK.snd.snd)
            (secret - (secret - pK.fst)) p
        rw [← hk, hsub]
        simpa only [linearShare_and_inr] using hR

/-- **Exact full share-distribution equivalence with Benaloh–Leichter:** over any finite field `F`,
transporting the uniform share distribution of `φ.toMonotoneSpanProgram F` along
`posFormulaShareEquiv` yields the exact `PMF` of `BenalohLeichter.uniformScheme φ F`. -/
theorem shareDist_toMonotoneSpanProgram_eq_benalohLeichter (F : Type*) [Field F] [Fintype F]
    (φ : PosFormula n) (secret : F) :
    ((linearUniformAccessScheme (φ.toMonotoneSpanProgram F)).shareDist
        (uniformOfFintype (LinearKey (φ.toMonotoneSpanProgram F))) secret).map
        (fun sh p => posFormulaShareEquiv F φ p (sh p)) =
      (BenalohLeichter.uniformScheme φ F).shareDist
        (uniformOfFintype (BenalohLeichter.Randomness F φ)) secret := by
  simp only [AccessScheme.shareDist, linearUniformAccessScheme, linearAccessScheme,
    BenalohLeichter.uniformScheme, BenalohLeichter.scheme, AccessScheme.monoSources, PMF.map_comp]
  rw [← uniformOfFintype_map_equiv (posFormulaKeyEquiv F φ secret), PMF.map_comp]
  congr 1
  funext k p
  exact posFormulaShareEquiv_linearShare F φ k secret p

/-- **Exact coalition view-distribution equivalence with Benaloh–Leichter:** for every coalition
`S : Finset (Fin n)` and every secret `secret : F`, transporting the uniform coalition view of
`φ.toMonotoneSpanProgram F` along `posFormulaShareEquiv` gives the exact `PMF` of
`BenalohLeichter.uniformScheme φ F`. -/
theorem viewDist_toMonotoneSpanProgram_eq_benalohLeichter (F : Type*) [Field F] [Fintype F]
    (φ : PosFormula n) (S : Finset (Fin n)) (secret : F) :
    ((linearUniformAccessScheme (φ.toMonotoneSpanProgram F)).viewDist
        (uniformOfFintype (LinearKey (φ.toMonotoneSpanProgram F))) S secret).map
        (fun v i => posFormulaShareEquiv F φ i.val (v i)) =
      (BenalohLeichter.uniformScheme φ F).viewDist
        (uniformOfFintype (BenalohLeichter.Randomness F φ)) S secret := by
  have h := congrArg (PMF.map fun sh (i : S) => sh i.val)
    (shareDist_toMonotoneSpanProgram_eq_benalohLeichter F φ secret)
  simp only [AccessScheme.viewDist, AccessStructure.viewDistOf, AccessScheme.shareDist,
    PMF.map_comp] at h ⊢
  exact h

private theorem sum_dotProduct_recombWeightsOrLeft {F Party : Type*} [Field F]
    (P₁ P₂ : MonotoneSpanProgram F Party)
    {s : Finset Party} (w₁ : (i : s) → Fin (P₁.rowDim i.val) → F)
    (v : (i : s) → LinearShare (P₁.or P₂) i.val) :
    ∑ i : s, dotProduct (recombWeightsOrLeft P₁ P₂ w₁ i) (v i) =
      ∑ i : s, dotProduct (w₁ i) ((linearOrViewEquiv P₁ P₂ s v).fst i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change ∑ r : Fin (P₁.rowDim i.val + P₂.rowDim i.val), _ = _
  rw [sum_finAdd_split]
  simp only [recombWeightsOrLeft, Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero,
    add_zero, linearOrViewEquiv, Equiv.coe_fn_mk, dotProduct]

private theorem sum_dotProduct_recombWeightsOrRight {F Party : Type*} [Field F]
    (P₁ P₂ : MonotoneSpanProgram F Party)
    {s : Finset Party} (w₂ : (i : s) → Fin (P₂.rowDim i.val) → F)
    (v : (i : s) → LinearShare (P₁.or P₂) i.val) :
    ∑ i : s, dotProduct (recombWeightsOrRight P₁ P₂ w₂ i) (v i) =
      ∑ i : s, dotProduct (w₂ i) ((linearOrViewEquiv P₁ P₂ s v).snd i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change ∑ r : Fin (P₁.rowDim i.val + P₂.rowDim i.val), _ = _
  rw [sum_finAdd_split]
  simp only [recombWeightsOrRight, Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero,
    zero_add, linearOrViewEquiv, Equiv.coe_fn_mk, dotProduct]

private theorem reconstruct?_benalohLeichter_eq_some_reconstruct (F : Type*) [Field F] :
    ∀ (φ : PosFormula n) (S : Finset (Fin n)),
      φ.eval (fun i => decide (i ∈ S)) = true →
      ∀ (v : (i : S) → LinearShare (φ.toMonotoneSpanProgram F) i.val),
        BenalohLeichter.reconstruct? φ S (fun i => posFormulaShareEquiv F φ i.val (v i)) =
          some (φ.reconstruct F S v)
  | .var p, S, hS, v => by
      simp only [PosFormula.eval_var, decide_eq_true_eq] at hS
      simp only [BenalohLeichter.reconstruct?, hS, ↓reduceDIte, PosFormula.reconstruct,
        PosFormula.recombWeights, posFormulaShareEquiv]
      congr 1
      rw [Finset.sum_eq_single ⟨p, hS⟩]
      · change v ⟨p, hS⟩ ⟨0, _⟩ =
          ∑ r : Fin (if p = p then 1 else 0),
            recombWeightsSingleton F p S ⟨p, hS⟩ r * v ⟨p, hS⟩ r
        rw [Finset.sum_eq_single ⟨0, by simp⟩]
        · simp only [recombWeightsSingleton, one_mul]
          rfl
        · intro r _ hr
          exfalso; apply hr; apply Fin.ext; have := r.isLt; simp at this; omega
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hne
        have hp' : i.val ≠ p := fun h => hne (Subtype.ext h)
        change ∑ r : Fin (if i.val = p then 1 else 0), _ = 0
        simp [hp']
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
  | .and L R, S, hS, v => by
      simp only [PosFormula.eval_and, Bool.and_eq_true] at hS
      let split := linearAndViewEquiv (L.toMonotoneSpanProgram F) (R.toMonotoneSpanProgram F) S v
      have hL := reconstruct?_benalohLeichter_eq_some_reconstruct F L S hS.left split.fst
      have hR := reconstruct?_benalohLeichter_eq_some_reconstruct F R S hS.right split.snd
      have hfst : (fun i : S => (posFormulaShareEquiv F (.and L R) i.val (v i)).fst) =
          fun i : S => posFormulaShareEquiv F L i.val (split.fst i) := rfl
      have hsnd : (fun i : S => (posFormulaShareEquiv F (.and L R) i.val (v i)).snd) =
          fun i : S => posFormulaShareEquiv F R i.val (split.snd i) := rfl
      simp only [BenalohLeichter.reconstruct?, hfst, hsnd, hL, hR]
      congr 1
      exact (sum_dotProduct_recombWeightsAnd_eq_add (L.toMonotoneSpanProgram F)
        (R.toMonotoneSpanProgram F) (L.recombWeights F S) (R.recombWeights F S) v).symm
  | .or L R, S, hS, v => by
      simp only [PosFormula.eval_or, Bool.or_eq_true] at hS
      let split := linearOrViewEquiv (L.toMonotoneSpanProgram F) (R.toMonotoneSpanProgram F) S v
      have hfst : (fun i : S => (posFormulaShareEquiv F (.or L R) i.val (v i)).fst) =
          fun i : S => posFormulaShareEquiv F L i.val (split.fst i) := rfl
      have hsnd : (fun i : S => (posFormulaShareEquiv F (.or L R) i.val (v i)).snd) =
          fun i : S => posFormulaShareEquiv F R i.val (split.snd i) := rfl
      by_cases hL : L.eval (fun i => decide (i ∈ S)) = true
      · have hrecL := reconstruct?_benalohLeichter_eq_some_reconstruct F L S hL split.fst
        simp only [BenalohLeichter.reconstruct?, hfst, hrecL, PosFormula.reconstruct,
          PosFormula.recombWeights, hL, ↓reduceIte]
        exact congrArg some (sum_dotProduct_recombWeightsOrLeft (L.toMonotoneSpanProgram F)
          (R.toMonotoneSpanProgram F) (L.recombWeights F S) v).symm
      · have hR : R.eval (fun i => decide (i ∈ S)) = true := hS.resolve_left hL
        have hLf : L.eval (fun i => decide (i ∈ S)) = false := Bool.eq_false_iff.mpr hL
        have hnoneL := BenalohLeichter.reconstruct?_eq_none_of_eval_false (G := F) L S hLf
          (fun i => posFormulaShareEquiv F L i.val (split.fst i))
        have hrecR := reconstruct?_benalohLeichter_eq_some_reconstruct F R S hR split.snd
        simp only [BenalohLeichter.reconstruct?, hfst, hsnd, hnoneL, hrecR, PosFormula.reconstruct,
          PosFormula.recombWeights, hLf, Bool.false_eq_true, ↓reduceIte]
        exact congrArg some (sum_dotProduct_recombWeightsOrRight (L.toMonotoneSpanProgram F)
          (R.toMonotoneSpanProgram F) (R.recombWeights F S) v).symm

/-- **Combiner equivalence on all authorized coalitions:** for every authorized coalition `S` and
every (even arbitrary) share tuple `v`, the constructive linear combiner `φ.reconstruct F S v`
equals `BenalohLeichter.reconstruct φ S` applied to the transported shares. -/
theorem reconstruct_toMonotoneSpanProgram_eq_benalohLeichter (F : Type*) [Field F]
    (φ : PosFormula n) {S : Finset (Fin n)} (hS : φ.accessStructure.authorized S)
    (v : (i : S) → LinearShare (φ.toMonotoneSpanProgram F) i.val) :
    φ.reconstruct F S v =
      BenalohLeichter.reconstruct φ S (fun i => posFormulaShareEquiv F φ i.val (v i)) := by
  rw [BenalohLeichter.reconstruct,
    reconstruct?_benalohLeichter_eq_some_reconstruct F φ S
      ((PosFormula.authorized_accessStructure_iff φ S).mp hS) v]
  rfl

end BenalohLeichterBridge

end Cslib.Crypto.Protocols.SecretSharing
