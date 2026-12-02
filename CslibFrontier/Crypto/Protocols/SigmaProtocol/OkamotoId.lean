/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.UniqueResponses
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.Uniform

/-!
# Okamoto's `k`-generator representation Sigma protocol

Formalizes Okamoto's `k`-generator representation identification protocol (Okamoto, CRYPTO 1992)
for a finite prime-order `ZMod q`-module `G`, building directly on `SigmaProtocol.linear` and
`SigmaProtocol.UniqueResponses` in the sub-namespace
`Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId`.

Given modulus `q` and generators `g : Fin k → G`, a witness `x : Fin k → ZMod q` represents
`y : G` when `repRel g x y` holds, i.e., `∑ j, x j • g j = y`.

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId.repMap`,
  `Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId.repRel`,
  `Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId.repRel2`: representation linear map and relation.
* `Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId.okamotoSigma`,
  `Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId.okamoto2Sigma`: `k`-generator and 2-generator
  Okamoto Sigma protocols built via `SigmaProtocol.linear`.
* `Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId.verifyBool`: computable Boolean verifier.
* `Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId.extract`,
  `Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId.simulate`: special-soundness extractor and
  special-HVZK simulator.
* `Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId.interactiveView`: full 3-move interactive view
  against an arbitrary adaptive verifier `adv : G → PMF (ZMod q)`.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId.okamoto_complete`,
  `Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId.okamoto_specialSoundness`,
  `Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId.okamoto_specialHVZK`: completeness, special
  soundness, and special HVZK inherited from `SigmaProtocol.linear`.
* `Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId.okamoto_witnessIndistinguishable`,
  `Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId.okamoto_interactiveWI`: fixed-challenge and
  adaptive-verifier interactive witness indistinguishability.
* `Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId.extractRelation_of_ne_witness`,
  `Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId.extractDLog_twoGen`: nontrivial discrete-log
  relation extraction from distinct witnesses and exact discrete-log recovery for `k = 2`.
* `Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId.okamoto_uniqueResponses_iff`,
  `Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId.okamoto_not_uniqueResponses_of_twoGen_smul`,
  `Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId.okamoto_not_uniqueResponses_of_card_eq`:
  exact characterization of unique responses via `LinearIndependent (ZMod q) g` and failure for
  dependent generators (including any `k ≥ 2` in an order-`q` group).

## Scope

Exact algebraic and finite-`PMF` formalization over `[AddCommGroup G] [Module (ZMod q) G]` with
`Challenge := ZMod q`. Asymptotic PPT efficiency, group-family hardness reductions, and Fiat–Shamir
signatures are out of scope (`SigmaProtocol.okamoto` in `Linear.lean` separately covers the
`(ZMod q × ZMod q)` 2-generator tuple variant). In `okamoto_interactiveWI`, the adaptive verifier
`adv : G → PMF (ZMod q)` is stateless (since the theorem quantifies over every `adv`, including
every deterministic `t ↦ PMF.pure (f t)`, stateful coins follow by conditioning on fixed coins).

## References

* T. Okamoto, *Provably Secure and Practical Identification Schemes and Corresponding Signature
  Schemes*, CRYPTO 1992.
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId

open Cslib.Probability
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped ENNReal

section Core

variable {q : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- The `k`-generator representation linear map `x ↦ ∑ j, x j • g j`. -/
@[expose] def repMap (q : ℕ) {k : ℕ} (g : Fin k → G) [Module (ZMod q) G] :
    (Fin k → ZMod q) →ₗ[ZMod q] G :=
  Fintype.linearCombination (ZMod q) g

/-- Evaluation of `repMap q g x` as a finite sum. -/
theorem repMap_apply {k : ℕ} (g : Fin k → G) (x : Fin k → ZMod q) :
    repMap q g x = ∑ j, x j • g j :=
  Fintype.linearCombination_apply (ZMod q) g x

/-- The `k`-generator representation relation: `∑ j, x j • g j = y`. -/
@[expose] def repRel {k : ℕ} (g : Fin k → G) (x : Fin k → ZMod q) (y : G) : Prop :=
  ∑ j, x j • g j = y

/-- `Decidable` instance for `repRel`. -/
instance instDecidableRepRel [DecidableEq G] {k : ℕ} (g : Fin k → G) (x : Fin k → ZMod q)
    (y : G) : Decidable (repRel g x y) :=
  inferInstanceAs (Decidable (∑ j, x j • g j = y))

/-- `repRel g x y` holds if and only if `repMap q g x = y`. -/
theorem repRel_iff_repMap {k : ℕ} (g : Fin k → G) (x : Fin k → ZMod q) (y : G) :
    repRel g x y ↔ repMap q g x = y := by
  simp only [repRel, repMap_apply]

/-- Two-generator representation predicate: `x 0 • g₁ + x 1 • g₂ = y`. -/
@[expose] def repRel2 (g₁ g₂ : G) (x : Fin 2 → ZMod q) (y : G) : Prop :=
  x 0 • g₁ + x 1 • g₂ = y

/-- `Decidable` instance for `repRel2`. -/
instance instDecidableRepRel2 [DecidableEq G] (g₁ g₂ : G) (x : Fin 2 → ZMod q) (y : G) :
    Decidable (repRel2 g₁ g₂ x y) :=
  inferInstanceAs (Decidable (x 0 • g₁ + x 1 • g₂ = y))

/-- Computable Boolean verifier for `k`-generator Okamoto transcripts `(t, c, z)` on statement
`y`. -/
@[expose] def verifyBool [DecidableEq G] {k : ℕ} (g : Fin k → G) (y t : G) (c : ZMod q)
    (z : Fin k → ZMod q) : Bool :=
  decide (∑ j, z j • g j = t + c • y)

/-- Relation extraction from two distinct valid representations `x ≠ x'` of the same `y`:
`δ := x - x'` is a nonzero nontrivial relation `∑ j, δ j • g j = 0`. -/
theorem extractRelation_of_ne_witness {k : ℕ} {g : Fin k → G} {x x' : Fin k → ZMod q} {y : G}
    (hx : repRel g x y) (hx' : repRel g x' y) (hne : x ≠ x') :
    x - x' ≠ 0 ∧ ∑ j, (x - x') j • g j = 0 := by
  refine ⟨sub_ne_zero.mpr hne, ?_⟩
  rw [← repMap_apply (q := q), map_sub, repMap_apply, repMap_apply, hx, hx', sub_self]

end Core

section Protocol

variable {q : ℕ} [NeZero q] {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

/-- Okamoto's `k`-generator representation Sigma protocol over `(Fin k → ZMod q)`, built via
`SigmaProtocol.linear`. -/
@[expose] noncomputable def okamotoSigma (q : ℕ) [NeZero q] {k : ℕ} (g : Fin k → G)
    [Module (ZMod q) G] :
    SigmaProtocol (Fin k → ZMod q) G G (ZMod q) (Fin k → ZMod q) :=
  SigmaProtocol.linear (fun _ => repMap q g) id (Function.Embedding.refl (ZMod q))

/-- Two-generator Okamoto representation Sigma protocol specialized to `![g₁, g₂]`. -/
@[expose] noncomputable def okamoto2Sigma (q : ℕ) [NeZero q] (g₁ g₂ : G) [Module (ZMod q) G] :
    SigmaProtocol (Fin 2 → ZMod q) G G (ZMod q) (Fin 2 → ZMod q) :=
  okamotoSigma q ![g₁, g₂]

/-- Honest verifier acceptance iff `∑ j, z j • g j = t + c • y`. -/
theorem okamoto_accepts_iff {k : ℕ} (g : Fin k → G) {y t : G} {c : ZMod q}
    {z : Fin k → ZMod q} :
    (okamotoSigma q g).Accepts y t c z ↔ ∑ j, z j • g j = t + c • y := by
  simp only [okamotoSigma, linear_accepts_iff, repMap_apply, Function.Embedding.refl_apply, id]

/-- Computable `verifyBool` agrees with `(okamotoSigma q g).Accepts`. -/
theorem verifyBool_eq_true_iff {k : ℕ} (g : Fin k → G) {y t : G} {c : ZMod q}
    {z : Fin k → ZMod q} :
    verifyBool g y t c z = true ↔ (okamotoSigma q g).Accepts y t c z := by
  rw [verifyBool, decide_eq_true_eq, okamoto_accepts_iff]

/-- Computable special-soundness witness extractor for `okamotoSigma`. -/
@[expose] def extract {k : ℕ} (_y _t : G) (c : ZMod q) (z : Fin k → ZMod q) (c' : ZMod q)
    (z' : Fin k → ZMod q) : Fin k → ZMod q :=
  linearExtract (Function.Embedding.refl (ZMod q)) _y _t c z c' z'

/-- Perfect special-HVZK simulator for `okamotoSigma q g`: samples uniform `z` and sets
`t = ∑ j, z j • g j - c • y`. -/
noncomputable def simulate (q : ℕ) [NeZero q] {k : ℕ} (g : Fin k → G) [Module (ZMod q) G]
    (y : G) (c : ZMod q) : PMF (G × (Fin k → ZMod q)) :=
  linearSimulate (fun _ => repMap q g) id (Function.Embedding.refl (ZMod q)) y c

/-- Completeness of `okamotoSigma q g` for `repRel g`. -/
theorem okamoto_complete {k : ℕ} (g : Fin k → G) :
    (okamotoSigma q g).Complete (repRel g) :=
  (linear_complete (fun _ => repMap q g) id (Function.Embedding.refl (ZMod q))).mono
    fun _ _ h => (repRel_iff_repMap g _ _).mp h

/-- Special HVZK of `okamotoSigma q g` with simulator `simulate q g`. -/
theorem okamoto_specialHVZK {k : ℕ} (g : Fin k → G) :
    (okamotoSigma q g).SpecialHVZK (repRel g) (simulate q g) :=
  (linear_specialHVZK (fun _ => repMap q g) id (Function.Embedding.refl (ZMod q))).mono
    fun _ _ h => (repRel_iff_repMap g _ _).mp h

/-- Fixed-challenge witness indistinguishability: for any two valid representations `x, x'` of `y`
and every challenge `c`, the honest transcript distributions coincide. -/
theorem okamoto_witnessIndistinguishable {k : ℕ} (g : Fin k → G)
    {x x' : Fin k → ZMod q} {y : G} (hx : repRel g x y) (hx' : repRel g x' y) (c : ZMod q) :
    (okamotoSigma q g).transcript x y c = (okamotoSigma q g).transcript x' y c := by
  rw [← (okamoto_specialHVZK g).transcript_eq x y hx c,
    (okamoto_specialHVZK g).transcript_eq x' y hx' c]

/-- Full 3-move interactive transcript distribution `(t, c, z)` of `okamotoSigma q g` against an
arbitrary adaptive malicious verifier `adv : G → PMF (ZMod q)`. -/
noncomputable def interactiveView {k : ℕ} (g : Fin k → G) (adv : G → PMF (ZMod q))
    (x : Fin k → ZMod q) (y : G) : PMF (G × ZMod q × (Fin k → ZMod q)) :=
  ((okamotoSigma q g).commit x y).bind fun ⟨t, r⟩ =>
    (adv t).map fun c => (t, c, (okamotoSigma q g).respond x y r c)

/-- Closed-form point mass of `interactiveView` when `repRel g x y` holds, independent of `x`. -/
theorem interactiveView_apply {k : ℕ} (g : Fin k → G) (adv : G → PMF (ZMod q))
    {x : Fin k → ZMod q} {y : G} (hxy : repRel g x y)
    (t₀ : G) (c₀ : ZMod q) (z₀ : Fin k → ZMod q) :
    interactiveView g adv x y (t₀, c₀, z₀) =
      if ∑ j, z₀ j • g j = t₀ + c₀ • y then
        (Fintype.card (Fin k → ZMod q) : ℝ≥0∞)⁻¹ * adv t₀ c₀
      else 0 := by
  dsimp only [interactiveView, okamotoSigma, linear]
  rw [PMF.bind_map, PMF.bind_apply]
  simp only [PMF.uniformOfFintype_apply, Function.Embedding.refl_apply, Function.comp_apply]
  have hsingle : ∀ r : Fin k → ZMod q,
      ((adv (repMap q g r)).map fun c => (repMap q g r, c, r + c • x)) (t₀, c₀, z₀) =
        if t₀ = repMap q g r ∧ z₀ = r + c₀ • x then adv (repMap q g r) c₀ else 0 := by
    intro r
    rw [PMF.map_apply, tsum_eq_single c₀]
    · by_cases hL : t₀ = repMap q g r ∧ z₀ = r + c₀ • x
      · simp only [hL, and_self, ↓reduceIte]
      · have hR : (t₀, c₀, z₀) ≠ (repMap q g r, c₀, r + c₀ • x) := by
          intro h
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨ht, _, hz⟩
          exact hL ⟨ht, hz⟩
        simp only [hL, hR, ↓reduceIte]
    · intro c hc
      have hR : (t₀, c₀, z₀) ≠ (repMap q g r, c, r + c • x) := by
        intro h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨_, hcc, _⟩
        exact hc hcc.symm
      simp only [hR, ↓reduceIte]
  have htsum :
      (∑' r : Fin k → ZMod q, (Fintype.card (Fin k → ZMod q) : ℝ≥0∞)⁻¹ *
        ((adv (repMap q g r)).map fun c => (repMap q g r, c, r + c • x)) (t₀, c₀, z₀)) =
      ∑' r : Fin k → ZMod q, (Fintype.card (Fin k → ZMod q) : ℝ≥0∞)⁻¹ *
        if t₀ = repMap q g r ∧ z₀ = r + c₀ • x then adv (repMap q g r) c₀ else 0 :=
    tsum_congr fun r => congrArg _ (hsingle r)
  rw [htsum]
  rw [tsum_eq_single (z₀ - c₀ • x)]
  · have hsum : repMap q g (z₀ - c₀ • x) = (∑ j, z₀ j • g j) - c₀ • y := by
      rw [map_sub, map_smul, repMap_apply, repMap_apply, hxy]
    rw [sub_add_cancel, hsum]
    by_cases heq : ∑ j, z₀ j • g j = t₀ + c₀ • y
    · have ht : t₀ = (∑ j, z₀ j • g j) - c₀ • y := eq_sub_of_add_eq heq.symm
      rw [ite_eq_left_iff.mpr fun h => (h heq).elim,
        ite_eq_left_iff.mpr fun h => (h ⟨ht, rfl⟩).elim, ← ht]
    · have ht : ¬ (t₀ = (∑ j, z₀ j • g j) - c₀ • y ∧ z₀ = z₀) := by
        intro h
        exact heq (eq_add_of_sub_eq h.left.symm)
      rw [ite_eq_right_iff.mpr fun h => (heq h).elim,
        ite_eq_right_iff.mpr fun h => (ht h).elim, mul_zero]
  · intro r hr
    have hfalse : ¬ (t₀ = repMap q g r ∧ z₀ = r + c₀ • x) := by
      intro h
      exact hr (eq_sub_of_add_eq h.right.symm)
    rw [ite_eq_right_iff.mpr fun h => (hfalse h).elim, mul_zero]

/-- Interactive witness indistinguishability: for any adaptive malicious verifier `adv` and any
two valid representations `x, x'` of `y`, the interactive views are identically distributed. -/
theorem okamoto_interactiveWI {k : ℕ} (g : Fin k → G) (adv : G → PMF (ZMod q))
    {x x' : Fin k → ZMod q} {y : G} (hx : repRel g x y) (hx' : repRel g x' y) :
    interactiveView g adv x y = interactiveView g adv x' y := by
  ext ⟨t₀, c₀, z₀⟩
  rw [interactiveView_apply g adv hx t₀ c₀ z₀, interactiveView_apply g adv hx' t₀ c₀ z₀]

/-- `okamotoSigma q g` has unique responses at `y` if and only if `g` is `ZMod q`-linearly
independent. -/
theorem okamoto_uniqueResponsesAt_iff {k : ℕ} (g : Fin k → G) (y : G) :
    (okamotoSigma q g).UniqueResponsesAt y ↔ LinearIndependent (ZMod q) g := by
  rw [okamotoSigma, linear_uniqueResponsesAt_iff, injective_iff_map_eq_zero,
    Fintype.linearIndependent_iff]
  simp only [repMap_apply, funext_iff, Pi.zero_apply]

/-- `okamotoSigma q g` has unique responses everywhere if and only if `g` is `ZMod q`-linearly
independent. -/
theorem okamoto_uniqueResponses_iff {k : ℕ} (g : Fin k → G) :
    (okamotoSigma q g).UniqueResponses ↔ LinearIndependent (ZMod q) g := by
  refine ⟨fun h => (okamoto_uniqueResponsesAt_iff g 0).mp (h 0), fun h y => ?_⟩
  exact (okamoto_uniqueResponsesAt_iff g y).mpr h

end Protocol

section Prime

variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Two-generator failure of unique responses whenever `g₂ = α • g₁` (e.g., in any 1D prime-order
group). -/
theorem okamoto_not_uniqueResponses_of_twoGen_smul [DecidableEq G] (g₁ : G) (α : ZMod q) :
    ¬ (okamoto2Sigma q g₁ (α • g₁)).UniqueResponses := by
  rw [okamoto2Sigma, okamoto_uniqueResponses_iff, Fintype.linearIndependent_iff]
  push Not
  refine ⟨![α, -1], ?_, 1, by simp⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul,
    add_neg_cancel]

/-- Special soundness of `okamotoSigma q g` when `q` is prime, using `extract`. -/
theorem okamoto_specialSoundness [DecidableEq G] {k : ℕ} (g : Fin k → G) :
    (okamotoSigma q g).SpecialSoundness (repRel g) extract :=
  (linear_specialSoundness (fun _ => repMap q g) id (Function.Embedding.refl (ZMod q))).mono
    fun _ _ h => (repRel_iff_repMap g _ _).mpr h

/-- Exact discrete-log extraction for `k = 2`: given `g₁ ≠ 0`, `g₂ = α • g₁`, and two distinct
valid representations `x ≠ x'` of `y`, we have `x 1 ≠ x' 1` and
`(x' 0 - x 0) * (x 1 - x' 1)⁻¹ = α`. -/
theorem extractDLog_twoGen {g₁ g₂ y : G} {α : ZMod q} (hg₁ : g₁ ≠ 0) (hgen : g₂ = α • g₁)
    {x x' : Fin 2 → ZMod q} (hx : repRel2 g₁ g₂ x y) (hx' : repRel2 g₁ g₂ x' y) (hne : x ≠ x') :
    x 1 ≠ x' 1 ∧ (x' 0 - x 0) * (x 1 - x' 1)⁻¹ = α := by
  have hdiff : ((x 0 - x' 0) + (x 1 - x' 1) * α) • g₁ = 0 := by
    calc ((x 0 - x' 0) + (x 1 - x' 1) * α) • g₁
        = (x 0 • g₁ + x 1 • (α • g₁)) - (x' 0 • g₁ + x' 1 • (α • g₁)) := by
            simp only [add_smul, sub_smul, mul_smul]
            abel
      _ = y - y := by rw [← hgen, hx, hx']
      _ = 0 := sub_self y
  have hzero : (x 0 - x' 0) + (x 1 - x' 1) * α = 0 := by
    by_contra hc
    exact hg₁ (by
      calc g₁ = ((x 0 - x' 0) + (x 1 - x' 1) * α)⁻¹ •
              (((x 0 - x' 0) + (x 1 - x' 1) * α) • g₁) := by
            rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        _ = 0 := by rw [hdiff, smul_zero])
  have h1 : x 1 ≠ x' 1 := by
    intro h1eq
    apply hne
    ext j
    fin_cases j
    · have h0 : x 0 - x' 0 = 0 := by
        simpa [h1eq] using hzero
      exact sub_eq_zero.mp h0
    · exact h1eq
  have hsub : x 1 - x' 1 ≠ 0 := sub_ne_zero.mpr h1
  have hmul : (x 1 - x' 1) * α = x' 0 - x 0 := by
    calc (x 1 - x' 1) * α = -(x 0 - x' 0) := eq_neg_of_add_eq_zero_right hzero
      _ = x' 0 - x 0 := neg_sub (x 0) (x' 0)
  refine ⟨h1, ?_⟩
  calc (x' 0 - x 0) * (x 1 - x' 1)⁻¹
      = ((x 1 - x' 1) * α) * (x 1 - x' 1)⁻¹ := by rw [hmul]
    _ = α := by rw [mul_comm, inv_mul_cancel_left₀ hsub]

/-- Pigeonhole failure of unique responses whenever `Fintype.card G < q ^ k`. -/
theorem okamoto_not_uniqueResponses_of_card_lt [Fintype G] [DecidableEq G] {k : ℕ}
    (g : Fin k → G) (hlt : Fintype.card G < q ^ k) :
    ¬ (okamotoSigma q g).UniqueResponses := by
  intro hu
  have hinj : Function.Injective (repMap q g) :=
    (linear_uniqueResponsesAt_iff (fun _ => repMap q g) id
      (Function.Embedding.refl (ZMod q))).mp (hu 0)
  have hle : Fintype.card (Fin k → ZMod q) ≤ Fintype.card G :=
    Fintype.card_le_of_injective (repMap q g) hinj
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle
  omega

/-- For any order-`q` group (`Fintype.card G = q`) and `2 ≤ k`, `okamotoSigma q g` never has
unique responses. -/
theorem okamoto_not_uniqueResponses_of_card_eq [Fintype G] [DecidableEq G] {k : ℕ}
    (g : Fin k → G) (hcard : Fintype.card G = q) (hk : 2 ≤ k) :
    ¬ (okamotoSigma q g).UniqueResponses := by
  refine okamoto_not_uniqueResponses_of_card_lt g ?_
  rw [hcard]
  have hq : 1 < q := (Fact.out : q.Prime).one_lt
  have hq2 : q < q ^ 2 := by nlinarith
  have hpow : q ^ 2 ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk
  omega

end Prime

end Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId
