/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff.CCAAttack
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff.Coupling
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.HashFamily.Uniform
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Ring

/-!
# Information-theoretic 4-round strong Luby–Rackoff bounds

This module proves the information-theoretic bidirectional (chosen-ciphertext) security bound for
the four-round Feistel network with independent uniform random round functions
`f₁, f₂, f₃, f₄ : G → G` ([LubyRackoff1988]; see [BonehShoup2023], Section 4.1.3 for strongly
secure block ciphers):

* Any adaptive `Q`-query bidirectional adversary distinguishes `feistel4StrongRandomRoundsGame`
  from the ideal random-permutation game `idealStrongGame` with advantage at most
  `2 * Q.choose 2 / |G| + 2 * Q.choose 2 / |G| ^ 2` (with the concrete constant coming from this
  proof).
* Specializing to `BitString n` (block size `2n`) gives the concrete error bound
  `2 * Q.choose 2 / 2 ^ n + 2 * Q.choose 2 / (2 ^ n) ^ 2`.

## Main definitions

* `Cslib.Crypto.LubyRackoff.feistel4StrongRandomRoundsGame`: 4-round strong (bidirectional)
  Feistel game with four independent uniform random round functions `f₁, f₂, f₃, f₄ : G → G`.

## Main results

* `Cslib.Crypto.LubyRackoff.feistel4StrongRandomRoundsGame_apply_le`,
  `Cslib.Crypto.LubyRackoff.idealStrongGame_apply_le_feistel4StrongRandomRoundsGame`: two-sided
  `ℝ≥0∞` probability comparisons against `idealStrongGame`.
* `Cslib.Crypto.LubyRackoff.advantage_feistel4StrongRandomRoundsGame_idealStrongGame_le`,
  `Cslib.Crypto.LubyRackoff.advantage_feistel4StrongRandomRoundsGame_bitString_le`: 4-round
  information-theoretic strong-PRP bounds over a finite group `G` and over `BitString n`.

## Implementation notes

Fixing the outer round functions `f₁, f₄`, the inner rounds `f₂, f₃` are coupled to the forgetful
bidirectional lazy sampler `RandomPermutation.forgetfulAnswer` using the shared `TwoStepParams`
machinery in `LubyRackoff.Coupling`. Good partial-bijection traces are packaged in the `Prop`-
valued structure `IsGoodCache4`, so the Round-1 (`u`) and Round-4 (`v`) collision probabilities
average cleanly over `f₁` and `-f₄` via Δ-universality of uniform random functions, while
`RandomPermutation`'s forgetful-to-uniform permutation bound supplies the remaining `|G|⁻²` terms.

## References

* [M. Luby, C. Rackoff, *How to Construct Pseudorandom Permutations from Pseudorandom
  Functions*][LubyRackoff1988].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 4.1.3.
-/

@[expose] public section

namespace Cslib.Crypto.LubyRackoff

open Cslib.Probability Coupling RandomPermutation
open scoped ENNReal NNReal

/-- A `Q`-bounded partial-bijection trace `c` with pairwise-distinct domain and range entries. -/
private structure IsGoodCache4 {G : Type} (Q : ℕ) (c : Cache (G × G)) : Prop where
  /-- Plaintext (domain) entries in the trace are pairwise distinct. -/
  dom_pairwise : c.Pairwise (fun x y => x.1 ≠ y.1)
  /-- Ciphertext (range) entries in the trace are pairwise distinct. -/
  range_pairwise : c.Pairwise (fun x y => x.2 ≠ y.2)
  /-- The trace records at most `Q` query-response pairs. -/
  length_le : c.length ≤ Q

section Strong4

variable {G : Type} [AddGroup G] [Fintype G] [DecidableEq G]

/-- 4-round Feistel strong (bidirectional) game with four independent uniform random round
functions `f₁, f₂, f₃, f₄ : G → G`. -/
noncomputable def feistel4StrongRandomRoundsGame
    (program : OracleComp (fun _ : Bool × (G × G) => G × G) Bool) : Game := do
  let f₁ ← PMF.uniformOfFintype (G → G)
  let f₂ ← PMF.uniformOfFintype (G → G)
  let f₃ ← PMF.uniformOfFintype (G → G)
  let f₄ ← PMF.uniformOfFintype (G → G)
  OracleComp.interpret (feistelStrongOracle (feistel4 f₁ f₂ f₃ f₄)) program

/-- 4-round strong Feistel game with fixed outer round functions `f₁, f₄ : G → G` and independent
uniform random inner round functions `f₂, f₃ : G → G`. -/
private noncomputable def feistel4StrongFixedGame (f₁ f₄ : G → G)
    (program : OracleComp (fun _ : Bool × (G × G) => G × G) Bool) : Game := do
  let f₂ ← PMF.uniformOfFintype (G → G)
  let f₃ ← PMF.uniformOfFintype (G → G)
  OracleComp.interpret (feistelStrongOracle (feistel4 f₁ f₂ f₃ f₄)) program

private theorem feistel4StrongRandomRoundsGame_eq_bind_fixed
    (program : OracleComp (fun _ : Bool × (G × G) => G × G) Bool) :
    feistel4StrongRandomRoundsGame program = (do
      let f₁ ← PMF.uniformOfFintype (G → G)
      let f₄ ← PMF.uniformOfFintype (G → G)
      feistel4StrongFixedGame f₁ f₄ program) := by
  simp only [feistel4StrongRandomRoundsGame, feistel4StrongFixedGame,
    Probability.PMF.monad_bind_eq_bind]
  pmf_swap

/-- Reference execution of `program` under the forgetful bidirectional lazy sampler. -/
private noncomputable def forgetfulStrongRun
    (program : OracleComp (fun _ : Bool × (G × G) => G × G) Bool) :
    PMF (Bool × Cache (G × G)) :=
  (OracleComp.interpret forgetfulAnswer (liftBoolProd program)).run []

/-- Round-4 intermediate collision predicate `v = wz.2 - f₄ wz.1`. -/
private def hasVCollision4 (f₄ : G → G) (qc : List ((G × G) × (G × G))) : Bool :=
  hasColl (fun (_, (w, z)) => z - f₄ w) qc

/-- Outer-round collision in `qc`: Round-1 `u` collision or Round-4 `v` collision. -/
private def hasCollision4 (f₁ f₄ : G → G) (qc : List ((G × G) × (G × G))) : Bool :=
  hasUCollision f₁ qc || hasVCollision4 f₄ qc

/-- Two-step inner-round coupling for `feistel4StrongFixedGame` against
`RandomPermutation.forgetfulAnswer`. -/
private theorem feistel4StrongFixedGame_and_forgetful_le (f₁ f₄ : G → G)
    (program : OracleComp (fun _ : Bool × (G × G) => G × G) Bool) (b : Bool) :
    feistel4StrongFixedGame f₁ f₄ program b ≤
        ((forgetfulStrongRun program).map Prod.fst) b +
          (forgetfulStrongRun program).toOuterMeasure {x | hasCollision4 f₁ f₄ x.2 = true} ∧
      ((forgetfulStrongRun program).map Prod.fst) b ≤
        feistel4StrongFixedGame f₁ f₄ program b +
          (forgetfulStrongRun program).toOuterMeasure {x | hasCollision4 f₁ f₄ x.2 = true} := by
  let invOut : G × G ≃ G × G := (Equiv.prodComm G G).trans (feistelRoundEquiv f₁).symm
  let params : PermQuery (G × G) → TwoStepParams G
    | .forward p =>
      ⟨false, p.1 + f₁ p.2, Equiv.addLeft p.2, Equiv.addLeft (p.1 + f₁ p.2), feistelRoundEquiv f₄⟩
    | .inverse wz =>
      ⟨true, wz.2 - f₄ wz.1, Equiv.subLeft wz.1, Equiv.subLeft (wz.2 - f₄ wz.1), invOut⟩
  refine apply_le_both_of_twoStep params (fun ((l, r), _) => l + f₁ r) (fun (_, (w, z)) => z - f₄ w)
    bidirDedupStep forgetfulAnswer (liftBoolProd program)
    (fun f₂ f₃ => OracleComp.interpret (feistelStrongOracle (feistel4 f₁ f₂ f₃ f₄)) program)
    (fun table => ?_) (fun q qc k₁ k₂ st hst hk => ?_) b
  · -- Each `params q` query matches `feistel4 f₁ f₂ f₃ f₄` in both forward and inverse directions.
    have hstep : (fun q => OracleComp.interpret (fun x => PMF.pure (table x)) (params q).query) =
        (fun q => PMF.pure (evalPerm
          (feistel4 f₁ (fun u => table (false, u)) (fun v => table (true, v)) f₄) q)) := by
      funext q
      cases q <;>
        simp [params, TwoStepParams.query, invOut, feistel4_apply, feistel4_symm_apply,
          feistelRound, feistelInvRound, feistel3_apply, feistel3_symm_apply, add_assoc]
    rw [hstep]
    exact (map_fst_interpret_bidirDedup_evalPerm _ _).trans
      (LubyRackoff.interpret_feistelStrongOracle_eq_liftBoolProd _ _).symm
  · -- Match forward/inverse cache hits directly and couple misses via `twoStep_miss_bind`.
    cases q with
    | forward p =>
      cases h : qc.lookup p with
      | some wz =>
        simpa only [bidirDedupStep_forward_of_some h, forgetfulAnswer_forward_of_some h,
          interp_norm, pmf_norm] using hk wz qc st hst
      | none =>
        rw [bidirDedupStep_forward_of_none h, forgetfulAnswer_forward_of_none h]
        simp only [interp_norm, pmf_norm]
        exact twoStep_miss_bind hst (fun wz => (p, wz)) (fun _ => rfl) (fun _ => rfl) k₁ k₂ hk
    | inverse wz =>
      cases h : invLookup qc wz with
      | some p =>
        simpa only [bidirDedupStep_inverse_of_some h, forgetfulAnswer_inverse_of_some h,
          interp_norm, pmf_norm] using hk p qc st hst
      | none =>
        rw [bidirDedupStep_inverse_of_none h, forgetfulAnswer_inverse_of_none h]
        simp only [interp_norm, pmf_norm]
        exact twoStep_miss_bind hst (fun p => (p, wz)) (fun _ => rfl) (fun _ => rfl) k₁ k₂ hk

private theorem tsum_uniform_toOuterMeasure_hasCollision4_le
    {prog : OracleComp (PermOracleSpec (G × G)) Bool} {Q : ℕ}
    (hQ : OracleComp.IsQueryBounded prog Q) :
    (∑' f₁ : G → G, PMF.uniformOfFintype (G → G) f₁ *
      ∑' f₄ : G → G, PMF.uniformOfFintype (G → G) f₄ *
        ((OracleComp.interpret forgetfulAnswer prog).run []).toOuterMeasure
          {x | hasCollision4 f₁ f₄ x.2 = true}) ≤
      2 * (Q.choose 2 : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞)⁻¹ +
        (Q.choose 2 : ℝ≥0∞) * (Fintype.card (G × G) : ℝ≥0∞)⁻¹ := by
  set d := (OracleComp.interpret forgetfulAnswer prog).run []
  set unif := PMF.uniformOfFintype (G → G)
  -- Restrict to good partial-bijection traces (cost `Q.choose 2 / |G × G|`) and split `u` vs `v`.
  have hsplit (f₁ f₄ : G → G) :
      d.toOuterMeasure {x | hasCollision4 f₁ f₄ x.2 = true} ≤
        d.toOuterMeasure {x | IsGoodCache4 Q x.2 ∧ hasUCollision f₁ x.2 = true} +
        (d.toOuterMeasure {x | IsGoodCache4 Q x.2 ∧ hasVCollision4 f₄ x.2 = true} +
          (Q.choose 2 : ℝ≥0∞) * (Fintype.card (G × G) : ℝ≥0∞)⁻¹) := by
    have hgood := toOuterMeasure_forgetfulAnswer_le_pairwise_and_length_le_add hQ
      (fun c => hasCollision4 f₁ f₄ c = true)
    have hunion :
        d.toOuterMeasure {x | (x.2.Pairwise (fun a b => a.1 ≠ b.1) ∧
            x.2.Pairwise (fun a b => a.2 ≠ b.2) ∧ x.2.length ≤ Q) ∧
            hasCollision4 f₁ f₄ x.2 = true} ≤
          d.toOuterMeasure {x | IsGoodCache4 Q x.2 ∧ hasUCollision f₁ x.2 = true} +
            d.toOuterMeasure {x | IsGoodCache4 Q x.2 ∧ hasVCollision4 f₄ x.2 = true} := by
      refine (MeasureTheory.measure_mono (μ := d.toOuterMeasure)
        (t := {x | IsGoodCache4 Q x.2 ∧ hasUCollision f₁ x.2 = true} ∪
          {x | IsGoodCache4 Q x.2 ∧ hasVCollision4 f₄ x.2 = true}) ?_).trans
        (MeasureTheory.measure_union_le _ _)
      rintro _ ⟨⟨hd, hr, hl⟩, hc⟩
      exact ((Bool.or_eq_true _ _).mp hc).imp (⟨⟨hd, hr, hl⟩, ·⟩) (⟨⟨hd, hr, hl⟩, ·⟩)
    exact (hgood.trans (add_le_add hunion le_rfl)).trans_eq (add_assoc _ _ _)
  -- Bound the averaged Round-4 (`v`) and Round-1 (`u`) collision probabilities on good caches.
  have hV :
      (∑' f₄, unif f₄ * d.toOuterMeasure {x | IsGoodCache4 Q x.2 ∧ hasVCollision4 f₄ x.2 = true}) ≤
        Q.choose 2 * (Fintype.card G : ℝ≥0∞)⁻¹ := by
    simpa only [hasVCollision4, Prod.fst_swap, Prod.snd_swap, ← sub_eq_add_neg] using
      tsum_toOuterMeasure_hasColl_delta_le isDeltaUniversalHash_neg_uniformOfFintype
        (fun e : (G × G) × (G × G) => e.2.swap) d Prod.snd (fun x => IsGoodCache4 Q x.2) Q
        fun _ _ hg => ⟨hg.range_pairwise.imp fun h heq => h (Prod.swap_injective heq), hg.length_le⟩
  have hU :
      (∑' f₁, unif f₁ * d.toOuterMeasure {x | IsGoodCache4 Q x.2 ∧ hasUCollision f₁ x.2 = true}) ≤
        Q.choose 2 * (Fintype.card G : ℝ≥0∞)⁻¹ :=
    tsum_toOuterMeasure_hasColl_delta_le isDeltaUniversalHash_uniformOfFintype Prod.fst d Prod.snd
      (fun x => IsGoodCache4 Q x.2) Q fun _ _ hg => ⟨hg.dom_pairwise, hg.length_le⟩
  -- Integrate first over `f₄` and then over `f₁`.
  have hinner (f₁ : G → G) :
      ∑' f₄, unif f₄ * d.toOuterMeasure {x | hasCollision4 f₁ f₄ x.2 = true} ≤
        d.toOuterMeasure {x | IsGoodCache4 Q x.2 ∧ hasUCollision f₁ x.2 = true} +
          (Q.choose 2 * (Fintype.card G : ℝ≥0∞)⁻¹ +
            (Q.choose 2 : ℝ≥0∞) * (Fintype.card (G × G) : ℝ≥0∞)⁻¹) := by
    refine (Probability.PMF.tsum_mul_mono_support unif fun f₄ _ => hsplit f₁ f₄).trans ?_
    simp only [mul_add, tsum_add, Probability.PMF.tsum_mul_const]
    exact add_le_add le_rfl (add_le_add hV le_rfl)
  refine (Probability.PMF.tsum_mul_mono_support unif fun f₁ _ => hinner f₁).trans ?_
  simp only [mul_add, tsum_add, Probability.PMF.tsum_mul_const]
  exact (add_le_add hU le_rfl).trans_eq (by ring)

/-- **Information-theoretic 4-round strong Feistel bound in `ℝ≥0∞` (one-sided)**: for any adaptive
bidirectional program making at most `Q` forward or inverse queries,
`feistel4StrongRandomRoundsGame` accepts with probability at most `idealStrongGame` plus
`2 * Q.choose 2 * |G|⁻¹ + 2 * Q.choose 2 * |G × G|⁻¹`. -/
theorem feistel4StrongRandomRoundsGame_apply_le
    {program : OracleComp (fun _ : Bool × (G × G) => G × G) Bool} {Q : ℕ}
    (hQ : OracleComp.IsQueryBounded program Q) (b : Bool) :
    feistel4StrongRandomRoundsGame program b ≤
      idealStrongGame program b +
        (2 * (Q.choose 2 : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞)⁻¹ +
          2 * (Q.choose 2 : ℝ≥0∞) * (Fintype.card (G × G) : ℝ≥0∞)⁻¹) := by
  have hQ' := isQueryBounded_liftBoolProd hQ
  set unif := PMF.uniformOfFintype (G → G)
  -- Step 1: couple `feistel4StrongRandomRoundsGame` to `forgetfulStrongRun` via `f₁, f₄` average.
  have hstep : feistel4StrongRandomRoundsGame program b ≤
      ((forgetfulStrongRun program).map Prod.fst) b +
      (2 * (Q.choose 2 : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞)⁻¹ +
        (Q.choose 2 : ℝ≥0∞) * (Fintype.card (G × G) : ℝ≥0∞)⁻¹) := by
    rw [feistel4StrongRandomRoundsGame_eq_bind_fixed, Probability.PMF.monad_bind_eq_bind]
    simp only [PMF.bind_apply]
    refine (Probability.PMF.tsum_mul_mono_support unif fun f₁ _ =>
      Probability.PMF.tsum_mul_mono_support unif fun f₄ _ =>
        (feistel4StrongFixedGame_and_forgetful_le f₁ f₄ program b).1).trans ?_
    simp only [mul_add, tsum_add, Probability.PMF.tsum_mul_const]
    exact add_le_add le_rfl (tsum_uniform_toOuterMeasure_hasCollision4_le hQ')
  -- Step 2: switch from `forgetfulStrongRun` to `idealStrongGame` at cost `Q.choose 2 / |G × G|`.
  have hperm := forgetfulAnswer_bind_apply_le_uniformPerm hQ' PMF.pure b
  simp only [Probability.PMF.monad_bind_eq_bind, PMF.bind_pure,
    ← LubyRackoff.idealStrongGame_eq_bind_liftBoolProd] at hperm
  exact (hstep.trans (add_le_add hperm le_rfl)).trans_eq (by ring)

/-- **Reverse information-theoretic 4-round strong Feistel inequality in `ℝ≥0∞`**: for any adaptive
bidirectional program making at most `Q` forward or inverse queries, `idealStrongGame` accepts with
probability at most `feistel4StrongRandomRoundsGame` plus
`2 * Q.choose 2 * |G|⁻¹ + 2 * Q.choose 2 * |G × G|⁻¹`. -/
theorem idealStrongGame_apply_le_feistel4StrongRandomRoundsGame
    {program : OracleComp (fun _ : Bool × (G × G) => G × G) Bool} {Q : ℕ}
    (hQ : OracleComp.IsQueryBounded program Q) (b : Bool) :
    idealStrongGame program b ≤
      feistel4StrongRandomRoundsGame program b +
        (2 * (Q.choose 2 : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞)⁻¹ +
          2 * (Q.choose 2 : ℝ≥0∞) * (Fintype.card (G × G) : ℝ≥0∞)⁻¹) := by
  have hQ' := isQueryBounded_liftBoolProd hQ
  set unif := PMF.uniformOfFintype (G → G)
  set forgetVal := ((forgetfulStrongRun program).map Prod.fst) b
  -- Step 1: couple `forgetfulStrongRun` to `feistel4StrongRandomRoundsGame` averaged over `f₁, f₄`.
  have hstep :
      forgetVal ≤ feistel4StrongRandomRoundsGame program b +
        (2 * (Q.choose 2 : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞)⁻¹ +
          (Q.choose 2 : ℝ≥0∞) * (Fintype.card (G × G) : ℝ≥0∞)⁻¹) := by
    rw [feistel4StrongRandomRoundsGame_eq_bind_fixed, Probability.PMF.monad_bind_eq_bind]
    simp only [PMF.bind_apply]
    rw [← Probability.PMF.tsum_mul_const unif forgetVal]
    refine (Probability.PMF.tsum_mul_mono_support unif fun f₁ _ =>
      (Probability.PMF.tsum_mul_const unif forgetVal).symm.trans_le
        (Probability.PMF.tsum_mul_mono_support unif fun f₄ _ =>
          (feistel4StrongFixedGame_and_forgetful_le f₁ f₄ program b).2)).trans ?_
    simp only [mul_add, tsum_add]
    exact add_le_add le_rfl (tsum_uniform_toOuterMeasure_hasCollision4_le hQ')
  -- Step 2: switch from `idealStrongGame` to `forgetfulStrongRun` at cost `Q.choose 2 / |G × G|`.
  have hperm := uniformPerm_bind_apply_le_forgetful hQ' PMF.pure b
  simp only [Probability.PMF.monad_bind_eq_bind, PMF.bind_pure,
    ← LubyRackoff.idealStrongGame_eq_bind_liftBoolProd] at hperm
  exact (hperm.trans (add_le_add hstep le_rfl)).trans_eq (by ring)

/-- **Information-theoretic 4-round strong Feistel bound with random round functions**
(information-theoretic core of [LubyRackoff1988]; see [BonehShoup2023], Section 4.1.3 for strongly
secure block ciphers; the concrete constant comes from this proof): when all four round functions
`f₁, f₂, f₃, f₄ : G → G` are independent uniform random functions, any `Q`-query adaptive
chosen-ciphertext distinguisher has distinguishing advantage against a uniform random permutation
on `G × G` (`idealStrongGame`) at most
`2 * Q.choose 2 * |G|⁻¹ + 2 * Q.choose 2 * (|G|⁻¹) ^ 2`. -/
theorem advantage_feistel4StrongRandomRoundsGame_idealStrongGame_le
    {program : OracleComp (fun _ : Bool × (G × G) => G × G) Bool} {Q : ℕ}
    (hQ : OracleComp.IsQueryBounded program Q) :
    (Game.advantage (feistel4StrongRandomRoundsGame program)
      (idealStrongGame program) : ℝ) ≤
      2 * (Q.choose 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ +
        2 * (Q.choose 2 : ℝ) * ((Fintype.card G : ℝ)⁻¹) ^ 2 := by
  have h := Game.advantage_le_of_apply_le (by finiteness)
    (feistel4StrongRandomRoundsGame_apply_le hQ true)
    (idealStrongGame_apply_le_feistel4StrongRandomRoundsGame hQ true)
  ennreal_to_real at h
  rwa [Fintype.card_prod, Nat.cast_mul, mul_inv, ← sq] at h

/-- Concrete instantiation of the information-theoretic 4-round strong Feistel bound on
`BitString n` (block size `2n`): the information-theoretic chosen-ciphertext collision error is at
most `2 * Q.choose 2 / 2 ^ n + 2 * Q.choose 2 / (2 ^ n) ^ 2`. -/
theorem advantage_feistel4StrongRandomRoundsGame_bitString_le (n : ℕ)
    {program :
      OracleComp (fun _ : Bool × (BitString n × BitString n) => BitString n × BitString n) Bool}
    {Q : ℕ} (hQ : OracleComp.IsQueryBounded program Q) :
    (Game.advantage (feistel4StrongRandomRoundsGame program)
      (idealStrongGame program) : ℝ) ≤
      2 * (Q.choose 2 : ℝ) * ((2 : ℝ) ^ n)⁻¹ +
        2 * (Q.choose 2 : ℝ) * (((2 : ℝ) ^ n)⁻¹) ^ 2 := by
  simpa only [Fintype.card_pi, Fintype.card_fin, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Nat.cast_pow, Nat.cast_ofNat] using
    advantage_feistel4StrongRandomRoundsGame_idealStrongGame_le hQ

end Strong4

end Cslib.Crypto.LubyRackoff
