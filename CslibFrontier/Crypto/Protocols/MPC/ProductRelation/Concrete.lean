/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.ProductRelation.AuthenticatedTriple
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete soundness and simulation privacy bounds for `ProductRelation` and `AuthenticatedTriple`

This module lifts the corrupt-dealer soundness bounds and exact simulation privacy results of
`CslibFrontier/Crypto/Protocols/MPC/ProductRelation.lean`,
`CslibFrontier/Crypto/Protocols/MPC/ProductRelation/AuthenticatedTriple.lean`, and
`CslibFrontier/Crypto/Protocols/MPC/ProductRelation/Privacy.lean` to `Cslib.Crypto.Game.SuccWithin`
and `Cslib.Crypto.Game.IndistinguishableWithin`:

1. **Corrupt-dealer soundness and completeness refutation (`productRelation_succWithin`,
   `not_productRelation_succWithin_of_relations`, `macVerifyOpening_succWithin`,
   `authTriple_succWithin`)**:
   - Under `2 * m n < q n` (`q n` prime), corrupt dealer messages failing `ProductRelations` make
     `honestPartiesRun` accept with probability at most `(2 * m n) / (q n - m n - 1)`.
   - Conversely, on any honest dealer output supporting valid `ProductRelations`, acceptance
     probability equals `1`, refuting any sub-`1` soundness bound.
   - Single-element MAC verification succeeds on tampered openings `(claimedVal, claimedMac)` with
     probability at most `1 / q n`, and 7-relation authenticated triple checking rejects invalid
     `PartyAuthTriple` outputs except with probability at most `14 / (q n - 8)`.
2. **Exact `0`-error corrupt-party simulation privacy (`productRelationP1_indistinguishableWithin`,
   `productRelationP2_indistinguishableWithin`, `authTripleP1_indistinguishableWithin`,
   `authTripleP2_indistinguishableWithin`)**:
   Under valid input distributions (`ProductRelations` / `AuthTripleInstance.Valid` on support),
   real and simulated views are `0`-indistinguishable over arbitrary `{Resource, Within}`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ProductRelation

open Cslib Cslib.Crypto
open scoped ENNReal NNReal

/-! ### 1. Corrupt-dealer soundness, completeness refutation, and MAC forgery -/

private theorem map_or_apply_true (p : PMF (Bool × Bool)) :
    (p.map fun res => res.1 || res.2) true =
      p.toOuterMeasure { res : Bool × Bool | res.1 = true ∨ res.2 = true } := by
  rw [PMF.map_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun res => ?_
  by_cases h : res.1 = true ∨ res.2 = true
  · have hb : (res.1 || res.2) = true := by simpa [Bool.or_eq_true] using h
    simp [hb, h]
  · have hb : (res.1 || res.2) = false := by
      cases h1 : res.1 <;> cases h2 : res.2 <;> simp_all
    simp [hb, h]

/-- Acceptance game for `honestPartiesRun` on corrupt dealer messages `(d n).1, (d n).2`. -/
@[expose] noncomputable def productRelationSoundnessGame (q m : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hm : ∀ n, 2 * m n < q n)
    (d : (n : ℕ) → PartyDeal (q n) (m n) × PartyDeal (q n) (m n)) (n : ℕ) : Game :=
  (ProbComp.eval (honestPartiesRun (q n) (m n) (hm n) (d n).1 (d n).2)).map fun res =>
    res.1 || res.2

/-- **Unconditional corrupt-dealer soundness (`Game.SuccWithin`)**: for prime `q n > 2 * m n`, every
corrupt-dealer class `Within` whose messages fail `ProductRelations` satisfies `Game.SuccWithin`
at error `(2 * m n : ℝ≥0) / ((q n - m n - 1 : ℕ) : ℝ≥0)`. -/
theorem productRelation_succWithin {Resource : Type*} (q m : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hm : ∀ n, 2 * m n < q n)
    (Within : ℕ → Resource →
      ((n : ℕ) → PartyDeal (q n) (m n) × PartyDeal (q n) (m n)) → Prop)
    (hnot : ∀ n r d, Within n r d → ¬ ProductRelations (d n).1.triples (d n).2.triples) :
    Game.SuccWithin (productRelationSoundnessGame q m hm) Within
      (fun n _ => (2 * m n : ℝ≥0) / ((q n - m n - 1 : ℕ) : ℝ≥0)) := by
  intro n r d hd
  have hle := eval_honestPartiesRun_accept_le (hm n) (hnot n r d hd)
  rw [productRelationSoundnessGame, Game.succProbability, map_or_apply_true]
  have hprime := (Fact.out (p := Nat.Prime (q n))).two_le
  have hlt : q n - m n - 1 ≠ 0 := by have := hm n; omega
  have htop : ((2 * m n : ℝ≥0∞) / ((q n - m n - 1 : ℕ) : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top _))
      (Nat.cast_ne_zero.mpr hlt)
  have hnn := ENNReal.toNNReal_mono htop hle
  simpa only [ENNReal.toNNReal_div, ENNReal.toNNReal_mul, ENNReal.toNNReal_ofNat,
    ENNReal.toNNReal_natCast] using hnn

/-- **Necessity of `¬ ProductRelations` for soundness**: if `(t₁, t₂)` satisfies `ProductRelations`
and `d` outputs a pair in `(ProbComp.eval (deal t₁ t₂)).support` at `n₀`, then
`honestProtocol` accepts with probability `1`, refuting any `ε n₀ r₀ < 1`. -/
theorem not_productRelation_succWithin_of_relations {Resource : Type*} (q m : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hm : ∀ n, 2 * m n < q n)
    (t₁ : ∀ n, Fin (m n) → Cslib.Crypto.Protocols.MPC.Beaver.TripleShare (ZMod (q n)))
    (t₂ : ∀ n, Fin (m n) → Cslib.Crypto.Protocols.MPC.Beaver.TripleShare (ZMod (q n)))
    {Within : ℕ → Resource →
      ((n : ℕ) → PartyDeal (q n) (m n) × PartyDeal (q n) (m n)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n₀ : ℕ) (r₀ : Resource)
    (hrel : ProductRelations (t₁ n₀) (t₂ n₀))
    (d : (n : ℕ) → PartyDeal (q n) (m n) × PartyDeal (q n) (m n))
    (hsupp : d n₀ ∈ (ProbComp.eval (deal (t₁ n₀) (t₂ n₀))).support)
    (hW : Within n₀ r₀ d) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (productRelationSoundnessGame q m hm) Within ε := by
  have hpure := eval_honestProtocol_eq_pure (hm n₀) hrel
  rw [ProbComp.eval_bind] at hpure
  have heq := congrArg (fun p => p (true, true)) hpure
  simp only [PMF.bind_apply, PMF.pure_apply, ↓reduceIte] at heq
  have hone : (ProbComp.eval (honestPartiesRun (q n₀) (m n₀) (hm n₀) (d n₀).1 (d n₀).2))
      (true, true) = 1 := by
    by_contra hne
    have hlt : (ProbComp.eval (honestPartiesRun (q n₀) (m n₀) (hm n₀) (d n₀).1 (d n₀).2))
        (true, true) < 1 := lt_of_le_of_ne (PMF.coe_le_one _ _) hne
    have hstrict :
        (∑' dd, (ProbComp.eval (deal (t₁ n₀) (t₂ n₀))) dd *
          (ProbComp.eval (honestPartiesRun (q n₀) (m n₀) (hm n₀) dd.1 dd.2)) (true, true)) <
          ∑' dd, (ProbComp.eval (deal (t₁ n₀) (t₂ n₀))) dd * 1 := by
      refine ENNReal.tsum_lt_tsum (i := d n₀) (heq ▸ ENNReal.one_ne_top)
        (fun dd => by gcongr; exact PMF.coe_le_one _ _) ?_
      exact ENNReal.mul_lt_mul_right hsupp (PMF.apply_ne_top _ _) hlt
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] at hstrict
    exact (ne_of_lt hstrict) heq
  intro hsec
  have hle := hsec n₀ r₀ d hW
  rw [productRelationSoundnessGame, Game.succProbability] at hle
  have h1 : (1 : ℝ≥0∞) ≤
      ((ProbComp.eval (honestPartiesRun (q n₀) (m n₀) (hm n₀) (d n₀).1 (d n₀).2)).map
        fun res => res.1 || res.2) true := by
    rw [PMF.map_apply]
    calc
      (1 : ℝ≥0∞) = (ProbComp.eval (honestPartiesRun (q n₀) (m n₀) (hm n₀) (d n₀).1 (d n₀).2))
          (true, true) := hone.symm
      _ ≤ _ := by
        simpa using le_tsum (fun res => if true = (res.1 || res.2) then
          (ProbComp.eval (honestPartiesRun (q n₀) (m n₀) (hm n₀) (d n₀).1 (d n₀).2)) res
          else 0) (true, true)
  have h1nn : (1 : ℝ≥0) ≤ ε n₀ r₀ := by
    have := (ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) h1).trans hle
    simpa using this
  exact not_lt_of_ge h1nn hε

/-- Single-element MAC verification game over uniform key `key : ZMod (q n)`. -/
@[expose] noncomputable def macVerifyOpeningGame (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (trueVal trueMac honestVal : (n : ℕ) → ZMod (q n))
    (claimed : (n : ℕ) → ZMod (q n) × ZMod (q n)) (n : ℕ) : Game :=
  (Probability.PMF.uniformOfFintype (ZMod (q n))).map fun key =>
    decide (verifyOpening key (honestVal n) (key * (trueVal n + honestVal n) - trueMac n)
      (claimed n).1 (claimed n).2)

/-- **Unconditional single-element MAC forgery bound (`Game.SuccWithin`, `1 / q`)**: for prime
`q n`, every tampered opening `(claimed n) ≠ (trueVal n, trueMac n)` is accepted with
probability at most `(q n : ℝ≥0)⁻¹`. -/
theorem macVerifyOpening_succWithin {Resource : Type*} (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (trueVal trueMac honestVal : (n : ℕ) → ZMod (q n))
    (Within : ℕ → Resource → ((n : ℕ) → ZMod (q n) × ZMod (q n)) → Prop)
    (hne : ∀ n r claimed, Within n r claimed → claimed n ≠ (trueVal n, trueMac n)) :
    Game.SuccWithin (macVerifyOpeningGame q trueVal trueMac honestVal) Within
      (fun n _ => (q n : ℝ≥0)⁻¹) := by
  intro n r claimed hW
  have hle := toOuterMeasure_verifyOpening_le (q := q n) (trueVal := trueVal n)
    (trueMac := trueMac n) (honestVal := honestVal n)
    (claimedVal := (claimed n).1) (claimedMac := (claimed n).2)
    (by simpa only [Prod.mk.eta] using hne n r claimed hW)
  have hmap :
      ((Probability.PMF.uniformOfFintype (ZMod (q n))).map fun key =>
        decide (verifyOpening key (honestVal n)
          (key * (trueVal n + honestVal n) - trueMac n) (claimed n).1 (claimed n).2)) true =
      (Probability.PMF.uniformOfFintype (ZMod (q n))).toOuterMeasure
        { key : ZMod (q n) | verifyOpening key (honestVal n)
          (key * (trueVal n + honestVal n) - trueMac n) (claimed n).1 (claimed n).2 } := by
    rw [PMF.map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun key => ?_
    by_cases hk : verifyOpening key (honestVal n)
      (key * (trueVal n + honestVal n) - trueMac n) (claimed n).1 (claimed n).2 <;> simp [hk]
  rw [macVerifyOpeningGame, Game.succProbability, hmap]
  have hq : ((q n : ℝ≥0∞)⁻¹) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by
    exact_mod_cast (Fact.out (p := Nat.Prime (q n))).ne_zero)
  have hnn := ENNReal.toNNReal_mono hq hle
  simpa only [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] using hnn

/-- Acceptance game for `honestAuthPartiesRun` on corrupt dealer messages `(d n).1, (d n).2`. -/
@[expose] noncomputable def authTripleSoundnessGame (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hq : ∀ n, 14 < q n)
    (k1₁ k2₁ k1₂ k2₂ : (n : ℕ) → ZMod (q n))
    (d : (n : ℕ) → PartyDeal (q n) 7 × PartyDeal (q n) 7) (n : ℕ) : Game :=
  (ProbComp.eval (honestAuthPartiesRun (q n) (hq n) (k1₁ n) (k2₁ n) (k1₂ n) (k2₂ n)
    (d n).1 (d n).2)).map fun res => res.1 || res.2

/-- **Unconditional corrupt-dealer soundness for authenticated triples (`Game.SuccWithin`,
`14 / (q - 8)`)**: for prime `q n > 14`, every corrupt dealer failing `PartyAuthTriple.Valid`
makes `honestAuthPartiesRun` accept with probability at most
`(14 : ℝ≥0) / ((q n - 8 : ℕ) : ℝ≥0)`. -/
theorem authTriple_succWithin {Resource : Type*} (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hq : ∀ n, 14 < q n)
    (k1₁ k2₁ k1₂ k2₂ : (n : ℕ) → ZMod (q n))
    (Within : ℕ → Resource → ((n : ℕ) → PartyDeal (q n) 7 × PartyDeal (q n) 7) → Prop)
    (hnot : ∀ n r d, Within n r d →
      ¬ PartyAuthTriple.Valid (k1₁ n + k1₂ n) (k2₁ n + k2₂ n)
        (extractTriple (d n).1.triples) (extractTriple (d n).2.triples)) :
    Game.SuccWithin (authTripleSoundnessGame q hq k1₁ k2₁ k1₂ k2₂) Within
      (fun n _ => (14 : ℝ≥0) / ((q n - 8 : ℕ) : ℝ≥0)) := by
  intro n r d hd
  have hle := eval_honestAuthPartiesRun_accept_le (hq n) (k1₁ := k1₁ n) (k2₁ := k2₁ n)
    (k1₂ := k1₂ n) (k2₂ := k2₂ n) (hnot n r d hd)
  rw [authTripleSoundnessGame, Game.succProbability, map_or_apply_true]
  have hlt : q n - 8 ≠ 0 := by have := hq n; omega
  have htop : ((14 : ℝ≥0∞) / ((q n - 8 : ℕ) : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.div_ne_top (by simp) (Nat.cast_ne_zero.mpr hlt)
  have hnn := ENNReal.toNNReal_mono htop hle
  simpa only [ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat, ENNReal.toNNReal_natCast] using hnn

/-! ### 2. Exact `0`-error simulation privacy -/

/-- Real experiment game against corrupt `P₁` in `ProductRelation`. -/
@[expose] noncomputable def productRelationP1RealGame (q m : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (σ : ℕ → Type)
    (A : (n : ℕ) → CorruptP1Adversary (q n) (m n) (σ n)) (n : ℕ) : Game :=
  ProbComp.eval (experiment0P1 (q n) (m n) (A n))

/-- Simulated experiment game against corrupt `P₁` in `ProductRelation`. -/
@[expose] noncomputable def productRelationP1IdealGame (q m : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (σ : ℕ → Type)
    (A : (n : ℕ) → CorruptP1Adversary (q n) (m n) (σ n)) (n : ℕ) : Game :=
  ProbComp.eval (experiment1P1 (q n) (m n) (A n))

/-- **Exact `P₁` simulation privacy (`Game.IndistinguishableWithin`, `0` error)**: under
`2 * m n < q n`, any corrupt-`P₁` adversary class whose `chooseInputs` support satisfies
`ProductRelations` has advantage `0`. -/
theorem productRelationP1_indistinguishableWithin {Resource : Type*} (q m : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hm : ∀ n, 2 * m n < q n) (σ : ℕ → Type)
    (Within : ℕ → Resource → ((n : ℕ) → CorruptP1Adversary (q n) (m n) (σ n)) → Prop)
    (hrel : ∀ n r A, Within n r A → ∀ t₁ t₂ st,
      (t₁, t₂, st) ∈ (ProbComp.eval (A n).chooseInputs).support → ProductRelations t₁ t₂) :
    Game.IndistinguishableWithin (productRelationP1RealGame q m σ)
      (productRelationP1IdealGame q m σ) Within (fun _ _ => 0) := by
  intro n r A hW
  rw [productRelationP1RealGame, productRelationP1IdealGame,
    eval_experiment0P1_eq_experiment1P1 (hm n) (A n) (hrel n r A hW), Game.advantage_self]

/-- Real experiment game against corrupt `P₂` in `ProductRelation`. -/
@[expose] noncomputable def productRelationP2RealGame (q m : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hm : ∀ n, 2 * m n < q n) (σ : ℕ → Type)
    (A : (n : ℕ) → CorruptP2Adversary (q n) (m n) (σ n)) (n : ℕ) : Game :=
  ProbComp.eval (experiment0P2 (q n) (m n) (hm n) (A n))

/-- Simulated experiment game against corrupt `P₂` in `ProductRelation`. -/
@[expose] noncomputable def productRelationP2IdealGame (q m : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hm : ∀ n, 2 * m n < q n) (σ : ℕ → Type)
    (A : (n : ℕ) → CorruptP2Adversary (q n) (m n) (σ n)) (n : ℕ) : Game :=
  ProbComp.eval (experiment1P2 (q n) (m n) (hm n) (A n))

/-- **Exact `P₂` simulation privacy (`Game.IndistinguishableWithin`, `0` error)**: under
`2 * m n < q n`, any corrupt-`P₂` adversary class whose `chooseInputs` support satisfies
`ProductRelations` has advantage `0`. -/
theorem productRelationP2_indistinguishableWithin {Resource : Type*} (q m : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hm : ∀ n, 2 * m n < q n) (σ : ℕ → Type)
    (Within : ℕ → Resource → ((n : ℕ) → CorruptP2Adversary (q n) (m n) (σ n)) → Prop)
    (hrel : ∀ n r A, Within n r A → ∀ t₁ t₂ st,
      (t₁, t₂, st) ∈ (ProbComp.eval (A n).chooseInputs).support → ProductRelations t₁ t₂) :
    Game.IndistinguishableWithin (productRelationP2RealGame q m hm σ)
      (productRelationP2IdealGame q m hm σ) Within (fun _ _ => 0) := by
  intro n r A hW
  rw [productRelationP2RealGame, productRelationP2IdealGame,
    eval_experiment0P2_eq_experiment1P2 (hm n) (A n) (hrel n r A hW), Game.advantage_self]

/-- Real experiment game against corrupt `P₁` in `AuthenticatedTriple`. -/
@[expose] noncomputable def authTripleP1RealGame (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (σ : ℕ → Type)
    (A : (n : ℕ) → AuthCorruptP1Adversary (q n) (σ n)) (n : ℕ) : Game :=
  ProbComp.eval (experiment0P1 (q n) 7 (A n).toProductAdversary)

/-- Simulated experiment game against corrupt `P₁` in `AuthenticatedTriple`. -/
@[expose] noncomputable def authTripleP1IdealGame (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (σ : ℕ → Type)
    (A : (n : ℕ) → AuthCorruptP1Adversary (q n) (σ n)) (n : ℕ) : Game :=
  ProbComp.eval (experiment1P1 (q n) 7 (A n).toProductAdversary)

/-- **Exact `P₁` authenticated-triple privacy (`Game.IndistinguishableWithin`, `0` error)**: under
prime `q n > 14` and `AuthTripleInstance.Valid` on `chooseInputs` support, advantage is `0`. -/
theorem authTripleP1_indistinguishableWithin {Resource : Type*} (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hq : ∀ n, 14 < q n) (σ : ℕ → Type)
    (Within : ℕ → Resource → ((n : ℕ) → AuthCorruptP1Adversary (q n) (σ n)) → Prop)
    (hvalid : ∀ n r A, Within n r A → ∀ inst st,
      (inst, st) ∈ (ProbComp.eval (A n).chooseInputs).support → inst.Valid) :
    Game.IndistinguishableWithin (authTripleP1RealGame q σ)
      (authTripleP1IdealGame q σ) Within (fun _ _ => 0) := by
  intro n r A hW
  rw [authTripleP1RealGame, authTripleP1IdealGame,
    eval_authExperiment0P1_eq_experiment1P1 (hq n) (A n) (hvalid n r A hW), Game.advantage_self]

/-- Real experiment game against corrupt `P₂` in `AuthenticatedTriple`. -/
@[expose] noncomputable def authTripleP2RealGame (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hq : ∀ n, 14 < q n) (σ : ℕ → Type)
    (A : (n : ℕ) → AuthCorruptP2Adversary (q n) (σ n)) (n : ℕ) : Game :=
  ProbComp.eval (experiment0P2 (q n) 7 (hq n) (A n).toProductAdversary)

/-- Simulated experiment game against corrupt `P₂` in `AuthenticatedTriple`. -/
@[expose] noncomputable def authTripleP2IdealGame (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hq : ∀ n, 14 < q n) (σ : ℕ → Type)
    (A : (n : ℕ) → AuthCorruptP2Adversary (q n) (σ n)) (n : ℕ) : Game :=
  ProbComp.eval (experiment1P2 (q n) 7 (hq n) (A n).toProductAdversary)

/-- **Exact `P₂` authenticated-triple privacy (`Game.IndistinguishableWithin`, `0` error)**: under
prime `q n > 14` and `AuthTripleInstance.Valid` on `chooseInputs` support, advantage is `0`. -/
theorem authTripleP2_indistinguishableWithin {Resource : Type*} (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hq : ∀ n, 14 < q n) (σ : ℕ → Type)
    (Within : ℕ → Resource → ((n : ℕ) → AuthCorruptP2Adversary (q n) (σ n)) → Prop)
    (hvalid : ∀ n r A, Within n r A → ∀ inst st,
      (inst, st) ∈ (ProbComp.eval (A n).chooseInputs).support → inst.Valid) :
    Game.IndistinguishableWithin (authTripleP2RealGame q hq σ)
      (authTripleP2IdealGame q hq σ) Within (fun _ _ => 0) := by
  intro n r A hW
  rw [authTripleP2RealGame, authTripleP2IdealGame,
    eval_authExperiment0P2_eq_experiment1P2 (hq n) (A n) (hvalid n r A hW), Game.advantage_self]

end Cslib.Crypto.Protocols.MPC.ProductRelation
