/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ProofOfKnowledge
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import Mathlib.Analysis.Real.Sqrt

/-!
# Concrete proof-of-knowledge bounds for Sigma protocols

This module equips `CslibFrontier.Crypto.Protocols.SigmaProtocol.ProofOfKnowledge` with concrete
`Game.SuccWithin` reductions, explicit prover time resources (`MaliciousProver.WithinTime`),
concrete-to-asymptotic recovery, and tight challenge-guessing witnesses.

* `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_acceptanceGame_of_le` and
  `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_acceptanceGame_of_closeTo`: concrete
  `Game.SuccWithin` acceptance-probability bounds over arbitrary prover/extractor resource
  predicates, inverting the rewinding quadratic inequality and uniform/nearly-uniform challenge
  bounds via `NNReal.sqrt`.
* `Cslib.Crypto.Protocols.SigmaProtocol.MaliciousProver.WithinTime` and
  `Cslib.Crypto.Protocols.SigmaProtocol.MaliciousProver.IsPPT.exists_withinTime`: explicit halting
  time resources for two-stage provers over `ComputesInTimeOn`, bridging any uniform strict-PPT
  prover into `Game.SuccWithin` and yielding asymptotic acceptance negligibility
  (`negligible_acceptanceGame_of_extractionGame`).
* `Cslib.Crypto.Protocols.SigmaProtocol.guessingWordProver`: concrete PPT cheating prover built
  from a challenge sampler and an efficient special-HVZK simulator, achieving acceptance
  probability at least `((1 - δSim i) / Fintype.card (C i)).toNNReal` on arbitrary (including
  witnessless) statements, demonstrating sharpness of the `1 / |C i|` knowledge-error term.

Note on clocks: `isPPTOn_knowledgeExtractor` certifies `IsPPTOn` for `knowledgeExtractor`; no
separate closed-form clock formula is claimed for `knowledgeExtractor` beyond arbitrary
`ExtractWithin` resource transfer hypotheses (`hwithin`).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

section ConcreteReductions

private theorem nnreal_le_half_add_sqrt_of_sq_sub_mul_le {p κ q : ℝ≥0}
    (h : (p : ℝ) ^ 2 - (κ : ℝ) * p ≤ q) :
    p ≤ κ / 2 + NNReal.sqrt (q + κ ^ 2 / 4) := by
  rw [← NNReal.coe_le_coe]
  push_cast
  have hsq : ((p : ℝ) - κ / 2) ^ 2 ≤ (q : ℝ) + (κ : ℝ) ^ 2 / 4 := by
    nlinarith
  have hsqrt : (p : ℝ) - κ / 2 ≤ √((q : ℝ) + (κ : ℝ) ^ 2 / 4) := by
    calc (p : ℝ) - κ / 2 ≤ √(((p : ℝ) - κ / 2) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
    _ ≤ √((q : ℝ) + (κ : ℝ) ^ 2 / 4) := Real.sqrt_le_sqrt hsq
  linarith

/-- **Concrete proof-of-knowledge reduction from per-challenge probability weight `κ`.** Over
arbitrary resource predicates `ProverWithin` and `ExtractWithin`, if `knowledgeExtractor` maps
admissible provers into `ExtractWithin` with extraction success probability bounded by `εExt`,
then admissible provers succeed in `acceptanceGame` (against `sampleChallenge`) with probability at
most `κ (idx n) / 2 + NNReal.sqrt (εExt n (mapRes n r) + (κ (idx n)) ^ 2 / 4)`. -/
theorem succWithin_acceptanceGame_of_le
    {I : Type} {X Y T C Z W : I → Type} [∀ i, Finite (C i)]
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    {R : ∀ i, W i → Y i → Prop} {enc : Encoding I Y T C Z} {encW : ∀ i, W i ↪ List Bool}
    {extract : ∀ i, Y i → T i → C i → Z i → C i → Z i → W i}
    {extractWord :
      I × List Bool × List Bool × List Bool × List Bool × List Bool × List Bool → List Bool}
    (hsound : ∀ i, (P i).SpecialSoundness (R i) (extract i))
    (hreal : ExtractorRealizedBy enc encW extract extractWord)
    (sampleChallenge : ∀ i, ProbComp (C i)) (κ : I → ℝ≥0)
    (hκ : ∀ i c, (ProbComp.eval (sampleChallenge i) c).toReal ≤ κ i)
    (idx : ℕ → I) (stmtGen : ∀ n, PMF (Y (idx n)))
    {ProverResource ExtractResource : Type*}
    {ProverWithin : ℕ → ProverResource → MaliciousProver I → Prop}
    {ExtractWithin : ℕ → ExtractResource → (I × List Bool → ProbComp (List Bool)) → Prop}
    {εExt : ℕ → ExtractResource → ℝ≥0}
    (hext : Game.SuccWithin
      (fun E n => (stmtGen n).bind fun y => extractionGame enc encW R E (idx n) y)
      ExtractWithin εExt)
    (mapRes : ℕ → ProverResource → ExtractResource)
    (hwithin : ∀ n r A, ProverWithin n r A →
      ExtractWithin n (mapRes n r) (knowledgeExtractor enc sampleChallenge extractWord A)) :
    Game.SuccWithin
      (fun A n => (stmtGen n).bind fun y =>
        acceptanceGame P enc A (idx n) y (ProbComp.eval (sampleChallenge (idx n))))
      ProverWithin
      (fun n r => κ (idx n) / 2 + NNReal.sqrt (εExt n (mapRes n r) + (κ (idx n)) ^ 2 / 4)) := by
  intro n r A hA
  have hsq := sq_sub_mul_le_bind_extractionGame hsound hreal sampleChallenge A (idx n) (stmtGen n)
    (hκ (idx n))
  have hleExt := hext n (mapRes n r) (knowledgeExtractor enc sampleChallenge extractWord A)
    (hwithin n r A hA)
  exact nnreal_le_half_add_sqrt_of_sq_sub_mul_le (hsq.trans (by exact_mod_cast hleExt))

/-- **Concrete proof-of-knowledge reduction for uniform/nearly-uniform verifiers.** Whenever
`sampleChallenge i` is within statistical distance `δ i` of `PMF.uniformOfFintype (C i)`,
concrete extraction soundness `(ExtractWithin, εExt)` implies concrete acceptance soundness
`1 / Fintype.card (C (idx n)) + 2 * δ (idx n) + NNReal.sqrt (εExt n (mapRes n r))` against
honest uniform verifiers. -/
theorem succWithin_acceptanceGame_of_closeTo
    {I : Type} {X Y T C Z W : I → Type} [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    {R : ∀ i, W i → Y i → Prop} {enc : Encoding I Y T C Z} {encW : ∀ i, W i ↪ List Bool}
    {extract : ∀ i, Y i → T i → C i → Z i → C i → Z i → W i}
    {extractWord :
      I × List Bool × List Bool × List Bool × List Bool × List Bool × List Bool → List Bool}
    (hsound : ∀ i, (P i).SpecialSoundness (R i) (extract i))
    (hreal : ExtractorRealizedBy enc encW extract extractWord)
    {sampleChallenge : ∀ i, ProbComp (C i)} {δ : I → ℝ≥0}
    (hclose : ∀ i, CloseTo (PMF.uniformOfFintype (C i)) (ProbComp.eval (sampleChallenge i)) (δ i))
    (idx : ℕ → I) (stmtGen : ∀ n, PMF (Y (idx n)))
    {ProverResource ExtractResource : Type*}
    {ProverWithin : ℕ → ProverResource → MaliciousProver I → Prop}
    {ExtractWithin : ℕ → ExtractResource → (I × List Bool → ProbComp (List Bool)) → Prop}
    {εExt : ℕ → ExtractResource → ℝ≥0}
    (hext : Game.SuccWithin
      (fun E n => (stmtGen n).bind fun y => extractionGame enc encW R E (idx n) y)
      ExtractWithin εExt)
    (mapRes : ℕ → ProverResource → ExtractResource)
    (hwithin : ∀ n r A, ProverWithin n r A →
      ExtractWithin n (mapRes n r) (knowledgeExtractor enc sampleChallenge extractWord A)) :
    Game.SuccWithin
      (fun A n => (stmtGen n).bind fun y =>
        acceptanceGame P enc A (idx n) y (PMF.uniformOfFintype (C (idx n))))
      ProverWithin
      (fun n r => (1 : ℝ≥0) / Fintype.card (C (idx n)) + 2 * δ (idx n) +
        NNReal.sqrt (εExt n (mapRes n r))) := by
  intro n r A hA
  have hacc := le_add_sqrt_bind_extractionGame hsound hreal A (idx n) (stmtGen n) (hclose (idx n))
  have hleExt : (Game.succProbability ((stmtGen n).bind fun y => extractionGame enc encW R
      (knowledgeExtractor enc sampleChallenge extractWord A) (idx n) y) : ℝ) ≤
      εExt n (mapRes n r) := by
    exact_mod_cast hext n (mapRes n r) (knowledgeExtractor enc sampleChallenge extractWord A)
      (hwithin n r A hA)
  have hbound : (Game.succProbability ((stmtGen n).bind fun y => acceptanceGame P enc A (idx n) y
      (PMF.uniformOfFintype (C (idx n)))) : ℝ) ≤
      ((1 : ℝ≥0) / Fintype.card (C (idx n)) + 2 * δ (idx n) +
        NNReal.sqrt (εExt n (mapRes n r)) : ℝ≥0) := by
    push_cast
    exact hacc.trans (add_le_add le_rfl (Real.sqrt_le_sqrt hleExt))
  exact_mod_cast hbound

end ConcreteReductions

section ExplicitTimeAndAsymptotic

/-- Concrete explicit-time halting resource for two-stage `MaliciousProver`s at index `idx n`:
`A.commit` halts within `r.1` steps on statements of length up to `stmtLen (idx n)` and
`A.respond` halts within `r.2` steps on commitment states up to length `r.1` and challenges up to
length `chalLen (idx n)`. -/
def MaliciousProver.WithinTime {I : Type} (encI : I ↪ List Bool)
    (stmtLen chalLen : I → ℕ) (idx : ℕ → I) (n : ℕ) (r : ℕ × ℕ)
    (A : MaliciousProver I) : Prop :=
  (∃ T₁ : I × ℕ → ℕ, (∀ m ≤ stmtLen (idx n), T₁ (idx n, m) ≤ r.1) ∧
    ComputesInTimeOn (encProd encI encBits) (encProd encBits encBits)
      (fun ⟨i, m⟩ => T₁ (i, m.length)) (fun ⟨i, m⟩ => A.commit i m)) ∧
  (∃ T₂ : I × ℕ × ℕ → ℕ,
    (∀ sLen cLen, sLen ≤ r.1 → cLen ≤ chalLen (idx n) → T₂ (idx n, sLen, cLen) ≤ r.2) ∧
    ComputesInTimeOn (encProd encI (encProd encBits encBits)) encBits
      (fun ⟨i, s, c⟩ => T₂ (i, s.length, c.length)) (fun ⟨i, s, c⟩ => A.respond i s c))

/-- Every `MaliciousProver.IsPPT` admits polynomially bounded `(r₁, r₂)` time schedules for
`MaliciousProver.WithinTime` whenever the index encoding, statement lengths, and challenge lengths
along `idx` are polynomially bounded. -/
theorem MaliciousProver.IsPPT.exists_withinTime {I : Type} {encI : I ↪ List Bool}
    {stmtLen chalLen : I → ℕ} {idx : ℕ → I}
    (hI : PolynomiallyBounded fun n => (encI (idx n)).length)
    (hStmt : PolynomiallyBounded fun n => stmtLen (idx n))
    (hChal : PolynomiallyBounded fun n => chalLen (idx n))
    {A : MaliciousProver I} (hA : A.IsPPT encI) :
    ∃ r : ℕ → ℕ × ℕ,
      PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2) ∧
      ∀ n, A.WithinTime encI stmtLen chalLen idx n (r n) := by
  obtain ⟨t₁, ht₁Poly, ht₁⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.commit
  obtain ⟨c₁, d₁, hc₁⟩ := ht₁Poly.exists_le
  obtain ⟨t₂, ht₂Poly, ht₂⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.respond
  obtain ⟨c₂, d₂, hc₂⟩ := ht₂Poly.exists_le
  let T₁ : I × ℕ → ℕ := fun p => c₁ * (2 * (encI p.1).length + p.2 + 3) ^ d₁
  let r₁ : ℕ → ℕ := fun n => c₁ * (2 * (encI (idx n)).length + stmtLen (idx n) + 3) ^ d₁
  let T₂ : I × ℕ × ℕ → ℕ := fun q => c₂ * (2 * (encI q.1).length + 2 * q.2.1 + q.2.2 + 5) ^ d₂
  let r₂ : ℕ → ℕ := fun n =>
    c₂ * (2 * (encI (idx n)).length + 2 * r₁ n + chalLen (idx n) + 5) ^ d₂
  have hr₁Poly : PolynomiallyBounded r₁ :=
    (PolynomiallyBounded.const c₁).mul
      ((((PolynomiallyBounded.const 2).mul hI).add hStmt |>.add
        (PolynomiallyBounded.const 3)).pow d₁)
  have hr₂Poly : PolynomiallyBounded r₂ :=
    (PolynomiallyBounded.const c₂).mul
      (((((PolynomiallyBounded.const 2).mul hI).add
        ((PolynomiallyBounded.const 2).mul hr₁Poly) |>.add hChal).add
        (PolynomiallyBounded.const 5)).pow d₂)
  refine ⟨fun n => (r₁ n, r₂ n), hr₁Poly, hr₂Poly, fun n => ⟨⟨T₁, ?_, ?_⟩, ⟨T₂, ?_, ?_⟩⟩⟩
  · intro m hm
    dsimp only [T₁, r₁]
    exact Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega) d₁)
  · refine ht₁.mono fun ⟨i, m⟩ => (hc₁ (i, m)).trans ?_
    dsimp only [T₁]
    refine Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left ?_ d₁)
    simp only [length_encProd, encBits_apply]
    omega
  · intro sLen cLen hs hc
    dsimp only [T₂, r₂]
    dsimp only at hs
    exact Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by omega) d₂)
  · refine ht₂.mono fun ⟨i, s, c⟩ => (hc₂ (i, s, c)).trans ?_
    dsimp only [T₂]
    refine Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left ?_ d₂)
    simp only [length_encProd, encBits_apply]
    omega

/-- **Concrete-to-asymptotic proof-of-knowledge extraction.** If no `IsPPTOn` extractor wins
`extractionGame` with non-negligible probability along `(idx, stmtGen)`, `sampleChallenge` and
`extractWord` are efficient, `sampleChallenge` is within `δ` of uniform, and `1 / |C (idx n)|`
plus `δ (idx n)` are negligible, then every `MaliciousProver.IsPPT` prover wins `acceptanceGame`
with negligible probability. -/
theorem negligible_acceptanceGame_of_extractionGame
    {I : Type} {X Y T C Z W : I → Type} [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    {R : ∀ i, W i → Y i → Prop} {enc : Encoding I Y T C Z} {encW : ∀ i, W i ↪ List Bool}
    {extract : ∀ i, Y i → T i → C i → Z i → C i → Z i → W i}
    {extractWord :
      I × List Bool × List Bool × List Bool × List Bool × List Bool × List Bool → List Bool}
    (hsound : ∀ i, (P i).SpecialSoundness (R i) (extract i))
    (hreal : ExtractorRealizedBy enc encW extract extractWord)
    {sampleChallenge : ∀ i, ProbComp (C i)} {δ : I → ℝ≥0}
    (hclose : ∀ i, CloseTo (PMF.uniformOfFintype (C i)) (ProbComp.eval (sampleChallenge i)) (δ i))
    (hchalPPT : IsPPTOn enc.index encBits fun i => enc.challenge i <$> sampleChallenge i)
    (hextPoly : ComputableInPolyTime extractWord (encExtractorWordInput enc.index) encBits)
    (idx : ℕ → I) (stmtGen : ∀ n, PMF (Y (idx n)))
    (hcardNeg : Negligible fun n => (1 : ℝ≥0) / Fintype.card (C (idx n)))
    (hδNeg : Negligible fun n => δ (idx n))
    (hhard : ∀ E : I × List Bool → ProbComp (List Bool),
      IsPPTOn (encProd enc.index encBits) encBits E →
      Negligible fun n => Game.succProbability ((stmtGen n).bind fun y =>
        extractionGame enc encW R E (idx n) y))
    {A : MaliciousProver I} (hA : A.IsPPT enc.index) :
    Negligible fun n => Game.succProbability ((stmtGen n).bind fun y =>
      acceptanceGame P enc A (idx n) y (PMF.uniformOfFintype (C (idx n)))) := by
  have hextPPT := isPPTOn_knowledgeExtractor hchalPPT hextPoly hA
  have hextNeg := hhard _ hextPPT
  refine negligible_of_le ((hcardNeg.add (hδNeg.const_mul 2)).add hextNeg.sqrt) fun n => ?_
  have hacc := le_add_sqrt_bind_extractionGame hsound hreal A (idx n) (stmtGen n) (hclose (idx n))
  have hcoe : (Game.succProbability ((stmtGen n).bind fun y => acceptanceGame P enc A (idx n) y
      (PMF.uniformOfFintype (C (idx n)))) : ℝ) ≤
      ((1 : ℝ≥0) / Fintype.card (C (idx n)) + 2 * δ (idx n) +
        NNReal.sqrt (Game.succProbability ((stmtGen n).bind fun y => extractionGame enc encW R
          (knowledgeExtractor enc sampleChallenge extractWord A) (idx n) y)) : ℝ≥0) := by
    push_cast
    exact hacc
  exact_mod_cast hcoe

end ExplicitTimeAndAsymptotic

section GuessingProver

/-- **Challenge-guessing PPT malicious prover.** Samples a guess `cHat` via `sampleChallenge i`,
runs the word simulator `simWord (i, yWord, enc.challenge i cHat)` to output commitment `t` and
retained state `z`, and replies with `z` to every verifier challenge. -/
noncomputable def guessingWordProver {I : Type} {Y T C Z : I → Type}
    (enc : Encoding I Y T C Z) (sampleChallenge : ∀ i, ProbComp (C i))
    (simWord : I × List Bool × List Bool → ProbComp (List Bool × List Bool)) :
    MaliciousProver I where
  commit i yWord := do
    let cHat ← enc.challenge i <$> sampleChallenge i
    simWord (i, yWord, cHat)
  respond _ s _ := pure s

/-- `guessingWordProver` is `MaliciousProver.IsPPT` whenever `sampleChallenge` writes encoded
challenges in `IsPPTOn` and `simWord` is `IsPPTOn`. -/
theorem isPPT_guessingWordProver {I : Type} {Y T C Z : I → Type}
    {enc : Encoding I Y T C Z} {sampleChallenge : ∀ i, ProbComp (C i)}
    {simWord : I × List Bool × List Bool → ProbComp (List Bool × List Bool)}
    (hchal : IsPPTOn enc.index encBits fun i => enc.challenge i <$> sampleChallenge i)
    (hsim : IsPPTOn (encSimulatorWordInput enc.index) (encProd encBits encBits) simWord) :
    (guessingWordProver enc sampleChallenge simWord).IsPPT enc.index := by
  refine ⟨?_, ?_⟩
  · dsimp only [guessingWordProver]
    change IsPPTOn (encProd enc.index encBits) (encProd encBits encBits)
      fun p : I × List Bool => do
        let cHat ← enc.challenge p.1 <$> sampleChallenge p.1
        simWord (p.1, p.2, cHat)
    have hfirst : IsPPTOn (encProd enc.index encBits) encBits
        fun p : I × List Bool => enc.challenge p.1 <$> sampleChallenge p.1 :=
      IsPPTOn.preprocess hchal (prepare := fun p : I × List Bool => p.1) (by fun_prop)
    have hsecond : IsPPTOn (encProd (encProd enc.index encBits) encBits) (encProd encBits encBits)
        fun q : (I × List Bool) × List Bool => simWord (q.1.1, q.1.2, q.2) :=
      IsPPTOn.preprocess hsim
        (prepare := fun q : (I × List Bool) × List Bool => (q.1.1, q.1.2, q.2)) (by fun_prop)
    exact IsPPTOn.bind_with hfirst hsecond
  · dsimp only [guessingWordProver]
    exact ComputableInPolyTime.isPPTOn (by fun_prop)

private theorem simWord_accepts_le {I : Type} {X Y T C Z : I → Type}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)} {R : ∀ i, X i → Y i → Prop}
    {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {simWord : I × List Bool × List Bool → ProbComp (List Bool × List Bool)} {δSim : I → ℝ≥0∞}
    (hS : ∀ i, (P i).SpecialHVZK (R i) (simulate i))
    (hword : WordSimulatorRealizedBy enc simulate simWord δSim)
    (i : I) (y : Y i) (c : C i) :
    1 - δSim i ≤ (ProbComp.eval (simWord (i, enc.statement i y, enc.challenge i c))).toOuterMeasure
      {tz : List Bool × List Bool | AcceptsWord P enc i y tz.1 c tz.2} := by
  have hone : ((simulate i y c).map (Prod.map (enc.commitment i) (enc.response i))).toOuterMeasure
      {tz : List Bool × List Bool | AcceptsWord P enc i y tz.1 c tz.2} = 1 := by
    refine (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun tz htz => ?_
    obtain ⟨⟨t₀, z₀⟩, hmem, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htz
    exact ⟨t₀, z₀, rfl, rfl, (hS i).accepts y c (t₀, z₀) hmem⟩
  exact tsub_le_iff_right.mpr (hone ▸ hword i y c _)

/-- **Concrete guessing-prover lower bound (exact in `ℝ≥0∞`, no witness required).** Under an
efficient special-HVZK simulator within statistical distance `δSim i`, `guessingWordProver`
succeeds against an honest uniform verifier with probability at least
`(1 - δSim i) / Fintype.card (C i)` on every statement `y : Y i`, witnessed or not. -/
theorem one_sub_div_card_le_acceptanceGame_guessingWordProver {I : Type} {X Y T C Z : I → Type}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)} {R : ∀ i, X i → Y i → Prop}
    {enc : Encoding I Y T C Z} {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {sampleChallenge : ∀ i, ProbComp (C i)}
    {simWord : I × List Bool × List Bool → ProbComp (List Bool × List Bool)} {δSim : I → ℝ≥0∞}
    (hS : ∀ i, (P i).SpecialHVZK (R i) (simulate i))
    (hword : WordSimulatorRealizedBy enc simulate simWord δSim) (i : I) (y : Y i) :
    (1 - δSim i) / (Fintype.card (C i) : ℝ≥0∞) ≤
      acceptanceGame P enc (guessingWordProver enc sampleChallenge simWord) i y
        (PMF.uniformOfFintype (C i)) true := by
  classical
  have hacc :
      acceptanceGame P enc (guessingWordProver enc sampleChallenge simWord) i y
        (PMF.uniformOfFintype (C i)) =
      (ProbComp.eval (sampleChallenge i)).bind fun cHat =>
        (ProbComp.eval (simWord (i, enc.statement i y, enc.challenge i cHat))).bind fun tz =>
          (PMF.uniformOfFintype (C i)).bind fun c =>
            PMF.pure (decide (AcceptsWord P enc i y tz.1 c tz.2)) := by
    simp only [acceptanceGame, guessingWordProver, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def]
  rw [hacc, PMF.bind_apply]
  have hone : ∑' cHat, (ProbComp.eval (sampleChallenge i)) cHat *
      ((1 - δSim i) / (Fintype.card (C i) : ℝ≥0∞)) =
      (1 - δSim i) / (Fintype.card (C i) : ℝ≥0∞) := by
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [← hone]
  refine tsum_le_tsum (fun cHat => ?_)
  gcongr
  rw [PMF.bind_apply]
  have hsub : ((1 - δSim i) / (Fintype.card (C i) : ℝ≥0∞)) ≤
      ∑' tz : List Bool × List Bool,
        (ProbComp.eval (simWord (i, enc.statement i y, enc.challenge i cHat))) tz *
          if AcceptsWord P enc i y tz.1 cHat tz.2 then
            (Fintype.card (C i) : ℝ≥0∞)⁻¹
          else 0 := by
    calc (1 - δSim i) / (Fintype.card (C i) : ℝ≥0∞)
        = (1 - δSim i) * (Fintype.card (C i) : ℝ≥0∞)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (ProbComp.eval (simWord (i, enc.statement i y, enc.challenge i cHat))).toOuterMeasure
          {tz | AcceptsWord P enc i y tz.1 cHat tz.2} * (Fintype.card (C i) : ℝ≥0∞)⁻¹ := by
        gcongr
        exact simWord_accepts_le hS hword i y cHat
    _ = ∑' tz, (ProbComp.eval (simWord (i, enc.statement i y, enc.challenge i cHat))) tz *
          if AcceptsWord P enc i y tz.1 cHat tz.2 then
            (Fintype.card (C i) : ℝ≥0∞)⁻¹ else 0 := by
        rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun tz => ?_
        by_cases haccept : AcceptsWord P enc i y tz.1 cHat tz.2 <;> simp [haccept]
  refine hsub.trans (tsum_le_tsum fun tz => ?_)
  gcongr
  rw [PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ cHat)
  by_cases haccept : AcceptsWord P enc i y tz.1 cHat tz.2
  · simp [haccept, PMF.uniformOfFintype_apply, PMF.pure_apply]
  · simp [haccept]

/-- **`ℝ≥0` `Game.succProbability` form of
`one_sub_div_card_le_acceptanceGame_guessingWordProver`.** Using
`ENNReal.toNNReal ((1 - δSim i) / Fintype.card (C i))` avoids `⊤.toNNReal = 0` underflow when
`δSim i ≥ 1`. -/
theorem toNNReal_one_sub_div_card_le_succProbability_guessingWordProver
    {I : Type} {X Y T C Z : I → Type} [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)} {R : ∀ i, X i → Y i → Prop}
    {enc : Encoding I Y T C Z} {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {sampleChallenge : ∀ i, ProbComp (C i)}
    {simWord : I × List Bool × List Bool → ProbComp (List Bool × List Bool)} {δSim : I → ℝ≥0∞}
    (hS : ∀ i, (P i).SpecialHVZK (R i) (simulate i))
    (hword : WordSimulatorRealizedBy enc simulate simWord δSim) (i : I) (y : Y i) :
    ((1 - δSim i) / (Fintype.card (C i) : ℝ≥0∞)).toNNReal ≤
      Game.succProbability
        (acceptanceGame P enc (guessingWordProver enc sampleChallenge simWord) i y
          (PMF.uniformOfFintype (C i))) :=
  ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
    (one_sub_div_card_le_acceptanceGame_guessingWordProver hS hword i y)

/-- **Mean-statement sharpness refutation for concrete `Game.SuccWithin`.** Whenever an
admissible resource budget `(n, r)` admits `guessingWordProver` and claims a bound
`ε n r < ((1 - δSim (idx n)) / Fintype.card (C (idx n))).toNNReal` against a statement
distribution `stmtGen n`, concrete `Game.SuccWithin` fails even when `y` has no witness. -/
theorem not_succWithin_acceptanceGame_of_guessingWordProver
    {I : Type} {X Y T C Z : I → Type} [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)} {R : ∀ i, X i → Y i → Prop}
    {enc : Encoding I Y T C Z} {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {sampleChallenge : ∀ i, ProbComp (C i)}
    {simWord : I × List Bool × List Bool → ProbComp (List Bool × List Bool)} {δSim : I → ℝ≥0∞}
    (hS : ∀ i, (P i).SpecialHVZK (R i) (simulate i))
    (hword : WordSimulatorRealizedBy enc simulate simWord δSim)
    (idx : ℕ → I) (stmtGen : ∀ n, PMF (Y (idx n)))
    {Resource : Type*} {Within : ℕ → Resource → MaliciousProver I → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hwitness : ∃ n r, Within n r (guessingWordProver enc sampleChallenge simWord) ∧
      ε n r < ((1 - δSim (idx n)) / (Fintype.card (C (idx n)) : ℝ≥0∞)).toNNReal) :
    ¬ Game.SuccWithin
      (fun A n => (stmtGen n).bind fun y =>
        acceptanceGame P enc A (idx n) y (PMF.uniformOfFintype (C (idx n))))
      Within ε := by
  intro hsec
  obtain ⟨n, r, hwithin, hlt⟩ := hwitness
  have hle : ((1 - δSim (idx n)) / (Fintype.card (C (idx n)) : ℝ≥0∞)).toNNReal ≤
      Game.succProbability ((stmtGen n).bind fun y => acceptanceGame P enc
        (guessingWordProver enc sampleChallenge simWord) (idx n) y
        (PMF.uniformOfFintype (C (idx n)))) := by
    have hmean : (1 - δSim (idx n)) / (Fintype.card (C (idx n)) : ℝ≥0∞) ≤
        ((stmtGen n).bind fun y => acceptanceGame P enc
          (guessingWordProver enc sampleChallenge simWord) (idx n) y
          (PMF.uniformOfFintype (C (idx n)))) true := by
      rw [PMF.bind_apply]
      have hone : ∑' y, (stmtGen n) y *
          ((1 - δSim (idx n)) / (Fintype.card (C (idx n)) : ℝ≥0∞)) =
          (1 - δSim (idx n)) / (Fintype.card (C (idx n)) : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [← hone]
      refine tsum_le_tsum fun y => ?_
      gcongr
      exact one_sub_div_card_le_acceptanceGame_guessingWordProver hS hword (idx n) y
    exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hmean
  exact (not_le_of_gt hlt)
    (hle.trans (hsec n r (guessingWordProver enc sampleChallenge simWord) hwithin))

end GuessingProver

end Cslib.Crypto.Protocols.SigmaProtocol
