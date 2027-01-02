/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedORProof.Bounds
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.NormNum.Prime

/-!
# Unsalted Preprocessing Soundness Attack and Salted Separation for OR-Proofs

Without a public salt (`Salt = Unit`), for any nonzero generator `g != 0` and any false statement
`(pk0, pk1)`, the `|F|` commitments `R0 = z0 * g` (`z0 : F`) paired with `R1 = 0, c0 = 0, c1 = 0,
z1 = 0` satisfy both algebraic verification equations unconditionally and verify iff
`H ((), { pk0, pk1, z0 * g, 0 }) = 0`. Since `z0 |-> z0 * g` is injective over the field `F`, the
`|F|` oracle queries are independent and uniform in `F`, so an offline preprocessing adversary with
`|F| <= 2 ^ S` advice bits stores a hitting `z0` when one exists and outputs the forged proof online
with zero random-oracle queries (`T = 0`), succeeding with exact probability
`1 - (1 - 1 / |F|) ^ |F|`.

In contrast, for the concrete instantiation `F = ZMod 17`, `G = ZMod 17 x ZMod 17`, `g = (1, 0)`,
`pk0 = pk1 = (0, 1)`, `S = 5`, and `T = 0`, unsalted (`Salt = Unit`) soundness is broken with
probability strictly above `1 / 2`, whereas every `(5, 0)`-`AI-ROM` adversary against salted
OR-proofs with `Salt = BitString 12` succeeds with probability strictly below `1 / 4`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedORProof.unsaltedOrCandidate`: forged transcript
  `{ R0 := z0 * g, R1 := 0, c0 := 0, c1 := 0, z0 := z0, z1 := 0 }`.
* `Cslib.Crypto.AIROM.SaltedORProof.unsaltedOrSoundnessAdversary`,
  `Cslib.Crypto.AIROM.SaltedORProof.unsaltedOrAdaptiveSoundnessAdversary`: zero-RO-query
  preprocessing soundness breakers for `Salt = Unit`.

## Main results

* `Cslib.Crypto.AIROM.SaltedORProof.isQueryBounded_unsaltedOrSoundnessAdversary`,
  `Cslib.Crypto.AIROM.SaltedORProof.isQueryBounded_unsaltedOrAdaptiveSoundnessAdversary`: zero
  online query bounds.
* `Cslib.Crypto.AIROM.SaltedORProof.succProbability_unsaltedOrSoundnessAdversary_eq`,
  `Cslib.Crypto.AIROM.SaltedORProof.succProbability_unsaltedOrAdaptiveSoundnessAdversary_eq`: exact
  unsalted forging probability `1 - (1 - 1 / |F|) ^ |F|`.
* `Cslib.Crypto.AIROM.SaltedORProof.salted_vs_unsalted_or_soundness_separation`: concrete
  `ZMod 17` separation (`> 1 / 2` unsalted vs `< 1 / 4` salted at `S = 5, T = 0`).
-/

namespace Cslib.Crypto.AIROM.SaltedORProof

open Cslib.Probability Cslib.ProbOracleComp

section UnsaltedAttack

/-- Candidate proof `{ R0 := z0 * g, R1 := 0, c0 := 0, c1 := 0, z0 := z0, z1 := 0 }` satisfying
both group verification equations unconditionally and verifying iff the RO challenge equals `0`. -/
@[expose] public def unsaltedOrCandidate {F G : Type} [Zero F] [Zero G] [SMul F G]
    (g : G) (z₀ : F) : ORProof G F :=
  ⟨z₀ • g, 0, 0, 0, z₀, 0⟩

/-- Pick a hitting scalar `z0 : F` with `H ((), { pk0, pk1, z0 * g, 0 }) = 0` if one exists, else
return `0`. -/
private noncomputable def pickZeroChallenge {F G : Type} [Zero F] [Zero G] [SMul F G]
    (g pk₀ pk₁ : G) (H : Unit × ORHashInput G → F) : F :=
  open scoped Classical in
  if h : ∃ z₀ : F, H ((), ⟨pk₀, pk₁, z₀ • g, 0⟩) = 0 then Classical.choose h else 0

/-- Zero-RO-query fixed-statement preprocessing soundness breaker against unsalted (`Salt = Unit`)
OR-proofs: whenever `|F| <= 2 ^ S`, encodes `pickZeroChallenge` into `S` advice bits offline and
outputs `unsaltedOrCandidate g z0` online with zero oracle queries. -/
public noncomputable def unsaltedOrSoundnessAdversary {F G : Type} [Zero F] [Fintype F]
    [Zero G] [SMul F G] (g pk₀ pk₁ : G) {S : ℕ} (hS : Fintype.card F ≤ 2 ^ S) :
    ORAdversary Unit G F S where
  preprocess H := BitString.fintypeEncodingOfCardLe F hS (pickZeroChallenge g pk₀ pk₁ H)
  online σ _ :=
    open scoped Classical in
    let z₀ : F := Function.invFun (BitString.fintypeEncodingOfCardLe F hS) σ
    pure (unsaltedOrCandidate g z₀)

/-- Zero-RO-query adaptive-statement preprocessing soundness breaker against unsalted
(`Salt = Unit`) OR-proofs. -/
public noncomputable def unsaltedOrAdaptiveSoundnessAdversary {F G : Type} [Zero F] [Fintype F]
    [Zero G] [SMul F G] (g pk₀ pk₁ : G) {S : ℕ} (hS : Fintype.card F ≤ 2 ^ S) :
    ORAdaptiveAdversary Unit G F S where
  preprocess H := BitString.fintypeEncodingOfCardLe F hS (pickZeroChallenge g pk₀ pk₁ H)
  online σ _ :=
    open scoped Classical in
    let z₀ : F := Function.invFun (BitString.fintypeEncodingOfCardLe F hS) σ
    pure (pk₀, pk₁, unsaltedOrCandidate g z₀)

/-- `unsaltedOrSoundnessAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedOrSoundnessAdversary {F G : Type} [Zero F]
    [Fintype F] [Zero G] [SMul F G] (g pk₀ pk₁ : G) {S : ℕ} (hS : Fintype.card F ≤ 2 ^ S) :
    (unsaltedOrSoundnessAdversary g pk₀ pk₁ hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- `unsaltedOrAdaptiveSoundnessAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedOrAdaptiveSoundnessAdversary {F G : Type} [Zero F]
    [Fintype F] [Zero G] [SMul F G] (g pk₀ pk₁ : G) {S : ℕ} (hS : Fintype.card F ≤ 2 ^ S) :
    (unsaltedOrAdaptiveSoundnessAdversary g pk₀ pk₁ hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

variable {F G : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Module F G]

private def unsaltedOrEmb {g : G} (hg : g ≠ 0) (pk₀ pk₁ : G) :
    F ↪ Unit × ORHashInput G where
  toFun z₀ := ((), ⟨pk₀, pk₁, z₀ • g, 0⟩)
  inj' z₁ z₂ h := by
    have hR : z₁ • g = z₂ • g := congrArg (fun p : Unit × ORHashInput G =>
      let (_, x) := p
      x.R₀) h
    have hsub : (z₁ - z₂) • g = 0 := by rw [sub_smul, hR, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hg)

/-- **Unsalted Fixed-Statement Soundness Break.** Whenever `g != 0` and `|F| <= 2 ^ S`,
`unsaltedOrSoundnessAdversary` breaks unsalted (`Salt = Unit`) soundness with exact probability
`1 - (1 - 1 / |F|) ^ |F|` using zero online random-oracle queries. -/
public theorem succProbability_unsaltedOrSoundnessAdversary_eq [Fintype G] [DecidableEq G]
    {g : G} (hg : g ≠ 0) (pk₀ pk₁ : G) {S : ℕ} (hS : Fintype.card F ≤ 2 ^ S) :
    (Game.succProbability (saltedOrSoundnessGame (Salt := Unit) g pk₀ pk₁
      (unsaltedOrSoundnessAdversary g pk₀ pk₁ hS)) : ℝ) =
      1 - (1 - 1 / (Fintype.card F : ℝ)) ^ Fintype.card F := by
  rw [Game.coe_succProbability]
  unfold saltedOrSoundnessGame airomGame saltedOrSoundnessExp unsaltedOrSoundnessAdversary
  rw [Probability.PMF.bind_apply_toReal]
  have hpt (H : Unit × ORHashInput G → F) :
      (ProbComp.eval ((do
          let a ← ProbOracleComp.sample ($ᵗ Unit)
          let π ← (pure (unsaltedOrCandidate g
            (Function.invFun (BitString.fintypeEncodingOfCardLe F hS)
              (BitString.fintypeEncodingOfCardLe F hS (pickZeroChallenge g pk₀ pk₁ H)))) :
              ProbOracleComp (fun _ : Unit × ORHashInput G => F) (ORProof G F))
          let c ← ProbOracleComp.query (a, (⟨pk₀, pk₁, π.R₀, π.R₁⟩ : ORHashInput G))
          return orTranscriptVerify g pk₀ pk₁ c π).run fun x => pure (H x)) true).toReal =
        if ∃ z₀ : F, H (unsaltedOrEmb hg pk₀ pk₁ z₀) = 0 then (1 : ℝ) else 0 := by
    have hinv : Function.invFun (BitString.fintypeEncodingOfCardLe F hS)
        (BitString.fintypeEncodingOfCardLe F hS (pickZeroChallenge g pk₀ pk₁ H)) =
        pickZeroChallenge g pk₀ pk₁ H :=
      Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe F hS).injective _
    have hunit : PMF.uniformOfFintype Unit = PMF.pure () := by
      ext u
      cases u
      simp
    simp only [hinv, run_bind, run_sample, run_pure, run_query, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, hunit, PMF.pure_bind, unsaltedOrCandidate,
      orTranscriptVerify, zero_smul, add_zero, true_and]
    by_cases hex : ∃ z₀ : F, H (unsaltedOrEmb hg pk₀ pk₁ z₀) = 0
    · have hex' : ∃ z₀ : F, H ((), ⟨pk₀, pk₁, z₀ • g, 0⟩) = 0 := hex
      have hspec : H ((), ⟨pk₀, pk₁, pickZeroChallenge g pk₀ pk₁ H • g, 0⟩) = 0 := by
        simp only [pickZeroChallenge, dite_eq_left hex']
        exact Classical.choose_spec hex'
      simp [hex, hspec]
    · have hne : H ((), ⟨pk₀, pk₁, pickZeroChallenge g pk₀ pk₁ H • g, 0⟩) ≠ 0 := fun h0 =>
        hex ⟨pickZeroChallenge g pk₀ pk₁ H, h0⟩
      simp [hex, Ne.symm hne]
  simp_rw [hpt]
  exact prob_uniformOracle_exists_eq (unsaltedOrEmb hg pk₀ pk₁) (0 : F)

/-- **Unsalted Adaptive Soundness Break.** Whenever `g != 0`, neither `pk0` nor `pk1` lies in the
`F`-span of `g`, and `|F| <= 2 ^ S`, `unsaltedOrAdaptiveSoundnessAdversary` breaks unsalted
(`Salt = Unit`) adaptive soundness with exact probability `1 - (1 - 1 / |F|) ^ |F|` using zero
online random-oracle queries. -/
public theorem succProbability_unsaltedOrAdaptiveSoundnessAdversary_eq [Fintype G] [DecidableEq G]
    {g pk₀ pk₁ : G} (hg : g ≠ 0) (hpk₀ : ¬ InSpan (F := F) g pk₀)
    (hpk₁ : ¬ InSpan (F := F) g pk₁) {S : ℕ} (hS : Fintype.card F ≤ 2 ^ S) :
    (Game.succProbability (saltedOrAdaptiveSoundnessGame (Salt := Unit) g
      (unsaltedOrAdaptiveSoundnessAdversary g pk₀ pk₁ hS)) : ℝ) =
      1 - (1 - 1 / (Fintype.card F : ℝ)) ^ Fintype.card F := by
  have heq : saltedOrAdaptiveSoundnessGame (Salt := Unit) g
      (unsaltedOrAdaptiveSoundnessAdversary g pk₀ pk₁ hS) =
      saltedOrSoundnessGame (Salt := Unit) g pk₀ pk₁
        (unsaltedOrSoundnessAdversary g pk₀ pk₁ hS) := by
    unfold saltedOrAdaptiveSoundnessGame saltedOrSoundnessGame airomGame
      saltedOrAdaptiveSoundnessExp saltedOrSoundnessExp
      unsaltedOrAdaptiveSoundnessAdversary unsaltedOrSoundnessAdversary
    refine congrArg ((uniformOracle _ _).bind ·) (funext fun H => ?_)
    simp [hpk₀, hpk₁]
  rw [heq]
  exact succProbability_unsaltedOrSoundnessAdversary_eq hg pk₀ pk₁ hS

end UnsaltedAttack

/-! ### Concrete Salted-vs-Unsalted Soundness Separation Witness -/

/-- **Salted vs. Unsalted OR-Proof Soundness Separation.** Over `F = ZMod 17`,
`G = ZMod 17 x ZMod 17`, `g = (1, 0)`, false statement `pk0 = pk1 = (0, 1)`, `S = 5`, and `T = 0`
online random-oracle queries: unsalted (`Salt = Unit`) adaptive soundness is broken with probability
strictly above `1 / 2` by `unsaltedOrAdaptiveSoundnessAdversary`, whereas every `(5, 0)`-`AI-ROM`
adversary against salted OR-proofs with `Salt = BitString 12` succeeds with probability strictly
below `1 / 4`. -/
public theorem salted_vs_unsalted_or_soundness_separation :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let g : ZMod 17 × ZMod 17 := (1, 0)
    let pk : ZMod 17 × ZMod 17 := (0, 1)
    (∃ (hS : Fintype.card (ZMod 17) ≤ 2 ^ 5),
      (unsaltedOrAdaptiveSoundnessAdversary g pk pk hS).IsQueryBounded 0 ∧
      1 / 2 < (Game.succProbability (saltedOrAdaptiveSoundnessGame (Salt := Unit) g
        (unsaltedOrAdaptiveSoundnessAdversary g pk pk hS)) : ℝ)) ∧
    (∀ (A : ORAdaptiveAdversary (BitString 12) (ZMod 17 × ZMod 17) (ZMod 17) 5),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedOrAdaptiveSoundnessGame g A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro g pk
  constructor
  · have hS : Fintype.card (ZMod 17) ≤ 2 ^ 5 := by
      rw [ZMod.card 17]
      norm_num
    have hg : g ≠ 0 := by
      intro h
      have h1 := congrArg Prod.fst h
      simp [g] at h1
    have hnot : ¬ InSpan (F := ZMod 17) g pk := by
      rintro ⟨sk, hsk⟩
      have h2 := congrArg Prod.snd hsk
      simp [g, pk] at h2
    refine ⟨hS, isQueryBounded_unsaltedOrAdaptiveSoundnessAdversary g pk pk hS, ?_⟩
    rw [succProbability_unsaltedOrAdaptiveSoundnessAdversary_eq hg hnot hnot hS, ZMod.card 17]
    norm_num
  · intro A hA
    have h := airom_saltedOrAdaptiveSoundness_le_two (S := 5) (T := 0) (P := 9) (slack := 4) g A
      hA (by norm_num) (by norm_num)
    have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
    have hZ : Fintype.card (ZMod 17) = 17 := ZMod.card 17
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, hZ, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

end Cslib.Crypto.AIROM.SaltedORProof
