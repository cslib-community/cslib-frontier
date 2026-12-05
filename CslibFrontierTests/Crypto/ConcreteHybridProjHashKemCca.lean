/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.Hybrid.Concrete
public import CslibFrontier.Crypto.Computational.CramerShoup.ProjectiveHash.Concrete
public import CslibFrontier.Crypto.Computational.Encryption.KEMFromPKE.Concrete
public import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Tactic.PPT
import Mathlib.Tactic.NormNum.Prime

/-!
# Instantiation and sharpness tests for Hybrid, ProjectiveHash, and KEMFromPKE

Validates `Hybrid/Concrete`, `ProjectiveHash/Concrete`, and `KEMFromPKE/Concrete` on explicit
finite-parameter instances (`k = 5, count = 4` Bernoulli scaling, Schnorr group `d23` of order `11`
for universal / $\text{universal}_2$ projective hashing, and `3`-bit malleable head-tagged KEM) with
zero `False` or refutable premises.
-/

namespace CslibFrontierTests.Crypto.ConcreteHybridProjHashKemCca

open Cslib
open Cslib.Crypto Cslib.Crypto.ProjectiveHash Cslib.Crypto.Encryption Cslib.Probability
  ProbComp Turing.MultiTapeTM
open scoped NNReal ENNReal

public section

section HybridTests

/-- Concrete `dyadicSize (count n)` hybrid reduction helper and PPT distinguisher check. -/
theorem test_sequenceReplicate_step
    {SourceResource TargetResource : Type*}
    (repl orig : ℕ → ProbComp (List Bool)) (count : ℕ → ℕ)
    (SourceWithin : ℕ → SourceResource → (ℕ → List Bool → ProbComp Bool) → Prop)
    (TargetWithin : ℕ → TargetResource → (ℕ → List (List Bool) → ProbComp Bool) → Prop)
    (mapRes : ℕ → TargetResource → SourceResource) (ε : ℕ → SourceResource → ℝ≥0)
    (hsource : Game.IndistinguishableWithin
      (fun S n => ProbComp.eval (orig n >>= S n))
      (fun S n => ProbComp.eval (repl n >>= S n)) SourceWithin ε)
    (hwithin : ∀ n r D, TargetWithin n r D →
      SourceWithin n (mapRes n r) (sequenceSingleDist repl orig count D))
    (hrepl : IsPPTOn encUnary encBits repl) (horig : IsPPTOn encUnary encBits orig)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (D : ℕ → List (List Bool) → ProbComp Bool)
    (hD : IsPPTOn (encProd encUnary (encList encBits)) encBool (fun p => D p.1 p.2)) :
    Game.IndistinguishableWithin (sequenceOrigGame orig count) (sequenceReplGame repl count)
        TargetWithin (fun n r => (dyadicSize (count n) : ℝ≥0) * ε n (mapRes n r)) ∧
      IsPPT encBool (sequenceSingleDist repl orig count D) :=
  ⟨sequenceReplicate_indistinguishableWithin_of_reduction_le repl orig count SourceWithin
      TargetWithin mapRes ε hsource hwithin,
   isPPT_sequenceSingleDist hrepl horig hcount hD⟩

/-- Concrete `k = 5, count = 4` scaling check: exact `1 - (4 / 5)^4` advantage exceeds `2 / 5` and
refutes single-sample `(5 : ℝ≥0)⁻¹` over any `Within` admitting `bernoulliAnyDist`. -/
theorem test_hybrid_scaling_k5_m4 (n : ℕ) :
    Game.advantage (sequenceOrigGame (fun _ => pure false) (fun _ => 4) bernoulliAnyDist n)
        (sequenceReplGame (bernoulliFlag (fun _ => 5)) (fun _ => 4) bernoulliAnyDist n) =
        1 - (1 - (5 : ℝ≥0)⁻¹) ^ 4 ∧
      (2 / 5 : ℝ≥0) ≤ 1 - (1 - (5 : ℝ≥0)⁻¹) ^ 4 ∧
      ¬ Game.IndistinguishableWithin
          (sequenceOrigGame (fun _ => pure false) (fun _ => 4))
          (sequenceReplGame (bernoulliFlag (fun _ => 5)) (fun _ => 4))
          (fun (_ : ℕ) (_ : Unit) D => D = bernoulliAnyDist) (fun _ _ => (5 : ℝ≥0)⁻¹) := by
  refine ⟨advantage_replicate_any_eq (fun _ => 5) (fun _ => 4) (fun _ => by decide) n, ?_, ?_⟩
  · have hge := one_sub_one_sub_inv_pow_ge (m := 4) (k := 5) (by decide) (by decide)
    norm_num at hge ⊢
    exact hge
  · exact not_sequenceRepl_indistinguishableWithin_of_lt (fun _ => 5) (fun _ => 4)
      (fun (_ : ℕ) (_ : Unit) D => D = bernoulliAnyDist) (fun _ _ => (5 : ℝ≥0)⁻¹) n ()
      (fun _ => by decide) (by decide) rfl (by norm_num)

/-- Constant `0`-coin saved-prediction replay check on `Bool`. -/
theorem test_savedPrediction_const_replay :
    Game.IndistinguishableWithin
      (fun obs n => SavedPredictionConcrete.savedSampleGame encBool (fun _ => [])
        (fun _ => pure (false, false)) (fun _ => pure (true, false)) (fun _ => 2) 0 0
        (fun _ => 1) (SavedPrediction.evaluate (fun _ _ => [])) obs n)
      (SavedPredictionConcrete.savedReplayGame (fun _ => pure (false, false))
        (fun _ => pure (true, false)) (fun _ => 2) (fun _ _ => pure false))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  SavedPredictionConcrete.savedPrediction_replay_indistinguishableWithin encBool (fun _ => [])
    (fun _ => pure (false, false)) (fun _ => pure (true, false)) (fun _ => 2) 0 0
    (fun _ => 1) (fun _ _ => pure false) (fun _ _ _ => [])
    (fun _ _ _ _ => by
      simp only [ProbComp.eval_pure, List.headD_nil, PMF.map, Function.comp_def, PMF.bind_const])
    _ (fun _ _ obs _ => by simp [encBool_apply])

end HybridTests

section ProjectiveHashTests

/-- The Schnorr subgroup of order `11` in `(ZMod 23)ˣ`, generated by `2`. -/
@[expose] def d23Desc : schnorrDecodableGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Schnorr group `d23` (`p = 23, q = 11, g = 2`) as a `PrimeOrderGroupFamily`. -/
@[expose] def testGroupFamily : PrimeOrderGroupFamily :=
  schnorrDecodableGroups.toPrimeOrderGroupFamily

/-- Constant `d23` descriptor family for projective hash tests. -/
@[expose] def testD23 : ℕ → testGroupFamily.Desc := fun _ => d23Desc

private theorem order_testD23 (_n : ℕ) : testGroupFamily.order (testD23 _n) = 11 := rfl

/-- Exact `0`-error hiding, `10 / 11` DH-triple separation, and tight `3 / 11`
`universal2GuessGame` bound/attack on Schnorr group `d23`. -/
theorem test_projectiveHash_d23 (n : ℕ) :
    Game.IndistinguishableWithin (universalDistGame testGroupFamily testD23 false)
        (universalDistGame testGroupFamily testD23 true)
        (fun _ (_ : Unit) (A : ∀ k, UniversalDistAdversary testGroupFamily (testD23 k) Unit Unit) =>
          ∀ k, (A k).Admissible) (fun _ _ => 0) ∧
      Game.advantage
        (universalDistGame testGroupFamily testD23 false
          (dhTripleDistinguisher testGroupFamily testD23) n)
        (universalDistGame testGroupFamily testD23 true
          (dhTripleDistinguisher testGroupFamily testD23) n) = 10 / 11 ∧
      ¬ Game.IndistinguishableWithin
          (universalDistGame testGroupFamily testD23 false)
          (universalDistGame testGroupFamily testD23 true)
          (fun (_ : ℕ) (_ : Unit) A => A = dhTripleDistinguisher testGroupFamily testD23)
          (fun _ _ => 1 / 2) ∧
      Game.succProbability
        (universal2GuessGameFamily testGroupFamily testD23
          (universal2TightGuesser testGroupFamily testD23 (fun _ => 3)) n) = 3 / 11 ∧
      ¬ Game.SuccWithin (universal2GuessGameFamily testGroupFamily testD23)
          (fun (_ : ℕ) (_ : Unit) A =>
            A = universal2TightGuesser testGroupFamily testD23 (fun _ => 3))
          (fun _ _ => 2 / 11) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact universalDist_indistinguishableWithin testGroupFamily testD23 _ (fun n _ _ h => h n)
  · have hsub : (1 : ℝ≥0) - (11 : ℝ≥0)⁻¹ = 10 / 11 := by
      rw [← NNReal.coe_inj, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
      norm_num
    have hadv := advantage_universalDistGame_dhTripleDistinguisher testGroupFamily testD23 n
    rw [order_testD23, Nat.cast_ofNat, hsub] at hadv
    exact hadv
  · have hlt : (1 / 2 : ℝ≥0) < 1 - ((11 : ℕ) : ℝ≥0)⁻¹ := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
      norm_num
    exact not_universalDist_indistinguishableWithin_of_dhTriple testGroupFamily testD23
      (fun (_ : ℕ) (_ : Unit) A => A = dhTripleDistinguisher testGroupFamily testD23)
      (fun _ _ => 1 / 2) n () rfl (by rw [order_testD23]; exact hlt)
  · have hsucc := succProbability_universal2TightGuesser_eq testGroupFamily testD23 (fun _ => 3) n
      (by rw [order_testD23]; decide)
    rw [order_testD23] at hsucc
    norm_num at hsucc ⊢
    exact hsucc
  · exact not_universal2GuessGame_succWithin_lt testGroupFamily testD23 (fun _ => 3)
      (fun (_ : ℕ) (_ : Unit) A => A = universal2TightGuesser testGroupFamily testD23 (fun _ => 3))
      (fun _ _ => 2 / 11) n () (by rw [order_testD23]; decide) rfl
      (by rw [order_testD23]; norm_num)

/-- Concrete `Q / 11` `SuccWithin` bound for admissible `universal2` guessers on `d23`. -/
theorem test_universal2Guess_succWithin_d23 {State₀ State₁ : ℕ → Type} :
    Game.SuccWithin (universal2GuessGameFamily (State₀ := State₀) (State₁ := State₁)
        testGroupFamily testD23)
      (fun n Q A => (A n).Admissible Q) (fun _ Q => (Q : ℝ≥0) / 11) := by
  simpa only [order_testD23, Nat.cast_ofNat] using
    universal2GuessGame_succWithin (State₀ := State₀) (State₁ := State₁)
      testGroupFamily testD23 (fun _ Q => Q) (fun n Q A => (A n).Admissible Q)
      (fun _ _ _ hw => hw)

end ProjectiveHashTests

section KEMFromPKETests

/-- Malleable tag-flip transformation `b :: rest ↦ (!b) :: rest`. -/
def flipTagMaul : ℕ → List Bool → List Bool
  | _, [] => [true]
  | _, b :: rest => (!b) :: rest

private theorem computableInPolyTime_flipTagMaul :
    ComputableInPolyTime (fun p : ℕ × List Bool => flipTagMaul p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have hcons : (fun p : ℕ × List Bool => flipTagMaul p.1 p.2) =
      fun p => if p.2.isEmpty then [true] else (!(p.2.headD false)) :: p.2.tail := by
    funext ⟨n, w⟩
    cases w <;> rfl
  rw [hcons]
  polytime

/-- Toy malleable randomized tag PKE (`encrypt _ _ m := (· :: m) <$> uniform Bool`) and
query-bounded KEM transfer tests with `keyLen = 3`. -/
theorem test_kemMaul_1query_break (n : ℕ) :
    let enc : ℕ → List Bool → List Bool → ProbComp (List Bool) :=
      fun _ _ m => (· :: m) <$> ProbComp.uniform Bool
    let dec : ℕ → List Bool → List Bool → Option (List Bool) :=
      fun _ _ c => match c with | [] => none | _ :: rest => some rest
    IsOraclePPT encBool (kemMaulDistinguisher flipTagMaul) ∧
      (∀ aux, (kemMaulDistinguisher flipTagMaul n aux).IsQueryBounded 1) ∧
      7 / 8 ≤ Game.advantage
        (kemCCAGameReal (fun _ _ => true) (fun _ => pure ([], []))
          (encryptKeyEncaps (fun _ => 3) enc) dec (kemMaulDistinguisher flipTagMaul) n)
        (kemCCAGameIdeal (fun _ _ => true) (fun _ => 3) (fun _ => pure ([], []))
          (encryptKeyEncaps (fun _ => 3) enc) dec (kemMaulDistinguisher flipTagMaul) n) ∧
      ¬ Game.IndistinguishableWithin
          (kemCCAGameReal (fun _ _ => true) (fun _ => pure ([], []))
            (encryptKeyEncaps (fun _ => 3) enc) dec)
          (kemCCAGameIdeal (fun _ _ => true) (fun _ => 3) (fun _ => pure ([], []))
            (encryptKeyEncaps (fun _ => 3) enc) dec)
          (fun (_ : ℕ) (_ : Unit) D => D = kemMaulDistinguisher flipTagMaul)
          (fun _ _ => 1 / 2) := by
  intro enc dec
  have hmall : ∀ pk sk k ct,
      (pk, sk) ∈ (ProbComp.eval (pure ([], []) : ProbComp (List Bool × List Bool))).support →
      k ∈ (BitString.uniformList 3).support →
      ct ∈ (ProbComp.eval (enc n pk k)).support →
      flipTagMaul n ct ≠ ct ∧ true = true ∧ dec n sk (flipTagMaul n ct) = some k := by
    intro pk sk k ct _ _ hct
    simp only [enc, ProbComp.eval_map, ProbComp.eval_uniform,
      PMF.mem_support_map_iff] at hct
    rcases hct with ⟨b, -, rfl⟩
    refine ⟨?_, rfl, ?_⟩
    · intro h
      have h0 := congrArg (List.headD · false) h
      cases b <;> simp [flipTagMaul] at h0
    · rfl
  have hsub : (1 : ℝ≥0) - (2 : ℝ≥0)⁻¹ ^ 3 = 7 / 8 := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  have hge := advantage_kemCCA_kemMaulDistinguisher_ge (fun _ _ => true) (fun _ => 3)
    (fun _ => pure ([], [])) enc dec flipTagMaul n hmall
  rw [hsub] at hge
  refine ⟨isOraclePPT_kemMaulDistinguisher computableInPolyTime_flipTagMaul,
    fun aux => isQueryBounded_kemMaulDistinguisher flipTagMaul n aux, hge, ?_⟩
  exact not_kemCCA_indistinguishableWithin_of_malleable (fun _ _ => true) (fun _ => 3)
    (fun _ => pure ([], [])) enc dec flipTagMaul
    (fun (_ : ℕ) (_ : Unit) D => D = kemMaulDistinguisher flipTagMaul) (fun _ _ => 1 / 2) n ()
    rfl hmall (by rw [hsub]; norm_num)

/-- Query-bounded transfer check from `cca2WordGame` to `kemCCAGameReal`/`kemCCAGameIdeal`. -/
theorem test_kemCCA_queryBounded_step
    (ctSpace : ℕ → List Bool → Bool) (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    (ε : ℕ → ℕ → ℝ≥0)
    (hsource : Game.IndistinguishableWithin
      (cca2WordGame ctSpace keyGen encrypt decrypt false)
      (cca2WordGame ctSpace keyGen encrypt decrypt true)
      (fun n q A => (∀ pk, (A.choose n pk).IsQueryBounded 0) ∧
        ∀ st ct, (A.guess n st ct).IsQueryBounded q) ε) :
    Game.IndistinguishableWithin
      (kemCCAGameReal ctSpace keyGen (encryptKeyEncaps keyLen encrypt) decrypt)
      (kemCCAGameIdeal ctSpace keyLen keyGen (encryptKeyEncaps keyLen encrypt) decrypt)
      (fun n q D => ∀ aux, (D n aux).IsQueryBounded q) ε :=
  kemCCA_indistinguishableWithin_of_queryBounded ctSpace keyLen keyGen encrypt decrypt ε hsource

/-- Joint PPT and computable `(0, Q)`-query bound test on `kemToCCAAdversary`. -/
theorem test_kemToCCAAdversary_isPPT_with_queryBound {keyLen : ℕ → ℕ}
    {distinguisher : OracleDistinguisher}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hdist : IsOraclePPT encBool distinguisher) :
    (kemToCCAAdversary keyLen distinguisher).IsPPT encBits ∧
      ∃ Q : ℕ → ℕ, ComputableInPolyTime Q encUnary encUnary ∧ PolynomiallyBounded Q ∧
        (∀ n pk, ((kemToCCAAdversary keyLen distinguisher).choose n pk).IsQueryBounded 0) ∧
        ∀ n state ct, ((kemToCCAAdversary keyLen distinguisher).guess n state ct).IsQueryBounded
          (Q (n + state.length + ct.length)) :=
  kemToCCAAdversary_isPPT_with_queryBound hkeyLen hdist

end KEMFromPKETests

end

end CslibFrontierTests.Crypto.ConcreteHybridProjHashKemCca
