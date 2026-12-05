/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module

import CslibFrontier.Crypto.Protocols.MAC.VariableLength.Concrete
import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle.Concrete
import CslibFrontier.Crypto.Protocols.SigmaProtocol.ProofOfKnowledge.Concrete
import CslibFrontier.Crypto.Protocols.SigmaProtocol.SchnorrIdentification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ZMod
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform

/-!
# Checked tests for concrete VariableLength MAC, WordRandomOracle, and PoK modules

Exercises:
1. `MAC.VariableLength.Concrete`: `(q, maxLen)` query-budget expansion of
   `blockwiseBoundedReduction`, concrete `SuccWithin` transfer, concrete-to-asymptotic recovery of
   `BlockwiseEUFCMA`, and certified PPT 1- and 2-query refutations on flawed encoders.
2. `Signature.WordRandomOracle.Concrete`: channel-split and total query preservation under
   `routeWordProgram`, concrete `SUF-CMA → EUF-CMA`, `CallBounded → SUFCMA/EUFCMA`,
   `WithinKeyQueries → SUFCMA/EUFCMA`, and a `1`-query malleable signature separation
   (`wordEufCmaGame = PMF.pure false` vs. `wordSufCmaGame = PMF.pure true`).
3. `SigmaProtocol.ProofOfKnowledge.Concrete`: concrete `SuccWithin` knowledge extraction,
   `MaliciousProver.WithinTime` schedule existence, `negligible_acceptanceGame_of_extractionGame`,
   and an exact `1 / 2` witnessless challenge-guessing prover over `ZMod 2`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteVarMacWordRomSigmaPoK

open Cslib Cslib.Crypto Cslib.Probability Cslib.Interactive
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Variable-length blockwise MAC concrete security -/

section VarMac

open BlockwiseMAC

/-- Concrete `WithinReductionQueries` transfer from fixed-length `M.eufCmaGame` to blockwise
EUF-CMA (`fullEncoder`), plus concrete-to-asymptotic `BlockwiseEUFCMA` recovery from both
`WithinQueries` and `WithinTimeAndQueries`. -/
example (M : MACScheme) (tagBound : ℕ → ℕ)
    (htagBound : ∀ n, ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, ∀ msg,
      msg.length = M.msgLen n → ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support,
        tag.length ≤ tagBound n)
    {ε : ℕ → ℕ → ℝ≥0}
    (hsrc : Game.SuccWithin (fun A n => ProbComp.eval (M.eufCmaGame A n)) Game.WithinQueries ε)
    (hneg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible fun n => ε n (Q n))
    {εTQ : ℕ → ℕ × ℕ → ℝ≥0}
    (hsrcTQ : Game.SuccWithin (fun A n => ProbComp.eval (M.eufCmaGame A n))
      (Game.WithinTimeAndQueries (encProd encBits encBits)) εTQ)
    (hnegTQ : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible fun n => εTQ n (T n, Q n))
    (hmsgLen : PolynomiallyLowerBounded M.msgLen) :
    Game.SuccWithin
      (fun F n => ProbComp.eval (M.blockwiseGame fullEncoder F.toAdversary n))
      (M.WithinReductionQueries tagBound)
      (fun n r =>
        ε n r.2 + ((∑ i ∈ Finset.range r.1, i : ℕ) : ℝ≥0) / 2 ^ fieldWidth (M.msgLen n)) ∧
    M.BlockwiseEUFCMA fullEncoder ∧ M.BlockwiseEUFCMA fullEncoder :=
  ⟨M.succWithin_blockwiseGame_withinReduction hsrc tagBound htagBound,
    M.blockwiseEUFCMA_of_succWithin_withinQueries hsrc hneg hmsgLen,
    M.blockwiseEUFCMA_of_succWithin_withinTimeAndQueries hsrcTQ hnegTQ hmsgLen⟩

/-- Explicit-length fixed-length MAC scheme with `msgLen n = 12 * (n + 1)` so
`3 ≤ fieldWidth (M.msgLen n)` for every `n`. -/
private def fixed12MAC : MACScheme where
  msgLen n := 12 * (n + 1)
  msgLen_polyTime :=
    ComputableInPolyTime.unary_mul' (.const 12) (ComputableInPolyTime.unary_add' .id' (.const 1))
  keyGen _ := pure []
  keyGen_ppt := by fun_prop
  sign _ _ := pure [false]
  sign_ppt := by fun_prop
  verify _ _ tag := tag == [false]
  verify_polyTime := by fun_prop
  verify_sign _ _ _ _ _ tag htag := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
    simp [htag]

/-- Certified PPT `= 1` forgery witnesses and concrete `Game.SuccWithin` `WithinQueries`
refutations against the three omitted-field encoders on `fixed12MAC`. -/
example :
    ¬ Game.SuccWithin
        (fun F n => ProbComp.eval (fixed12MAC.blockwiseGame noIndexEncoder F.toAdversary n))
        BlockwiseMACForger.WithinQueries (fun _ _ => 1 / 2) ∧
      ¬ Game.SuccWithin
        (fun F n => ProbComp.eval (fixed12MAC.blockwiseGame noLengthEncoder F.toAdversary n))
        BlockwiseMACForger.WithinQueries (fun _ _ => 1 / 2) ∧
      ¬ Game.SuccWithin
        (fun F n => ProbComp.eval (fixed12MAC.blockwiseGame noIdentifierEncoder F.toAdversary n))
        BlockwiseMACForger.WithinQueries (fun _ _ => 1 / 2) := by
  have hbreak : ∀ q maxLen : ℕ → ℕ, PolynomiallyBounded q → PolynomiallyBounded maxLen →
      ∃ n, 3 ≤ fieldWidth (fixed12MAC.msgLen n) ∧ (1 / 2 : ℝ≥0) < 1 :=
    fun _ _ _ _ => ⟨0, by decide, by norm_num⟩
  exact ⟨fixed12MAC.not_succWithin_blockwiseGame_noIndex hbreak,
    fixed12MAC.not_succWithin_blockwiseGame_noLength hbreak,
    fixed12MAC.not_succWithin_blockwiseGame_noIdentifier hbreak⟩

end VarMac

/-! ### 2. WordRandomOracle concrete security and malleability separation -/

section WordRom

open Protocols.ROMSignature

/-- Channel-split and total query budgets pass cleanly through `routeWordProgram`. -/
example :
    let prog : WordOracleComp Bool (List Bool × List Bool) := do
      let s ← ProbOracleComp.query (false, [])
      let h ← ProbOracleComp.query (true, s)
      return (s, h)
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (signingCost (M := List Bool) (Query := List Bool)))
      (routeWordProgram encBool prog) 1 ∧
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (hashCost (M := List Bool) (Query := List Bool)))
      (routeWordProgram encBool prog) 1 ∧
    (routeWordProgram encBool prog).IsQueryBounded 2 := by
  intro prog
  have hs : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) wordSigningCost) prog 1 := by
    dsimp only [prog, ProbOracleComp.query]
    refine ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) wordSigningCost)
      (Sum.inr (false, []))).bind fun s =>
      (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) wordSigningCost)
        (Sum.inr (true, s))).bind fun h => .pure (s, h) 0).mono ?_
    simp [wordSigningCost]
  have hh : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) wordHashCost) prog 1 := by
    dsimp only [prog, ProbOracleComp.query]
    refine ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) wordHashCost)
      (Sum.inr (false, []))).bind fun s =>
      (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) wordHashCost)
        (Sum.inr (true, s))).bind fun h => .pure (s, h) 0).mono ?_
    simp [wordHashCost]
  have hq : prog.IsQueryBounded 2 := by
    dsimp only [prog, ProbOracleComp.IsQueryBounded]
    refine ((ProbOracleComp.IsQueryBounded.query (false, [])).bind fun s =>
      (ProbOracleComp.IsQueryBounded.query (true, s)).bind fun h => .pure (s, h) 0).mono ?_
    simp
  exact ⟨isCostBounded_signing_routeWordProgram encBool hs,
    isCostBounded_hash_routeWordProgram encBool hh,
    isQueryBounded_routeWordProgram encBool hq⟩

/-- Concrete SUF-CMA → EUF-CMA, `WithinKeyQueries` recovery, and `CallBounded` bridges compose
without extra assumptions. -/
example {Digest : ℕ → Type} [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)]
    {digestEncoding : (n : ℕ) → Digest n ↪ List Bool}
    {scheme : (n : ℕ) → Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (Digest n)}
    {gen : ℕ → ProbComp (List Bool × List Bool)} {keyC keyD : ℕ}
    (hgen : ∀ n keys, keys ∈ (ProbComp.eval (gen n)).support →
      keys.1.length ≤ keyC * (n + 1) ^ keyD)
    (hscheme : ∀ n, (scheme n).keyGen = ProbComp.eval (gen n))
    {pkLen : ℕ → ℕ} (hpk : PolynomiallyBounded pkLen) {ε₁ : ℕ → ℕ → ℝ≥0}
    (hsufW : Game.SuccWithin (fun f n => wordSufCmaGame (digestEncoding n) (scheme n) (f n))
      (WithinKeyQueries pkLen) ε₁)
    (hneg₁ : ∀ q : ℕ → ℕ, PolynomiallyBounded q → Negligible fun n => ε₁ n (q n))
    {ε₂ : ℕ → ℕ × ℕ → ℝ≥0}
    (hsufC : ∀ n signs hashes
      (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (Digest n)),
      A.CallBounded signs hashes →
      Game.succProbability (sufCmaGame (scheme n) A) ≤ ε₂ n (signs, hashes))
    (hneg₂ : ∀ q : ℕ → ℕ, PolynomiallyBounded q → Negligible fun n => ε₂ n (q n, q n)) :
    Game.SuccWithin (fun f n => wordEufCmaGame (digestEncoding n) (scheme n) (f n))
      (WithinKeyQueries pkLen) ε₁ ∧
    EUFCMA digestEncoding scheme ∧
    SUFCMA digestEncoding scheme :=
  ⟨succWithin_wordEufCmaGame_of_wordSufCmaGame hsufW,
    eufCma_of_succWithin_withinKeyQueries hpk
      (succWithin_wordEufCmaGame_of_wordSufCmaGame hsufW) hneg₁,
    sufCma_of_succWithin_callBounded hgen hscheme hsufC hneg₂⟩

/-- Malleable word signature scheme where `msg = []` accepts both `[]` and `[true]`, while honest
signing always outputs `[]`. -/
private noncomputable def malleableScheme :
    Protocols.ROMSignature.Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      Bool where
  keyGen := PMF.pure ([], [])
  SignCoins := Unit
  signCoins _ _ := PMF.pure ()
  sign _ _ _ := pure []
  verify _ msg sig := pure (decide (msg = [] ∧ (sig = [] ∨ sig = [true])))

/-- A `1`-query `IsOraclePPT` tweak forger loses `wordEufCmaGame` (`= 0`) and wins
`wordSufCmaGame` (`= 1`), refuting concrete `WithinKeyQueries` SUF-CMA `< 1`. -/
example :
    IsOraclePPT (encProd encBits encBits)
      (tweakForger (fun _ => 1) (fun _ _ => [true]) []) ∧
    wordEufCmaGame encBool malleableScheme
      (tweakForger (fun _ => 1) (fun _ _ => [true]) [] 0) = PMF.pure false ∧
    wordSufCmaGame encBool malleableScheme
      (tweakForger (fun _ => 1) (fun _ _ => [true]) [] 0) = PMF.pure true ∧
    ¬ Game.SuccWithin
        (fun forger n => wordSufCmaGame encBool malleableScheme (forger n))
        (WithinKeyQueries fun _ => 0) (fun _ _ => 1 / 2) := by
  have hppt : IsOraclePPT (encProd encBits encBits)
      (tweakForger (fun _ => 1) (fun _ _ => [true]) []) :=
    isOraclePPT_tweakForger (by fun_prop) (by fun_prop) []
  have heuf := wordEufCmaGame_tweakForger encBool malleableScheme
    (fun _ => 1) (fun _ _ => [true]) [] 0
  have hnot : ¬ Game.SuccWithin
      (fun forger n => wordSufCmaGame (Digest := Bool) encBool malleableScheme (forger n))
      (WithinKeyQueries fun _ => 0) (fun _ _ => 1 / 2) := by
    refine not_succWithin_wordSufCmaGame_of_malleable (Digest := fun _ => Bool)
      (digestEncoding := fun _ => encBool) (scheme := fun _ => malleableScheme)
      (fun _ => 0) (fun _ => 1) (fun _ _ => [true]) [] ⟨0, 1, le_rfl, by norm_num, ?_⟩
    intro keys hkeys r hr cache out hout
    simp only [malleableScheme, OracleComp.interpret_pure, StateT.run_pure,
      PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hout
    obtain ⟨h1, _⟩ := Prod.mk.inj hout
    refine ⟨by simp [h1], by simp [h1], fun ver hver => ?_⟩
    simp only [malleableScheme, OracleComp.interpret_pure, StateT.run_pure,
      PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hver
    obtain ⟨hv, _⟩ := Prod.mk.inj hver
    simp [hv]
  have hsuf : wordSufCmaGame encBool malleableScheme
      (tweakForger (fun _ => 1) (fun _ _ => [true]) [] 0) = PMF.pure true := by
    refine wordSufCmaGame_tweakForger_eq_one encBool malleableScheme
      (fun _ => 1) (fun _ _ => [true]) [] 0 ?_ ?_ ?_
    · intro _ _ _ _ _ out hout
      simp only [malleableScheme, OracleComp.interpret_pure, StateT.run_pure,
        PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hout
      obtain ⟨h1, _⟩ := Prod.mk.inj hout
      simp [h1]
    · intro _ _ _ _ _ out hout
      simp only [malleableScheme, OracleComp.interpret_pure, StateT.run_pure,
        PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hout
      obtain ⟨h1, _⟩ := Prod.mk.inj hout
      simp [h1]
    · intro _ _ _ _ _ out _ ver hver
      simp only [malleableScheme, OracleComp.interpret_pure, StateT.run_pure,
        PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hver
      obtain ⟨hv, _⟩ := Prod.mk.inj hver
      simp [hv]
  exact ⟨hppt, heuf, hsuf, hnot⟩

end WordRom

/-! ### 3. Sigma-protocol ProofOfKnowledge concrete security over `ZMod 2` -/

section PoK

open Protocols SigmaProtocol

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev zmod2Id : ZMod 2 ↪ ZMod 2 := Function.Embedding.refl _

private noncomputable def zmod2Enc : Encoding ℕ (fun _ => ZMod 2) (fun _ => ZMod 2)
    (fun _ => ZMod 2) (fun _ => ZMod 2) where
  index := encUnary
  statement _ := encZMod 2
  commitment _ := encZMod 2
  challenge _ := encZMod 2
  response _ := encZMod 2

private noncomputable def zmod2SampleChallenge (_ : ℕ) : ProbComp (ZMod 2) :=
  (fun b => if b then (1 : ZMod 2) else 0) <$> ProbComp.uniform Bool

private def boolToZMod2Equiv : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> decide
  right_inv z := by fin_cases z <;> rfl

private theorem eval_zmod2SampleChallenge (n : ℕ) :
    ProbComp.eval (zmod2SampleChallenge n) = PMF.uniformOfFintype (ZMod 2) := by
  dsimp only [zmod2SampleChallenge]
  rw [ProbComp.eval_map, ProbComp.eval_uniform]
  exact PMF.uniformOfFintype_map_equiv boolToZMod2Equiv

private theorem isPPTOn_zmod2SampleChallenge :
    IsPPTOn zmod2Enc.index encBits fun n => zmod2Enc.challenge n <$> zmod2SampleChallenge n := by
  have heq : (fun n => zmod2Enc.challenge n <$> zmod2SampleChallenge n) = fun _ =>
      (fun b : Bool => if b then encZMod 2 (1 : ZMod 2) else encZMod 2 (0 : ZMod 2)) <$>
        ProbComp.uniform Bool := by
    funext _
    simp only [zmod2Enc, zmod2SampleChallenge, Functor.map_map]
    congr 1
    funext a
    cases a <;> rfl
  rw [heq]
  have hcomp : ComputableInPolyTime
      (fun b : Bool => if b then encZMod 2 (1 : ZMod 2) else encZMod 2 (0 : ZMod 2))
      encBool encBits :=
    ComputableInPolyTime.of_finite _
  have hunif : IsPPTOn encUnary encBool fun _ => ProbComp.uniform Bool :=
    (ComputesInTimeOn.uniform_bool encUnary).isPPTOn (PolyBounded.const 1)
  exact IsPPTOn.map hunif hcomp

private noncomputable def zmod2ZeroSimWord :
    ℕ × List Bool × List Bool → ProbComp (List Bool × List Bool) :=
  fun (_, yWord, cWord) => do
    let b ← ProbComp.uniform Bool
    let t := if (cWord == encZMod 2 (1 : ZMod 2)) && (yWord == encZMod 2 (1 : ZMod 2)) then
      encZMod 2 (1 : ZMod 2) else encZMod 2 (0 : ZMod 2)
    let z := if b then encZMod 2 (1 : ZMod 2) else encZMod 2 (0 : ZMod 2)
    return (t, z)

private theorem isPPTOn_zmod2ZeroSimWord :
    IsPPTOn (encSimulatorWordInput zmod2Enc.index) (encProd encBits encBits)
      zmod2ZeroSimWord := by
  unfold zmod2ZeroSimWord
  have hfirst : IsPPTOn (encSimulatorWordInput zmod2Enc.index) encBool
      fun _ => ProbComp.uniform Bool :=
    (ComputesInTimeOn.uniform_bool _).isPPTOn (PolyBounded.const 1)
  have hpost : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × Bool =>
        (if (q.1.2.2 == encZMod 2 (1 : ZMod 2)) && (q.1.2.1 == encZMod 2 (1 : ZMod 2)) then
            encZMod 2 (1 : ZMod 2) else encZMod 2 (0 : ZMod 2),
          if q.2 then encZMod 2 (1 : ZMod 2) else encZMod 2 (0 : ZMod 2)))
      (encProd (encSimulatorWordInput zmod2Enc.index) encBool) (encProd encBits encBits) := by
    fun_prop
  exact IsPPTOn.bind_with hfirst (ComputableInPolyTime.isPPTOn hpost)

private theorem wordSimulatorRealizedBy_zmod2Zero :
    WordSimulatorRealizedBy zmod2Enc
      (fun _ => linearSimulate (fun _ : ZMod 2 => LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) 0)
        id zmod2Id)
      zmod2ZeroSimWord (fun _ => 0) := by
  intro n y c
  suffices h :
      ((linearSimulate (fun _ : ZMod 2 => LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) 0)
          id zmod2Id y c).map (Prod.map (zmod2Enc.commitment n) (zmod2Enc.response n))) =
        ProbComp.eval (zmod2ZeroSimWord (n, zmod2Enc.statement n y, zmod2Enc.challenge n c)) by
    rw [h]
    exact CloseTo.refl _
  dsimp only [zmod2ZeroSimWord, linearSimulate, zmod2Enc]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [← eval_zmod2SampleChallenge n, zmod2SampleChallenge, ProbComp.eval_map, ProbComp.eval_uniform,
    PMF.map_comp, PMF.map_comp]
  have hRHS :
      ((PMF.uniformOfFintype Bool).bind fun a => PMF.pure
        (if ((encZMod 2) c == (encZMod 2) 1 && (encZMod 2) y == (encZMod 2) 1) = true then
            (encZMod 2) 1 else (encZMod 2) 0,
          if a = true then (encZMod 2) 1 else (encZMod 2) 0)) =
      PMF.map (fun a =>
        (if ((encZMod 2) c == (encZMod 2) 1 && (encZMod 2) y == (encZMod 2) 1) = true then
            (encZMod 2) 1 else (encZMod 2) 0,
          if a = true then (encZMod 2) 1 else (encZMod 2) 0))
        (PMF.uniformOfFintype Bool) := rfl
  rw [hRHS]
  congr 1
  funext b
  cases b <;> fin_cases y <;> fin_cases c <;>
    simp only [Function.comp_def, Prod.map_apply, LinearMap.toSpanSingleton_apply, zmod2Id,
      smul_eq_mul] <;>
    decide

/-- Generic `Game.SuccWithin` reduction check over arbitrary resource predicates (`of_le` and
`of_closeTo`). -/
example {I : Type} {X Y T C Z W : I → Type} [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    {R : ∀ i, W i → Y i → Prop} {enc : Encoding I Y T C Z} {encW : ∀ i, W i ↪ List Bool}
    {extract : ∀ i, Y i → T i → C i → Z i → C i → Z i → W i}
    {extractWord :
      I × List Bool × List Bool × List Bool × List Bool × List Bool × List Bool → List Bool}
    (hsound : ∀ i, (P i).SpecialSoundness (R i) (extract i))
    (hreal : ExtractorRealizedBy enc encW extract extractWord)
    {sampleChallenge : ∀ i, ProbComp (C i)} {κ δ : I → ℝ≥0}
    (hκ : ∀ i c, (ProbComp.eval (sampleChallenge i) c).toReal ≤ κ i)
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
        acceptanceGame P enc A (idx n) y (ProbComp.eval (sampleChallenge (idx n))))
      ProverWithin
      (fun n r =>
        κ (idx n) / 2 + NNReal.sqrt (εExt n (mapRes n r) + (κ (idx n)) ^ 2 / 4)) ∧
    Game.SuccWithin
      (fun A n => (stmtGen n).bind fun y =>
        acceptanceGame P enc A (idx n) y (PMF.uniformOfFintype (C (idx n))))
      ProverWithin
      (fun n r => (1 : ℝ≥0) / Fintype.card (C (idx n)) + 2 * δ (idx n) +
        NNReal.sqrt (εExt n (mapRes n r))) :=
  ⟨succWithin_acceptanceGame_of_le
      hsound hreal sampleChallenge κ hκ idx stmtGen hext mapRes hwithin,
    succWithin_acceptanceGame_of_closeTo hsound hreal hclose idx stmtGen hext mapRes hwithin⟩

/-- Concrete-to-asymptotic recovery check (`negligible_acceptanceGame_of_extractionGame`). -/
example {I : Type} {X Y T C Z W : I → Type} [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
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
      acceptanceGame P enc A (idx n) y (PMF.uniformOfFintype (C (idx n)))) :=
  negligible_acceptanceGame_of_extractionGame
    hsound hreal hclose hchalPPT hextPoly idx stmtGen hcardNeg hδNeg hhard hA

/-- Exact `1 / 2` acceptance-probability tightness on the witnessless statement `y = 1` for
`schnorr zmod2Id (0 : ZMod 2)`: every extractor has success probability `0`
(`extractionGame = pure false`), while `guessingWordProver` is `MaliciousProver.IsPPT`, admits
`MaliciousProver.WithinTime`, and achieves acceptance probability at least `1 / 2`, refuting
`Game.SuccWithin _ _ (fun _ _ => 1 / 4)`. -/
example :
    let P : ℕ → SigmaProtocol (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) :=
      fun _ => schnorr zmod2Id (0 : ZMod 2)
    let R : ℕ → ZMod 2 → ZMod 2 → Prop := fun _ x y => x • (0 : ZMod 2) = y
    let A := guessingWordProver zmod2Enc zmod2SampleChallenge zmod2ZeroSimWord
    A.IsPPT zmod2Enc.index ∧
    (∃ r : ℕ → ℕ × ℕ,
      PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2) ∧
      ∀ n, A.WithinTime zmod2Enc.index (fun _ => 2) (fun _ => 2) id n (r n)) ∧
    (∀ E : ℕ × List Bool → ProbComp (List Bool),
      Game.succProbability (extractionGame zmod2Enc (fun _ => encZMod 2) R E 0 (1 : ZMod 2)) = 0) ∧
    (1 / 2 : ℝ≥0) ≤ Game.succProbability
      (acceptanceGame P zmod2Enc A 0 (1 : ZMod 2) (PMF.uniformOfFintype (ZMod 2))) ∧
    ¬ Game.SuccWithin
        (fun A' n => (PMF.pure (1 : ZMod 2)).bind fun y =>
          acceptanceGame P zmod2Enc A' n y (PMF.uniformOfFintype (ZMod 2)))
        (MaliciousProver.WithinTime zmod2Enc.index (fun _ => 2) (fun _ => 2) id)
        (fun _ _ => 1 / 4) := by
  intro P R A
  have hPPT : A.IsPPT zmod2Enc.index :=
    isPPT_guessingWordProver isPPTOn_zmod2SampleChallenge isPPTOn_zmod2ZeroSimWord
  have hTime := MaliciousProver.IsPPT.exists_withinTime
    (encI := zmod2Enc.index) (stmtLen := fun _ => 2) (chalLen := fun _ => 2) (idx := id)
    (by
      rw [show (fun n => (zmod2Enc.index (id n)).length) = fun n => n from
        funext fun n => by simp only [zmod2Enc, encUnary_apply, List.length_replicate, id_eq]]
      fun_prop)
    (by fun_prop) (by fun_prop) hPPT
  have hExtZero : ∀ E, Game.succProbability
      (extractionGame zmod2Enc (fun _ => encZMod 2) R E 0 (1 : ZMod 2)) = 0 := by
    intro E
    have hnone : ∀ x : ZMod 2, ¬ R 0 x (1 : ZMod 2) := fun x hx => by
      simp [R] at hx
    simp only [extractionGame, hnone, and_false, exists_const, decide_false,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [PMF.bind_eq_pure_of_forall_mem_support fun _ _ => rfl]
    simp [Game.succProbability]
  have hLower : (1 / 2 : ℝ≥0) ≤ Game.succProbability
      (acceptanceGame P zmod2Enc A 0 (1 : ZMod 2) (PMF.uniformOfFintype (ZMod 2))) := by
    have h := toNNReal_one_sub_div_card_le_succProbability_guessingWordProver
      (P := P) (R := R) (enc := zmod2Enc) (sampleChallenge := zmod2SampleChallenge)
      (fun _ => schnorr_specialHVZK) wordSimulatorRealizedBy_zmod2Zero 0 (1 : ZMod 2)
    simpa [ZMod.card, ENNReal.toNNReal_ofNat] using h
  obtain ⟨r, hr₁, hr₂, hWr⟩ := hTime
  have hRefute : ¬ Game.SuccWithin
      (fun A' n => (PMF.pure (1 : ZMod 2)).bind fun y =>
        acceptanceGame P zmod2Enc A' n y (PMF.uniformOfFintype (ZMod 2)))
      (MaliciousProver.WithinTime zmod2Enc.index (fun _ => 2) (fun _ => 2) id)
      (fun _ _ => 1 / 4) := by
    refine not_succWithin_acceptanceGame_of_guessingWordProver
      (P := P) (R := R) (enc := zmod2Enc) (sampleChallenge := zmod2SampleChallenge)
      (fun _ => schnorr_specialHVZK) wordSimulatorRealizedBy_zmod2Zero
      id (fun _ => PMF.pure (1 : ZMod 2)) ⟨0, r 0, hWr 0, ?_⟩
    simp only [ZMod.card, Nat.cast_ofNat, tsub_zero, one_div, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_ofNat]
    norm_num
  exact ⟨hPPT, ⟨r, hr₁, hr₂, hWr⟩, hExtZero, hLower, hRefute⟩

end PoK

end CslibFrontierTests.Crypto.ConcreteVarMacWordRomSigmaPoK
