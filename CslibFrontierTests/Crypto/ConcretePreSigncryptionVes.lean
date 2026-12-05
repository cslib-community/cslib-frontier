/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.ProxyReEncryption.Concrete
public import CslibFrontier.Crypto.Protocols.Signcryption.Concrete
public import CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig.Concrete

/-!
# Instantiation and boundary tests for concrete PRE, Signcryption, and VES bounds

Validates `ProxyReEncryption/Concrete`, `Signcryption/Concrete`, and
`VerifiablyEncryptedSig/Concrete` on finite prime-order (`ZMod 7`) and non-cyclic
(`ZMod 7 × ZMod 7`) instances without introducing `False` or refutable hypotheses, together with
test-local broken-parameter sanity checks (`P.Z = 0` for `AFGH`, `xB = 0` for `SDSS1`, `h = 0` for
`VES`).
-/

namespace CslibFrontierTests.Crypto.ConcretePreSigncryptionVes

open Cslib.Crypto Cslib.Crypto.ProxyReEncryption Cslib.Crypto.Protocols.Signcryption
  Cslib.Crypto.VerifiablyEncryptedSig Cslib.Probability
open scoped ENNReal NNReal

public section

/-- Constant-`ZMod 7` prime family helper. -/
abbrev z7 : ℕ → ℕ := fun _ => 7

private theorem seven_prime : Nat.Prime 7 := by decide

private theorem one_z7_ne_zero : (1 : ZMod 7) ≠ 0 := by decide

instance : ∀ n, Fact (z7 n).Prime := fun _ => Fact.mk seven_prime

section PRETests

/-- Unconditional `ε = 0` hiding of `bbsCpaRandGame` on `ZMod 7`. -/
theorem test_bbsCpaRand_z7 :
    Game.IndistinguishableWithin
      (bbsCpaRandGame (q := z7) (fun _ => (1 : ZMod 7)) (fun _ => 2) (fun _ => 5) false)
      (bbsCpaRandGame (q := z7) (fun _ => (1 : ZMod 7)) (fun _ => 2) (fun _ => 5) true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  bbsCpaRand_indistinguishableWithin (q := z7) (fun _ => ZMod.card 7) (fun _ => one_z7_ne_zero)
    (fun _ => 2) (fun _ => 5) _

/-- Conditional `DDH -> BBS` IND-CPA step helper instantiated over `ZMod 7`. -/
theorem test_bbsCpa_step_z7
    (DdhWithin : ℕ → Unit → (∀ n, ZMod (z7 n) × ZMod (z7 n) × ZMod (z7 n) → PMF Bool) → Prop)
    (CpaWithin : ℕ → Unit → (∀ n, ZMod (z7 n) × (ZMod (z7 n) × ZMod (z7 n)) → PMF Bool) → Prop)
    (ε : ℕ → Unit → ℝ≥0)
    (hddh : Game.IndistinguishableWithin (bbsDdhRealGame (q := z7) (fun _ => 1))
      (bbsDdhRandGame (q := z7) (fun _ => 1)) DdhWithin ε)
    (hstep : ∀ n r D, CpaWithin n r D →
      DdhWithin n r (bbsDdhDistinguisher (fun _ => (2 : ZMod 7)) D) ∧
      DdhWithin n r (bbsDdhDistinguisher (fun _ => (5 : ZMod 7)) D)) :
    Game.IndistinguishableWithin
      (bbsCpaGame (q := z7) (fun _ => (1 : ZMod 7)) (fun _ => 2) (fun _ => 5) false)
      (bbsCpaGame (q := z7) (fun _ => (1 : ZMod 7)) (fun _ => 2) (fun _ => 5) true)
      CpaWithin (fun n r => ε n r + ε n r) :=
  bbsCpa_indistinguishableWithin_of_reduction_le (q := z7) (fun _ => ZMod.card 7)
    (fun _ => one_z7_ne_zero) (fun _ => 2) (fun _ => 5) DdhWithin CpaWithin
    (fun _ r => r) ε hddh hstep

/-- Exact `0`-error BBS re-encryption hiding and `7⁻¹` blind key guessing on `ZMod 7`. -/
theorem test_bbsReEnc_and_blindKey_z7 :
    Game.IndistinguishableWithin
        (bbsReEncGame (q := z7) (fun _ => (1 : ZMod 7)) (fun _ => 4) (fun _ => 3) (fun _ => 5))
        (bbsReEncFreshGame (q := z7) (fun _ => (1 : ZMod 7)) (fun _ => 4) (fun _ => 5))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin (bbsBlindKeyGame (q := z7)) (fun (_ : ℕ) (_ : Unit) _ => True)
        (fun _ _ => (7 : ℝ≥0)⁻¹) :=
  have h3 : (3 : ZMod 7) ≠ 0 := by decide
  ⟨bbsReEnc_indistinguishableWithin (q := z7) _ _ _ _ (fun _ => h3) _,
   succWithin_bbsBlindKeyGame (q := z7) _⟩

/-- Colluding BBS key recovery succeeds with probability `1` on `ZMod 7`. -/
theorem test_bbsCollusion_z7 (n : ℕ) :
    Game.succProbability (bbsCollusionGame (q := z7) (fun _ => 3) (fun _ => 5) () n) = 1 :=
  have h5 : (5 : ZMod 7) ≠ 0 := by decide
  succProbability_bbsCollusionGame_eq_one (q := z7) (fun _ => 3) (fun _ => 5)
    (fun _ => h5) n

/-- Non-degenerate `AFGH` pairing parameters over `ZMod 7`. -/
@[expose] def afghZ7 : ∀ n, AFGH.Params (z7 n) (ZMod (z7 n)) (ZMod (z7 n)) := fun _ =>
  { g := 1
    pair := LinearMap.mul (ZMod 7) (ZMod 7) }

/-- Unconditional `AFGH` random-triple hiding, re-encryption hiding, and collusion decryption on
`ZMod 7`. -/
theorem test_afgh_z7 (n : ℕ) :
    Game.IndistinguishableWithin
        (afghCpaRandGame afghZ7 (fun _ => 1) (fun _ => 2) false)
        (afghCpaRandGame afghZ7 (fun _ => 1) (fun _ => 2) true)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (afghReEncGame afghZ7 (fun _ => 4) (fun _ => 3) (fun _ => 5))
        (afghReEncFreshGame afghZ7 (fun _ => 4) (fun _ => 5))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.succProbability (afghCollusionGame afghZ7 (fun _ => 3) (fun _ => 5)
        (fun _ => 4) (fun _ => 2) () n) = 1 := by
  have hZ : ∀ k, (afghZ7 k).Z ≠ 0 := fun _ => (by decide : (1 : ZMod 7) * 1 ≠ 0)
  have h3 : (3 : ZMod 7) ≠ 0 := by decide
  have h5 : (5 : ZMod 7) ≠ 0 := by decide
  exact ⟨afghCpaRand_indistinguishableWithin afghZ7 (fun _ => ZMod.card 7) hZ _ _ _,
    afghReEnc_indistinguishableWithin afghZ7 _ _ _ (fun _ => h3) _,
    succProbability_afghCollusionGame_eq_one afghZ7 _ _ (fun _ => h3)
      (fun _ => h5) _ _ n⟩

/-- Test-local broken-parameter sanity check: when `AFGH.Params.pair = 0` (`Z = 0`), `enc2` leaks
the plaintext in clear and a deterministic equality distinguisher achieves advantage `1`. -/
theorem test_afgh_zero_pair_leaks (n : ℕ) :
    let P0 : ∀ k, AFGH.Params (z7 k) (ZMod (z7 k)) (ZMod (z7 k)) := fun _ =>
      { g := 1, pair := 0 }
    let D : ∀ k, ZMod (z7 k) × (ZMod (z7 k) × ZMod (z7 k)) → PMF Bool :=
      fun _ c => PMF.pure (decide (c.2.2 = 1))
    Game.advantage (afghCpaGame P0 (fun _ => 0) (fun _ => 1) false D n)
      (afghCpaGame P0 (fun _ => 0) (fun _ => 1) true D n) = 1 := by
  intro P0 D
  have h0 : afghCpaGame P0 (fun _ => 0) (fun _ => 1) false D n = PMF.pure false := by
    ext b
    simp only [afghCpaGame, D, P0, AFGH.Params.enc2, AFGH.Params.Z, LinearMap.zero_apply,
      smul_zero, add_zero, PMF.pure_apply]
    have hne : ((0 : ZMod 7) = 1) = False := by decide
    simp [hne]
  have h1 : afghCpaGame P0 (fun _ => 0) (fun _ => 1) true D n = PMF.pure true := by
    ext b
    simp only [afghCpaGame, D, P0, AFGH.Params.enc2, AFGH.Params.Z, LinearMap.zero_apply,
      smul_zero, add_zero, PMF.pure_apply]
    simp
  rw [Game.advantage, Game.succProbability, Game.succProbability, h0, h1]
  simp

end PRETests

section SigncryptionTests

/-- Constant `s = 0` forgery adversary for `SDSS1`/`SDSS2`. -/
@[expose] noncomputable def zeroSAdversary (n : ℕ) : PMF (Ciphertext (ZMod 7) (z7 n)) :=
  PMF.pure ⟨0, 1, 0⟩

/-- Unconditional `0`-probability rejection of zero-scalar ciphertexts on `ZMod 7`. -/
theorem test_signcryption_zero_scalar_z7 :
    Game.SuccWithin
        (sdss1ForgeGame (q := z7) (G := fun _ => ZMod 7) (M := fun _ => ZMod 7)
          (fun _ _ _ => 1) (fun _ g => g) (fun _ => 1) (fun _ => 1) (fun _ => 3))
        (fun (_ : ℕ) (_ : Unit) A => ∀ n c, c ∈ (A n).support → c.s = 0) (fun _ _ => 0) ∧
      Game.SuccWithin
        (sdss2ForgeGame (q := z7) (G := fun _ => ZMod 7) (M := fun _ => ZMod 7)
          (fun _ _ _ => 1) (fun _ g => g) (fun _ => 1) (fun _ => 1) (fun _ => 3))
        (fun (_ : ℕ) (_ : Unit) A => ∀ n c, c ∈ (A n).support → c.s = 0 ∨ c.r = 0)
        (fun _ _ => 0) :=
  ⟨sdss1ZeroS_succWithin (q := z7) _ _ _ _ _ _ (fun _ _ _ h c hc => h _ c hc),
   sdss2ZeroSR_succWithin (q := z7) _ _ _ _ _ _ (fun _ _ _ h c hc => h _ c hc)⟩

/-- `zeroSAdversary` satisfies the zero-scalar admissibility predicate. -/
theorem test_zeroSAdversary_fails :
    Game.succProbability (sdss1ForgeGame (q := z7) (G := fun _ => ZMod 7)
      (M := fun _ => ZMod 7) (fun _ _ _ => 1) (fun _ g => g)
      (fun _ => 1) (fun _ => 1) (fun _ => 3) zeroSAdversary 0) = 0 := by
  have hb := test_signcryption_zero_scalar_z7.1 0 () zeroSAdversary (fun n c hc => by
    dsimp only [zeroSAdversary] at hc
    rw [PMF.support_pure, Set.mem_singleton_iff] at hc
    rw [hc])
  exact le_antisymm hb bot_le

/-- Concrete `2 * 7⁻¹` completeness-failure bounds for `SDSS1` and `SDSS2` on `ZMod 7`. -/
theorem test_signcryption_completeness_z7 :
    Game.SuccWithin
        (sdss1CompleteFailGame (q := z7) (G := fun _ => ZMod 7) (M := fun _ => ZMod 7)
          (fun _ _ _ => 1) (fun _ g => g) (fun _ => 1) (fun _ => 3) (fun _ => 4))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 2 * (7 : ℝ≥0)⁻¹) ∧
      Game.SuccWithin
        (sdss2CompleteFailGame (q := z7) (G := fun _ => ZMod 7) (M := fun _ => ZMod 7)
          (fun _ _ _ => 1) (fun _ g => g) (fun _ => 1) (fun _ => 3) (fun _ => 4))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 2 * (7 : ℝ≥0)⁻¹) :=
  ⟨succWithin_sdss1CompleteFailGame (q := z7) _ _ _ _ _ _,
   succWithin_sdss2CompleteFailGame (q := z7) _ _ _ _ _ (fun _ _ => one_ne_zero) _⟩

/-- Conditional `DL -> SDSS1`/`SDSS2` two-fork step helpers instantiated with `xB = 3`. -/
theorem test_signcryption_fork_steps_z7
    (ForkWithin : ℕ → Unit →
      (∀ n, ZMod (z7 n) → PMF (ZMod (z7 n) × ZMod (z7 n) × ZMod (z7 n) × ZMod (z7 n))) →
      Prop)
    (DLWithin : ℕ → Unit → (∀ n, ZMod (z7 n) → PMF (ZMod (z7 n))) → Prop)
    (ε : ℕ → Unit → ℝ≥0)
    (hdl : Game.SuccWithin (sdssDlGame (q := z7) (fun _ => (1 : ZMod 7))) DLWithin ε)
    (h1 : ∀ n r A, ForkWithin n r A → DLWithin n r (sdss1ExtractDLAdversary A))
    (h2 : ∀ n r A, ForkWithin n r A → DLWithin n r (sdss2ExtractDLAdversary A)) :
    Game.SuccWithin (sdss1ForkGame (q := z7) (fun _ => (1 : ZMod 7)) (fun _ => 3))
        ForkWithin ε ∧
      Game.SuccWithin (sdss2ForkGame (q := z7) (fun _ => (1 : ZMod 7)) (fun _ => 3))
        ForkWithin ε :=
  have h3 : (3 : ZMod 7) ≠ 0 := by decide
  ⟨sdss1Fork_succWithin_of_reduction_le (q := z7) (fun _ => 1) (fun _ => 3)
      (fun _ => h3) ForkWithin DLWithin ε h1 hdl,
   sdss2Fork_succWithin_of_reduction_le (q := z7) (fun _ => 1) (fun _ => 3)
      (fun _ => h3) ForkWithin DLWithin ε h2 hdl⟩

/-- Test-local broken-parameter sanity check: when `xB = 0`, `recoverKey1` collapses to `0` on
all `(r, s)`, so a trivial two-fork adversary wins `sdss1ForkGame` with probability `1`. -/
theorem test_sdss1Fork_zero_xB_breaks (n : ℕ) :
    let A : ∀ k, ZMod (z7 k) → PMF (ZMod (z7 k) × ZMod (z7 k) × ZMod (z7 k) × ZMod (z7 k)) :=
      fun _ _ => PMF.pure (0, 0, 0, 1)
    Game.succProbability (sdss1ForkGame (q := z7) (fun _ => (1 : ZMod 7)) (fun _ => 0) A n) =
      1 := by
  intro A
  have h1 (x : ZMod 7) :
      recoverKey1 (q := 7) (1 : ZMod 7) (x • 1) 0 0 0 =
        recoverKey1 (q := 7) (1 : ZMod 7) (x • 1) 0 0 1 ∧ (0 : ZMod 7) ≠ 1 := by
    simp only [recoverKey1, zero_smul, add_zero, ne_eq]
    exact ⟨rfl, by decide⟩
  have heq : sdss1ForkGame (q := z7) (fun _ => (1 : ZMod 7)) (fun _ => 0) A n =
      PMF.pure true := by
    ext b
    simp only [sdss1ForkGame, A, PMF.pure_map, eq_true (h1 _), decide_true, PMF.bind_const,
      PMF.pure_apply]
  simp [Game.succProbability, heq]

end SigncryptionTests

section VESTests

/-- Non-degenerate `VES` pairing parameters over `ZMod 7`. -/
@[expose] def vesParamsZ7 : ∀ n, Params (ZMod (z7 n)) (ZMod (z7 n)) (ZMod (z7 n)) (z7 n) :=
  fun _ =>
    { g₁ := 1
      g₂ := 1
      pair := LinearMap.mul (ZMod 7) (ZMod 7) }

/-- Exact `0`-error rerandomization hiding, tight `7⁻¹` key-guessing bound/witness, and
conditional `BLS -> VES` step helper over `ZMod 7`. -/
theorem test_ves_z7 (n : ℕ) :
    Game.IndistinguishableWithin
        (vesReRandGame vesParamsZ7 (fun _ => (2 : ZMod 7) • (vesParamsZ7 0).g₁)
          (fun k => (vesParamsZ7 k).createVES 3 ((2 : ZMod 7) • (vesParamsZ7 k).g₁) 4 5))
        (vesCreateVESGame vesParamsZ7 (fun _ => 3) (fun _ => (2 : ZMod 7) • (vesParamsZ7 0).g₁)
          (fun _ => 4))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin (vesKeyGuessGame vesParamsZ7 (fun _ => 2) (fun _ => 4))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (7 : ℝ≥0)⁻¹) ∧
      Game.succProbability
        (vesKeyGuessGame vesParamsZ7 (fun _ => 2) (fun _ => 4) vesZeroAdversary n) =
        (7 : ℝ≥0)⁻¹ := by
  have hver : ∀ k, (vesParamsZ7 k).verifyVES ((3 : ZMod 7) • (vesParamsZ7 k).g₂)
      ((2 : ZMod 7) • (vesParamsZ7 k).g₂) 4
      ((vesParamsZ7 k).createVES 3 ((2 : ZMod 7) • (vesParamsZ7 k).g₁) 4 5) := fun k =>
    (vesParamsZ7 k).verifyVES_createVES ((vesParamsZ7 k).adjudicatorKeyValid_of_sk 2)
  have hnd : ∀ k, (vesParamsZ7 k).LeftNondegenerate := fun _ x hx => by
    simpa [vesParamsZ7] using hx
  have h4 : ((LinearMap.mul (ZMod 7) (ZMod 7)) 4) 1 ≠ 0 := by decide
  have hh : ∀ k, (vesParamsZ7 k).pair 4 (vesParamsZ7 k).g₂ ≠ 0 := fun _ => h4
  refine ⟨?_, ?_, ?_⟩
  · simpa [vesParamsZ7] using vesReRand_indistinguishableWithin vesParamsZ7
      (fun _ => ZMod.card 7) (fun _ => one_ne_zero) hnd (fun _ => 3) (fun _ => 2) (fun _ => 4)
      (fun k => (vesParamsZ7 k).createVES 3 ((2 : ZMod 7) • (vesParamsZ7 k).g₁) 4 5) hver _
  · exact succWithin_vesKeyGuessGame vesParamsZ7 _ _ hh _
  · exact succProbability_vesKeyGuessGame_zero_eq vesParamsZ7 _ _ hh n

/-- Conditional `BLS -> VES` reduction step helper instantiated on `ZMod 7`. -/
theorem test_vesUnforge_step_z7
    (Within : ℕ → Unit → (∀ n, PMF (VES (ZMod (z7 n)))) → Prop)
    (BLSWithin : ℕ → Unit → (∀ n, PMF (ZMod (z7 n))) → Prop)
    (ε : ℕ → Unit → ℝ≥0)
    (hbls : Game.SuccWithin (blsForgeGame vesParamsZ7 (fun _ => 3) (fun _ => 4)) BLSWithin ε)
    (hstep : ∀ n r A, Within n r A →
      BLSWithin n r (vesAdjudicateAdversary (q := z7) (G₁ := fun _ => ZMod 7)
        (fun _ => (2 : ZMod 7)) A)) :
    Game.SuccWithin (vesUnforgeGame vesParamsZ7 (fun _ => 3) (fun _ => 2) (fun _ => 4))
      Within ε :=
  vesUnforge_succWithin_of_reduction_le vesParamsZ7 (fun _ => 3) (fun _ => 2) (fun _ => 4)
    Within BLSWithin ε hstep hbls

/-- Bilinear pairing over `ZMod 7 × ZMod 7` projecting onto the first coordinate. -/
@[expose] def vesPairProd :
    ZMod 7 × ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7 where
  toFun a := a.1 • LinearMap.id
  map_add' a b := by
    ext
    simp [add_smul]
  map_smul' c a := by
    ext
    simp [mul_smul]

/-- Non-cyclic `VES` pairing parameters over `G₁ = ZMod 7 × ZMod 7` with `g₁ = (1, 0)`. -/
@[expose] def vesParamsProd :
    ∀ n, Params (ZMod (z7 n) × ZMod (z7 n)) (ZMod (z7 n)) (ZMod (z7 n)) (z7 n) :=
  fun _ =>
    { g₁ := (1, 0)
      g₂ := 1
      pair := vesPairProd }

/-- When `ves.mu = (0, 1) ∉ ⟨(1, 0)⟩`, `vesSubgroupDistinguisher` breaks rerandomization hiding
with exact advantage `1`. -/
theorem test_ves_non_subgroup_advantage_one (n : ℕ) :
    let ves : ∀ k, VES (ZMod (z7 k) × ZMod (z7 k)) := fun _ => ⟨(0, 0), (0, 1)⟩
    Game.advantage (vesReRandGame vesParamsProd (fun _ => (1, 0)) ves
        (vesSubgroupDistinguisher vesParamsProd) n)
      (vesCreateVESGame vesParamsProd (fun _ => 3) (fun _ => (1, 0)) (fun _ => (1, 0))
        (vesSubgroupDistinguisher vesParamsProd) n) = 1 ∧
      ¬ Game.IndistinguishableWithin
          (vesReRandGame vesParamsProd (fun _ => (1, 0)) ves)
          (vesCreateVESGame vesParamsProd (fun _ => 3) (fun _ => (1, 0)) (fun _ => (1, 0)))
          (fun (_ : ℕ) (_ : Unit) D => D = vesSubgroupDistinguisher vesParamsProd)
          (fun _ _ => ((2 : ℝ≥0)⁻¹)) := by
  intro ves
  have hnot : ∀ r : ZMod 7, (ves n).mu ≠ r • (vesParamsProd n).g₁ := by
    intro r h
    have h2 : (1 : ZMod 7) = 0 := by simpa [ves, vesParamsProd] using congrArg Prod.snd h
    exact (by decide : (1 : ZMod 7) ≠ 0) h2
  refine ⟨advantage_vesReRand_subgroup_eq_one vesParamsProd
      (fun _ => 3) (fun _ => (1, 0)) (fun _ => (1, 0)) ves n hnot, ?_⟩
  exact not_vesReRand_indistinguishableWithin_of_not_smul vesParamsProd
    (fun _ => 3) (fun _ => (1, 0)) (fun _ => (1, 0)) ves _ (fun _ _ => ((2 : ℝ≥0)⁻¹)) n () rfl
    hnot (by norm_num)

/-- Test-local broken-parameter sanity check: when `h = 0`, `vesZeroAdversary` succeeds in
`vesKeyGuessGame` for every `skS` with probability `1`. -/
theorem test_vesKeyGuess_zero_h_breaks (n : ℕ) :
    Game.succProbability
      (vesKeyGuessGame vesParamsZ7 (fun _ => 2) (fun _ => 0) vesZeroAdversary n) = 1 := by
  have hmap (f : VES (ZMod 7) → Bool) :
      (vesZeroAdversary (G₁ := fun _ => ZMod 7) n).map f = PMF.pure (f ⟨0, 0⟩) := by
    ext x
    simp [vesZeroAdversary]
  have htrue (skS : ZMod 7) :
      (vesParamsZ7 n).verifyVES (skS • (vesParamsZ7 n).g₂) (2 : ZMod 7) 0 ⟨0, 0⟩ = True := by
    simp [vesParamsZ7, Params.verifyVES]
  have heq : vesKeyGuessGame vesParamsZ7 (fun _ => 2) (fun _ => 0) vesZeroAdversary n =
      PMF.pure true := by
    dsimp only [vesKeyGuessGame]
    simp_rw [hmap, htrue, decide_true]
    exact PMF.bind_const _ _
  simp [Game.succProbability, heq]

end VESTests

end

end CslibFrontierTests.Crypto.ConcretePreSigncryptionVes
