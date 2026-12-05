/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.CamenischLysyanskayaSig.Concrete
public import CslibFrontier.Crypto.Protocols.DesignatedVerifierSig.Concrete
public import CslibFrontier.Crypto.Protocols.UndeniableSig.Concrete

/-!
# Game-level tests and sanity refutations for advanced signature schemes

Checked `ZMod 7` instantiations and broken-oracle / boundary sanity refutations for:
* `Cslib.Crypto.Protocols.DesignatedVerifierSig.Concrete`
* `Cslib.Crypto.Protocols.UndeniableSig.Concrete`
* `Cslib.Crypto.CamenischLysyanskayaSig.Concrete`
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteAdvancedSigs

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.DesignatedVerifierSig
open Cslib.Crypto.Protocols.UndeniableSig
open Cslib.Crypto.CamenischLysyanskayaSig
open scoped ENNReal NNReal

scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Designated-verifier signatures over `ZMod 7` -/

/-- Test challenge hash over `ZMod 7` returning `3` on `true` and `1` on `false`. -/
def dvsH (_ _ _ _ : ZMod 7) (m : Bool) : ZMod 7 :=
  if m then 3 else 1

/-- Unconditional `0`-error adaptive game-level non-transferability over `ZMod 7`. -/
theorem dvs_zmod7_oracle_nonTransferable :
    Game.IndistinguishableWithin
      (dvsOracleRealGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)) (fun _ => dvsH)
        (fun _ => 2) (fun _ => 5))
      (dvsOracleSimGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)) (fun _ => dvsH)
        (fun _ => 2) (fun _ => 5))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  dvsOracle_indistinguishableWithin _ _ _ _ _

/-- Perturbed DVS signing oracle shifting `(c₁, s₁) ↦ (c₁ + 1, s₁ + skS)` on every query. -/
@[expose] noncomputable def dvsInvalidOracleGame
    (A : ∀ _ : ℕ, ProbOracleComp (fun _ : Bool => DVSSig 7) Bool) (n : ℕ) : Game :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun m =>
      (PMF.uniformOfFintype (Rand 7)).map fun rand =>
        let sig :=
          Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2 (5 • (1 : ZMod 7)) m rand
        ⟨sig.c₁ + 1, sig.s₁ + 2, sig.c₂, sig.s₂⟩)
    (A n)

/-- Explicit one-query DVS verification distinguisher on `m₀ = true`. -/
@[expose] noncomputable def dvsVerifyDistinguisher
    (_ : ℕ) : ProbOracleComp (fun _ : Bool => DVSSig 7) Bool := do
  let sig ← ProbOracleComp.query true
  pure (decide (verify (1 : ZMod 7) dvsH (2 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) true sig))

private theorem not_verify_shift_c1 (rand : Rand 7) :
    ¬ verify (1 : ZMod 7) dvsH (2 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) true
      ⟨(Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2
          (5 • (1 : ZMod 7)) true rand).c₁ + 1,
        (Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2
          (5 • (1 : ZMod 7)) true rand).s₁ + 2,
        (Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2
          (5 • (1 : ZMod 7)) true rand).c₂,
        (Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2
          (5 • (1 : ZMod 7)) true rand).s₂⟩ := by
  intro hv
  let sig :=
    Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2 (5 • (1 : ZMod 7)) true rand
  have hcomplete := verify_sign (1 : ZMod 7) dvsH 2 (5 • (1 : ZMod 7)) true rand
  have hcomm :
      commitOfSig (1 : ZMod 7) (2 • (1 : ZMod 7)) (5 • (1 : ZMod 7))
        ⟨sig.c₁ + 1, sig.s₁ + 2, sig.c₂, sig.s₂⟩ =
        commitOfSig (1 : ZMod 7) (2 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) sig := by
    ext
    · dsimp only [commitOfSig]
      simp only [smul_eq_mul]
      ring
    · rfl
  rw [verify, hcomm] at hv
  rw [verify] at hcomplete
  have hadd : (sig.c₁ + 1) + sig.c₂ = (sig.c₁ + sig.c₂) + 1 := by ring
  rw [hadd, hcomplete] at hv
  have h1 : (1 : ZMod 7) ≠ 0 := by decide
  exact h1 (add_left_cancel (hv.trans (add_zero _).symm))

private theorem succProbability_dvsOracleReal_eq_one (n : ℕ) :
    Game.succProbability
      (dvsOracleRealGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)) (fun _ => dvsH)
        (fun _ => 2) (fun _ => 5) dvsVerifyDistinguisher n) = 1 := by
  have htrue :
      dvsOracleRealGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)) (fun _ => dvsH)
        (fun _ => 2) (fun _ => 5) dvsVerifyDistinguisher n true = 1 := by
    let μ := signDist (1 : ZMod 7) dvsH 2 (5 • (1 : ZMod 7)) true
    let f : DVSSig 7 → ℝ≥0∞ := fun sig =>
      if true = decide (verify (1 : ZMod 7) dvsH (2 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) true sig)
      then μ sig else 0
    have htsum :
        dvsOracleRealGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)) (fun _ => dvsH)
          (fun _ => 2) (fun _ => 5) dvsVerifyDistinguisher n true = ∑' sig, f sig := by
      simp [dvsOracleRealGame, dvsVerifyDistinguisher, ProbOracleComp.query, μ, f]
    have hcard : Fintype.card (Rand 7) = 7 ^ 3 := by
      let e : Rand 7 ≃ ZMod 7 × ZMod 7 × ZMod 7 :=
        ⟨fun r => (r.r, r.cSim, r.sSim), fun p => ⟨p.1, p.2.1, p.2.2⟩,
          fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, ZMod.card]
      ring
    have hq3 : ((7 : ℝ≥0∞) ^ 3) ≠ 0 := by norm_num
    have hsum :
        (Finset.univ.image
          (Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2
            (5 • (1 : ZMod 7)) true)).sum f = 1 := by
      rw [Finset.sum_image (fun r₁ _ r₂ _ h => sign_injective _ _ _ _ _ h)]
      have hterm : ∀ rand : Rand 7,
          f (Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2
            (5 • (1 : ZMod 7)) true rand) = ((7 : ℝ≥0∞) ^ 3)⁻¹ := by
        intro rand
        dsimp only [f]
        split_ifs with h
        · exact signDist_apply_sign (1 : ZMod 7) dvsH 2 (5 • (1 : ZMod 7)) true rand
        · have hv := verify_sign (1 : ZMod 7) dvsH 2 (5 • (1 : ZMod 7)) true rand
          exact absurd (by simpa [smul_eq_mul, mul_one] using hv) h
      rw [Finset.sum_congr rfl fun r _ => hterm r]
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow]
      exact ENNReal.mul_inv_cancel hq3 (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
    have hle : ∑' sig, f sig ≤ 1 := by
      have hpt : ∀ sig, f sig ≤ μ sig := fun sig => by dsimp only [f]; split_ifs <;> simp
      exact (tsum_le_tsum hpt).trans_eq μ.tsum_coe
    rw [htsum]
    exact le_antisymm hle (hsum ▸ sum_le_tsum _)
  simp [Game.succProbability, htrue]

private theorem succProbability_dvsInvalidOracle_eq_zero (n : ℕ) :
    Game.succProbability (dvsInvalidOracleGame dvsVerifyDistinguisher n) = 0 := by
  have hmap : dvsInvalidOracleGame dvsVerifyDistinguisher n = PMF.pure false := by
    rw [dvsInvalidOracleGame, dvsVerifyDistinguisher, ProbOracleComp.query,
      OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler_inr]
    simp only [OracleComp.interpret_pure]
    change (PMF.map _ (PMF.uniformOfFintype (Rand 7))).bind
      (fun a => PMF.pure (decide (verify (1 : ZMod 7) dvsH (2 • (1 : ZMod 7)) (5 • (1 : ZMod 7))
        true a))) = PMF.pure false
    rw [PMF.bind_map]
    simp only [Function.comp_def]
    have hbind : (fun rand : Rand 7 =>
        PMF.pure (decide (verify (1 : ZMod 7) dvsH (2 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) true
          ⟨(Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2
              (5 • (1 : ZMod 7)) true rand).c₁ + 1,
            (Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2
              (5 • (1 : ZMod 7)) true rand).s₁ + 2,
            (Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2
              (5 • (1 : ZMod 7)) true rand).c₂,
            (Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2
              (5 • (1 : ZMod 7)) true rand).s₂⟩))) =
        fun _ => PMF.pure false :=
      funext fun rand =>
        congrArg PMF.pure <| decide_eq_false_iff_not.mpr <| by
          simpa [smul_eq_mul, mul_one] using not_verify_shift_c1 rand
    rw [hbind, PMF.bind_const]
  simp [Game.succProbability, hmap]

/-- Sanity refutation: `dvsVerifyDistinguisher` separates `dvsOracleRealGame` from the broken
`(c₁ + 1, s₁ + skS)` oracle `dvsInvalidOracleGame` with exact advantage `1`. -/
theorem dvs_zmod7_invalid_refutation :
    ¬ Game.IndistinguishableWithin
      (dvsOracleRealGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)) (fun _ => dvsH)
        (fun _ => 2) (fun _ => 5))
      dvsInvalidOracleGame
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro hind
  have hadv :
      Game.advantage
        (dvsOracleRealGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)) (fun _ => dvsH)
          (fun _ => 2) (fun _ => 5) dvsVerifyDistinguisher 0)
        (dvsInvalidOracleGame dvsVerifyDistinguisher 0) = 1 := by
    rw [Game.advantage, succProbability_dvsOracleReal_eq_one 0,
      succProbability_dvsInvalidOracle_eq_zero 0]
    simp
  exact (by norm_num : (1 / 2 : ℝ≥0) < 1).not_ge (hadv ▸ hind 0 () dvsVerifyDistinguisher trivial)

/-! ### 2. Undeniable signatures over `ZMod 7` -/

/-- One-round confirmation soundness over `ZMod 7` against forgery `4 ≠ sign 2 3 = 6`. -/
theorem undeniable_zmod7_cheat_sound :
    Game.SuccWithin
      (undeniableCheatGame (q := fun _ => 7) (fun _ => (1 : ZMod 7))
        (fun _ => 3) (fun _ => 2) (fun _ => 4))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (7 : ℝ≥0)⁻¹) :=
  undeniableCheat_succWithin (q := fun _ => 7) (fun _ => (1 : ZMod 7))
    (fun _ => 3) (fun _ => 2) (fun _ => 4) (by intro _; decide) _

/-- `3`-round parallel confirmation soundness `(1 / 7) ^ 3` over `ZMod 7` against arbitrary
cheating prover strategies. -/
theorem undeniable_zmod7_parallel_3 :
    Game.SuccWithin
      (undeniableParallelCheatGame (q := fun _ => 7) (fun _ => (1 : ZMod 7))
        (fun _ => 3) (fun _ => 2) (fun _ => 4) (fun _ => 3))
      (fun _ (_ : Unit) _ => True) (fun _ _ => ((7 : ℝ≥0)⁻¹) ^ 3) :=
  undeniableParallelCheat_succWithin (q := fun _ => 7) (fun _ => (1 : ZMod 7))
    (fun _ => 3) (fun _ => 2) (fun _ => 4) (fun _ => 3) (by intro _; decide) _

/-- Exact `3`-round forgery probability `343⁻¹` achieved by honest `sign` over `ZMod 7`. -/
theorem undeniable_zmod7_parallel_3_honest_exact :
    Game.succProbability (undeniableParallelCheatGame (q := fun _ => 7) (fun _ => (1 : ZMod 7))
      (fun _ => 3) (fun _ => 2) (fun _ => 4) (fun _ => 3)
      (fun _ cs i => sign (2 : ZMod 7) (cs i)) 0) = ((7 : ℝ≥0)⁻¹) ^ 3 :=
  undeniableParallelCheat_succProbability_honest (q := fun _ => 7) (fun _ => (1 : ZMod 7))
    (fun _ => 3) (fun _ => 2) (fun _ => 4) (fun _ => 3) (by decide)

/-- Non-vacuity boundary refutation: honest signature `sign 2 3 = 6` passes with probability `1`. -/
theorem undeniable_zmod7_honest_refutation :
    ¬ Game.SuccWithin
      (undeniableCheatGame (q := fun _ => 7) (fun _ => (1 : ZMod 7))
        (fun _ => 3) (fun _ => 2) (fun _ => sign (2 : ZMod 7) ((3 : ZMod 7) • (1 : ZMod 7))))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_undeniableCheat_succWithin_honest (q := fun _ => 7) (fun _ => (1 : ZMod 7))
    (fun _ => 3) (fun _ => 2) (fun _ (_ : Unit) _ => True) () 0 trivial
    (ε := fun _ _ => (1 / 2 : ℝ≥0)) (by norm_num)

/-- Exact `0`-error adaptive game-level challenge hiding over `ZMod 7`. -/
theorem undeniable_zmod7_challenge_hiding :
    Game.IndistinguishableWithin
      (undeniableChallengeRealGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)) (fun _ => 3))
      (undeniableChallengeSimGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  undeniableChallenge_indistinguishableWithin (q := fun _ => 7) (fun _ => (1 : ZMod 7))
    (fun _ => 3) _

/-- Sanity refutation: omitting blinding randomness `b` gives advantage `1`. -/
theorem undeniable_zmod7_unblinded_refutation :
    ¬ Game.IndistinguishableWithin
      (fun (D : ∀ _ : ℕ, ZMod 7 → Game) k =>
        (PMF.pure (challenge (q := 7) (1 : ZMod 7) ((3 : ZMod 7) • 1) 1 0)).bind (D k))
      (fun D k => (PMF.pure ((0 : ZMod 7) • (1 : ZMod 7))).bind (D k))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro hind
  let D : ∀ _ : ℕ, ZMod 7 → Game := fun _ x => PMF.pure (decide (x = (3 : ZMod 7) • (1 : ZMod 7)))
  have hs1 :
      Game.succProbability
        ((PMF.pure (challenge (q := 7) (1 : ZMod 7) ((3 : ZMod 7) • 1) 1 0)).bind (D 0)) = 1 := by
    have h13 : challenge (q := 7) (1 : ZMod 7) ((3 : ZMod 7) • 1) 1 0 =
        (3 : ZMod 7) • (1 : ZMod 7) := by
      simp [challenge]
    rw [h13]
    simp [D, Game.succProbability]
  have hs0 : Game.succProbability ((PMF.pure ((0 : ZMod 7) • (1 : ZMod 7))).bind (D 0)) = 0 := by
    have h03 : (0 : ZMod 7) ≠ 3 := by decide
    simp [D, Game.succProbability, h03]
  have hadv :
      Game.advantage
        ((PMF.pure (challenge (q := 7) (1 : ZMod 7) ((3 : ZMod 7) • 1) 1 0)).bind (D 0))
        ((PMF.pure ((0 : ZMod 7) • (1 : ZMod 7))).bind (D 0)) = 1 := by
    rw [Game.advantage, hs1, hs0]; simp
  exact (by norm_num : (1 / 2 : ℝ≥0) < 1).not_ge (hadv ▸ hind 0 () D trivial)

/-! ### 3. Camenisch–Lysyanskaya Scheme A over `ZMod 7` -/

/-- Toy pairing parameters over `ZMod 7` for Camenisch–Lysyanskaya Scheme A tests. -/
def clParams7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) where
  g₁ := 1
  g₂ := 1
  pair := LinearMap.mul (ZMod 7) (ZMod 7)

/-- Nondegeneracy of `clParams7.pair` at `g₂ = 1`. -/
theorem clParams7_nondeg (u : ZMod 7) (hu : clParams7.pair u clParams7.g₂ = 0) :
    u = 0 := by
  simpa [clParams7] using hu

/-- Generation of `ZMod 7` by `clParams7.g₁ = 1`. -/
theorem clParams7_gen (u : ZMod 7) : ∃ k : ZMod 7, u = k • clParams7.g₁ :=
  ⟨u, by simp [clParams7]⟩

/-- Toy secret key `(2, 5)` over `ZMod 7`. -/
def clSk7 : SecretKey 7 := ⟨2, 5⟩

/-- Adaptive `0`-error game-level re-randomization unlinkability over `ZMod 7`. -/
theorem cl_zmod7_oracle_unlinkable :
    Game.IndistinguishableWithin
      (clRerandOracleGame (q := fun _ => 7) (fun _ => clParams7) (fun _ => clSk7) false)
      (clRerandOracleGame (q := fun _ => 7) (fun _ => clParams7) (fun _ => clSk7) true)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  clRerandOracle_indistinguishableWithin (fun _ => clParams7) (fun _ => clParams7_nondeg)
    (fun _ => clParams7_gen) (fun _ => clSk7) _

/-- Single-signature re-randomization test game over `ZMod 7` for distinct-message refutation. -/
@[expose] noncomputable def clSingleGame (σ : Sig (ZMod 7)) (D : ∀ _ : ℕ, Sig (ZMod 7) → Game)
    (n : ℕ) : Game :=
  (rerandDist 7 σ).bind (D n)

/-- Verification distinguisher checking validity on message `3 : ZMod 7`. -/
@[expose] noncomputable def clVerifyDistinguisher (_ : ℕ) (σ : Sig (ZMod 7)) : Game :=
  PMF.pure (decide (clParams7.Verify (clParams7.publicKey clSk7) 3 σ))

private theorem verify_rerand_false_of_ne {m₂ : ZMod 7} (hne : (3 : ZMod 7) ≠ m₂)
    {σ₂ : Sig (ZMod 7)} (hσ₂ : clParams7.Verify (clParams7.publicKey clSk7) m₂ σ₂)
    {t : (ZMod 7)ˣ} :
    ¬ clParams7.Verify (clParams7.publicKey clSk7) 3 (rerand (t : ZMod 7) σ₂) := by
  intro hv1
  have hv2 : clParams7.Verify (clParams7.publicKey clSk7) 3 σ₂ :=
    (clParams7.verify_rerand_iff t.ne_zero (clParams7.publicKey clSk7) 3 σ₂).mp hv1
  obtain ⟨_, hsign⟩ := (clParams7.verify_iff_eq_sign clParams7_nondeg clSk7 m₂ σ₂).mp hσ₂
  rw [hsign] at hv2
  exact hne (clParams7.eq_of_verify_sign clParams7_nondeg (by decide) (by decide) hv2)

/-- Distinct-message sanity refutation: re-randomized signatures on messages `3 ≠ 4` are
distinguished with exact advantage `1`, refuting any bound `< 1`. -/
theorem cl_zmod7_distinct_msg_refutation :
    ¬ Game.IndistinguishableWithin
      (clSingleGame (sign clSk7 3 (2 : ZMod 7)))
      (clSingleGame (sign clSk7 4 (5 : ZMod 7)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro hind
  have hσ₁ : clParams7.Verify (clParams7.publicKey clSk7) 3 (sign clSk7 3 (2 : ZMod 7)) :=
    clParams7.verify_sign clSk7 3 (by decide)
  have hσ₂ : clParams7.Verify (clParams7.publicKey clSk7) 4 (sign clSk7 4 (5 : ZMod 7)) :=
    clParams7.verify_sign clSk7 4 (by decide)
  have hs1 :
      Game.succProbability (clSingleGame (sign clSk7 3 (2 : ZMod 7)) clVerifyDistinguisher 0) =
        1 := by
    have hpure : clSingleGame (sign clSk7 3 (2 : ZMod 7)) clVerifyDistinguisher 0 =
        PMF.pure true := by
      rw [clSingleGame, rerandDist, PMF.bind_map]
      simp only [Function.comp_def, clVerifyDistinguisher]
      have hbind : (fun t : (ZMod 7)ˣ =>
          PMF.pure (decide (clParams7.Verify (clParams7.publicKey clSk7) 3
            (rerand (t : ZMod 7) (sign clSk7 3 (2 : ZMod 7)))))) = fun _ => PMF.pure true :=
        funext fun t => by simp [((clParams7.verify_rerand_iff t.ne_zero _ _ _).mpr hσ₁)]
      rw [hbind, PMF.bind_const]
    simp [Game.succProbability, hpure]
  have hs2 :
      Game.succProbability (clSingleGame (sign clSk7 4 (5 : ZMod 7)) clVerifyDistinguisher 0) =
        0 := by
    have hpure : clSingleGame (sign clSk7 4 (5 : ZMod 7)) clVerifyDistinguisher 0 =
        PMF.pure false := by
      rw [clSingleGame, rerandDist, PMF.bind_map]
      simp only [Function.comp_def, clVerifyDistinguisher]
      have hbind : (fun t : (ZMod 7)ˣ =>
          PMF.pure (decide (clParams7.Verify (clParams7.publicKey clSk7) 3
            (rerand (t : ZMod 7) (sign clSk7 4 (5 : ZMod 7)))))) = fun _ => PMF.pure false :=
        funext fun t => by simp [verify_rerand_false_of_ne (by decide) hσ₂ (t := t)]
      rw [hbind, PMF.bind_const]
    simp [Game.succProbability, hpure]
  have hadv :
      Game.advantage
        (clSingleGame (sign clSk7 3 (2 : ZMod 7)) clVerifyDistinguisher 0)
        (clSingleGame (sign clSk7 4 (5 : ZMod 7)) clVerifyDistinguisher 0) = 1 := by
    rw [Game.advantage, hs1, hs2]; simp
  exact (by norm_num : (1 / 2 : ℝ≥0) < 1).not_ge (hadv ▸ hind 0 () clVerifyDistinguisher trivial)

end CslibFrontierTests.Crypto.ConcreteAdvancedSigs
