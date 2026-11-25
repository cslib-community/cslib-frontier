/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Protocols.MPC.Sacrifice

/-!
# Concrete Tests for Beaver Multiplication Triple Sacrificing

Non-vacuous concrete evaluations and `m`-party instantiations over `ZMod 7` and `ZMod 17`
exercising `CslibFrontier.Crypto.Protocols.MPC.Sacrifice`:

1. **Honest completeness (`ZMod 7` and `ZMod 17`):** valid candidate and sacrificed triples pass
   for every challenge `t` and accept with probability `1`.
2. **Exact soundness against valid and invalid sacrificed triples (`ZMod 7` and `ZMod 17`,
   `k = 1` and `k = 2`):** a corrupted triple `a * b ≠ c` passes with exact probability `1 / 7`
   (and `1 / 17` over `ZMod 17`) regardless of whether the auxiliary triple `(f, g, h)` is valid
   (`h = f * g`) or itself corrupted (`h ≠ f * g`), and `k = 2` parallel sacrifices yield exact
   probability `1 / 49`.
3. **`3`-party `Beaver.TripleShare` & `SPDZ.AuthShare` lifting (`ZMod 7` and `ZMod 17`):**
   local additive reconstruction of `ρ`, `σ`, `τ`, agreement between `authSacrificeTau` and
   `localSacrificeTau`, and `SPDZ.AuthShare.Valid` preservation under global MAC key `alpha`.
4. **Information-theoretic transcript privacy (`ZMod 7` and `ZMod 17`):** exact equality of the
   sacrificing transcript distribution with the input-independent simulator
   `sacrificeTranscriptSim`.
-/

namespace CslibFrontierTests.Crypto.MPCSacrifice

open Cslib Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Beaver
open Cslib.Crypto.Protocols.MPC.SPDZ Cslib.Crypto.Protocols.MPC.Sacrifice
open scoped ENNReal NNReal

instance : Fact (Nat.Prime 7) := ⟨by decide⟩
instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-! ### 1. Honest completeness over `ZMod 7` and `ZMod 17` -/

/-- Valid triple `(3, 5, 1)` (`3 * 5 = 15 ≡ 1 (mod 7)`) sacrificed against `(2, 4, 1)`
(`2 * 4 = 8 ≡ 1 (mod 7)`) vanishes for every `t : ZMod 7` and accepts with probability `1`. -/
example :
    (∀ t : ZMod 7, tau t 3 5 1 2 4 1 = 0) ∧
      (ProbComp.eval (sacrificeCheckGame 7 3 5 1 2 4 1)) true = 1 ∧
      Pr[sacrificeCheckGame 7 3 5 1 2 4 1] = 1 :=
  ⟨fun t => sacrificeTau_eq_zero_of_valid (by decide) (by decide) t,
   eval_sacrificeCheckGame_true_of_valid (by decide) (by decide),
   probability_sacrificeCheckGame_of_valid (by decide) (by decide)⟩

/-- Valid triple `(6, 11, 15)` (`6 * 11 = 66 ≡ 15 (mod 17)`) sacrificed against `(4, 9, 2)`
(`4 * 9 = 36 ≡ 2 (mod 17)`) accepts with probability `1`. -/
example :
    (ProbComp.eval (sacrificeCheckGame 17 6 11 15 4 9 2)) true = 1 :=
  eval_sacrificeCheckGame_true_of_valid (by decide) (by decide)

/-! ### 2. Exact soundness (`1 / 7`, `1 / 17`, `1 / 49`) for corrupted triples -/

/-- Corrupted triple `(3, 5, 2)` (`3 * 5 = 1 ≠ 2 (mod 7)`) tested against a VALID sacrificed triple
`(2, 4, 1)` (`2 * 4 = 1 (mod 7)`): unique bad challenge `t = 0`, exact probability `1 / 7`. -/
example :
    (Finset.univ.filter fun t : ZMod 7 => tau t 3 5 2 2 4 1 = 0) = {0} ∧
      (ProbComp.eval (sacrificeCheckGame 7 3 5 2 2 4 1)) true = (7 : ℝ≥0∞)⁻¹ ∧
      Pr[sacrificeCheckGame 7 3 5 2 2 4 1] = 1 / 7 :=
  ⟨by decide,
   eval_sacrificeCheckGame_true_eq_inv_of_invalid (by decide) 2 4 1,
   probability_sacrificeCheckGame_of_invalid (by decide) 2 4 1⟩

/-- Same corrupted triple `(3, 5, 2)` tested against an INVALID sacrificed triple `(2, 4, 4)`
(`2 * 4 = 1 ≠ 4 (mod 7)`): unique bad challenge `t = (4 - 1) * (2 - 1)⁻¹ = 3`, still exact
probability `1 / 7`! -/
example :
    (Finset.univ.filter fun t : ZMod 7 => tau t 3 5 2 2 4 4 = 0) = {3} ∧
      (ProbComp.eval (sacrificeCheckGame 7 3 5 2 2 4 4)) true = (7 : ℝ≥0∞)⁻¹ :=
  ⟨by decide,
   eval_sacrificeCheckGame_true_eq_inv_of_invalid (by decide) 2 4 4⟩

/-- Over `ZMod 17`, corrupted triple `(6, 11, 16)` (`6 * 11 = 15 ≠ 16 (mod 17)`) against
adversarial triple `(4, 9, 5)` passes with exact probability `1 / 17`. -/
example :
    (ProbComp.eval (sacrificeCheckGame 17 6 11 16 4 9 5)) true = (17 : ℝ≥0∞)⁻¹ :=
  eval_sacrificeCheckGame_true_eq_inv_of_invalid (by decide) 4 9 5

/-- `k = 2` parallel sacrifices over `ZMod 7` amplify soundness on corrupted triple `(3, 5, 2)`
to exact probability `(7⁻¹) ^ 2 = 1 / 49`, with a unique accepting challenge pair `(0, 3)`. -/
example :
    let f : Fin 2 → ZMod 7 := ![2, 2]
    let g : Fin 2 → ZMod 7 := ![4, 4]
    let h : Fin 2 → ZMod 7 := ![1, 4]
    (Finset.univ.filter fun t : Fin 2 → ZMod 7 =>
      ∀ j : Fin 2, tau (t j) 3 5 2 (f j) (g j) (h j) = 0).card = 1 ∧
    (ProbComp.eval (sacrificeBatchCheckGame 7 2 3 5 2 f g h)) true = ((7 : ℝ≥0∞)⁻¹) ^ 2 ∧
    Pr[sacrificeBatchCheckGame 7 2 3 5 2 f g h] = (1 / 7 : ℝ) ^ 2 :=
  ⟨by decide,
   eval_sacrificeBatchCheckGame_true_eq_inv_pow_of_invalid (by decide) ![2, 2] ![4, 4] ![1, 4],
   probability_sacrificeBatchCheckGame_of_invalid (by decide) ![2, 2] ![4, 4] ![1, 4]⟩

/-! ### 3. `3`-party `Beaver.TripleShare` and `SPDZ.AuthShare` lifting over `ZMod 7` -/

/-- Valid `3`-party candidate triple `(a = 3, b = 5, c = 1)` over `ZMod 7`:
`a = (1, 1, 1)`, `b = (2, 2, 1)`, `c = (3, 3, 2)` (`3 + 3 + 2 = 8 ≡ 1`). -/
def candTriple3 : Fin 3 → TripleShare (ZMod 7) :=
  ![⟨1, 2, 3⟩, ⟨1, 2, 3⟩, ⟨1, 1, 2⟩]

/-- Valid `3`-party sacrificed triple `(f = 2, g = 4, h = 1)` over `ZMod 7`:
`f = (1, 1, 0)`, `g = (1, 2, 1)`, `h = (4, 2, 2)` (`4 + 2 + 2 = 8 ≡ 1`). -/
def sacTriple3 : Fin 3 → TripleShare (ZMod 7) :=
  ![⟨1, 1, 4⟩, ⟨1, 2, 2⟩, ⟨0, 1, 2⟩]

/-- Concrete `3`-party reconstruction of `ρ`, `σ`, and `τ = 0` for challenge `t = 4 : ZMod 7`. -/
example :
    let t : ZMod 7 := 4
    let ρ := ∑ i : Fin 3, localSacrificeRho t (candTriple3 i) (sacTriple3 i)
    let σ := ∑ i : Fin 3, localSacrificeSigma (candTriple3 i) (sacTriple3 i)
    ρ = rho t 3 2 ∧
      σ = sigma 5 4 ∧
      (∑ i : Fin 3, localSacrificeTau i t ρ σ (candTriple3 i) (sacTriple3 i)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_localSacrificeRho]; decide
  · rw [sum_localSacrificeSigma]; decide
  · rw [sum_localSacrificeTau_eq]; decide

/-- Authenticated `3`-party SPDZ shares (`q = 7, m = 3`) under global MAC key `alpha = 5`
(`delta = 0`): candidate `(a = 3, b = 5, c = 1)` and sacrificed `(f = 2, g = 4, h = 1)`. -/
def authCandA : AuthShare 7 3 := ⟨0, ![1, 1, 1], ![2, 3, 3]⟩
def authCandB : AuthShare 7 3 := ⟨0, ![2, 2, 1], ![1, 2, 1]⟩
def authCandC : AuthShare 7 3 := ⟨0, ![3, 3, 2], ![2, 2, 1]⟩
def authSacF : AuthShare 7 3 := ⟨0, ![1, 1, 0], ![1, 1, 1]⟩
def authSacG : AuthShare 7 3 := ⟨0, ![1, 2, 1], ![3, 2, 1]⟩
def authSacH : AuthShare 7 3 := ⟨0, ![4, 2, 2], ![2, 2, 1]⟩

example :
    authCandA.Valid 5 ∧ authCandB.Valid 5 ∧ authCandC.Valid 5 ∧
      authSacF.Valid 5 ∧ authSacG.Valid 5 ∧ authSacH.Valid 5 := by
  decide

/-- SPDZ authenticated sacrificing on `m = 3` parties (`q = 7`, `alpha = 5`, `t = 4`) preserves
`Valid 5` on `⟨ρ⟩`, `⟨σ⟩`, and `⟨τ⟩`, reconstructs `τ = 0`, and matches `localSacrificeTau`
coordinatewise on each party's value share. -/
example :
    let t : ZMod 7 := 4
    let sRho := authSacrificeRho t authCandA authSacF
    let sSigma := authSacrificeSigma authCandB authSacG
    let sTau := authSacrificeTau t sRho.secret sSigma.secret authCandC authSacF authSacG authSacH
    sRho.Valid 5 ∧
      sSigma.Valid 5 ∧
      sTau.Valid 5 ∧
      sTau.secret = 0 ∧
      (∀ i : Fin 3,
        sTau.valShares i =
          localSacrificeTau i t sRho.secret sSigma.secret
            ⟨authCandA.valShares i, authCandB.valShares i, authCandC.valShares i⟩
            ⟨authSacF.valShares i, authSacG.valShares i, authSacH.valShares i⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact AuthShare.Valid.authSacrificeRho 4 (by decide) (by decide)
  · exact AuthShare.Valid.authSacrificeSigma (by decide) (by decide)
  · exact AuthShare.Valid.authSacrificeTau 4 _ _ (by decide) (by decide) (by decide) (by decide)
  · rw [secret_authSacrificeTau_eq]; decide
  · intro i
    exact valShares_authSacrificeTau_eq_localSacrificeTau 4 _ _
      authCandA authCandB authCandC authSacF authSacG authSacH i

/-! ### 4. Information-theoretic privacy of the kept triple `(a, b, c)` -/

/-- Over `ZMod 7`, for valid triple `(3, 5, 1)` and challenge `t = 4`, the opened pair `(ρ, σ)` is
uniform on `ZMod 7 × ZMod 7` and the full transcript `((ρ, σ), τ)` is identically distributed to
the input-independent simulator `sacrificeTranscriptSim 7`. -/
example :
    ProbComp.eval (sacrificeOpeningGame 7 3 5 4) = PMF.uniformOfFintype (ZMod 7 × ZMod 7) ∧
      ProbComp.eval (sacrificeTranscriptGame 7 3 5 1 4) =
        ProbComp.eval (sacrificeTranscriptSim 7) :=
  ⟨eval_sacrificeOpeningGame 7 3 5 4,
   eval_sacrificeTranscriptGame_eq_sim (by decide) 4⟩

/-- Over `ZMod 17`, for valid triple `(6, 11, 15)` and challenge `t = 9`, the sacrificing
transcript equals `sacrificeTranscriptSim 17`. -/
example :
    ProbComp.eval (sacrificeTranscriptGame 17 6 11 15 9) =
      ProbComp.eval (sacrificeTranscriptSim 17) :=
  eval_sacrificeTranscriptGame_eq_sim (by decide) 9

end CslibFrontierTests.Crypto.MPCSacrifice
