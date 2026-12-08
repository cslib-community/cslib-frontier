/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.BGWBroadcastEnc

/-!
# Tests for Boneh–Gentry–Waters Broadcast Encryption

Executable `decide +kernel` tests and finite-prime `PMF` instantiations over `ZMod 7` and
`ZMod 11` for `Cslib.Crypto.BGWBroadcastEnc`, exercising recipient completeness, excluded-user
collapse to `0`, punctured key tables, wrong-user-key separation, `t = 0` / `α = 0` / `S = ∅`
edge cases, and zero-pairing degeneracy.
-/

public section

namespace CslibFrontierTests.Crypto.BGWBroadcastEnc

open Cslib Cslib.Crypto.BGWBroadcastEnc Cslib.Probability
open scoped ENNReal

/-- Multiplication pairing on `ZMod q`. -/
@[expose] def mulPairing (q : ℕ) : ZMod q →ₗ[ZMod q] ZMod q →ₗ[ZMod q] ZMod q where
  toFun a := a • LinearMap.id
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Executable BGW tests over `ZMod 7` (`n = 3`, `α = 3`, `γ = 5`, `S = {0, 2}`): recipient
completeness for `{0, 2}`, excluded-user collapse & separation for `1 ∉ S`, empty broadcast `S = ∅`,
and punctured-table `decKeyWith` equivalence against a zeroed-out `n + 1` entry. -/
theorem bgw_exec_zmod7 :
    (∀ t : ZMod 7,
      decKey (n := 3) (mulPairing 7) (1 : ZMod 7) 3 (userKey (q := 7) 1 3 5 (0 : Fin 3))
          ({0, 2} : Finset (Fin 3)) (0 : Fin 3)
          (encHeader (n := 3) (1 : ZMod 7) 3 5 ({0, 2} : Finset (Fin 3)) t) =
        sessionKey (mulPairing 7) 1 1 3 3 t ∧
      decKey (n := 3) (mulPairing 7) (1 : ZMod 7) 3 (userKey (q := 7) 1 3 5 (2 : Fin 3))
          ({0, 2} : Finset (Fin 3)) (2 : Fin 3)
          (encHeader (n := 3) (1 : ZMod 7) 3 5 ({0, 2} : Finset (Fin 3)) t) =
        sessionKey (mulPairing 7) 1 1 3 3 t) ∧
    (∀ t : ZMod 7,
      decKey (n := 3) (mulPairing 7) (1 : ZMod 7) 3 (userKey (q := 7) 1 3 5 (1 : Fin 3))
          ({0, 2} : Finset (Fin 3)) (1 : Fin 3)
          (encHeader (n := 3) (1 : ZMod 7) 3 5 ({0, 2} : Finset (Fin 3)) t) = 0) ∧
    decKey (n := 3) (mulPairing 7) (1 : ZMod 7) 3 (userKey (q := 7) 1 3 5 (1 : Fin 3))
        ({0, 2} : Finset (Fin 3)) (1 : Fin 3)
        (encHeader (q := 7) (n := 3) (1 : ZMod 7) 3 5 ({0, 2} : Finset (Fin 3)) 4) ≠
      sessionKey (mulPairing 7) 1 1 3 3 4 ∧
    (∀ i : Fin 3, ∀ t : ZMod 7,
      decKey (n := 3) (mulPairing 7) (1 : ZMod 7) 3 (userKey (q := 7) 1 3 5 i)
          (∅ : Finset (Fin 3)) i
          (encHeader (q := 7) (n := 3) (1 : ZMod 7) 3 5 (∅ : Finset (Fin 3)) t) = 0) ∧
    decKeyWith (n := 3) (mulPairing 7)
        (fun k _ => if k = 4 then 0 else pkPow (q := 7) (1 : ZMod 7) 3 k)
        (userKey (q := 7) 1 3 5 (2 : Fin 3)) ({0, 2} : Finset (Fin 3)) (2 : Fin 3)
        (encHeader (q := 7) (n := 3) (1 : ZMod 7) 3 5 ({0, 2} : Finset (Fin 3)) 5) =
      sessionKey (mulPairing 7) 1 1 3 3 5 := by
  decide +kernel

/-- Negative boundary and degeneracy tests over `ZMod 11` (`n = 4`, `α = 2`, `γ = 6`,
`S = {1, 3}`): completeness on `S`, excluded users `{0, 2}`, wrong-user-key failure (`k = 3`
supplied to `i = 1`), `t = 0` boundary, `α = 0` trapdoor degeneracy, and zero-pairing collapse. -/
theorem bgw_exec_boundaries_zmod11 :
    (∀ i ∈ ({1, 3} : Finset (Fin 4)), ∀ t : ZMod 11,
      decKey (n := 4) (mulPairing 11) (1 : ZMod 11) 2 (userKey (q := 11) 1 2 6 i)
          ({1, 3} : Finset (Fin 4)) i
          (encHeader (n := 4) (1 : ZMod 11) 2 6 ({1, 3} : Finset (Fin 4)) t) =
        sessionKey (mulPairing 11) 1 1 4 2 t) ∧
    (∀ i ∉ ({1, 3} : Finset (Fin 4)), ∀ t : ZMod 11,
      decKey (n := 4) (mulPairing 11) (1 : ZMod 11) 2 (userKey (q := 11) 1 2 6 i)
          ({1, 3} : Finset (Fin 4)) i
          (encHeader (n := 4) (1 : ZMod 11) 2 6 ({1, 3} : Finset (Fin 4)) t) = 0) ∧
    sessionKey (mulPairing 11) (1 : ZMod 11) 1 4 2 0 = 0 ∧
    (∀ t : ZMod 11, sessionKey (mulPairing 11) (1 : ZMod 11) 1 4 0 t = 0) ∧
    decKey (n := 4) (mulPairing 11) (1 : ZMod 11) 2 (userKey (q := 11) 1 2 6 (3 : Fin 4))
        ({1, 3} : Finset (Fin 4)) (1 : Fin 4)
        (encHeader (q := 11) (n := 4) (1 : ZMod 11) 2 6 ({1, 3} : Finset (Fin 4)) 5) ≠
      sessionKey (mulPairing 11) 1 1 4 2 5 ∧
    (∀ t : ZMod 11,
      sessionKey (0 : ZMod 11 →ₗ[ZMod 11] ZMod 11 →ₗ[ZMod 11] ZMod 11) 1 1 4 2 t = 0) := by
  decide +kernel

/-- Local primality witness for `11`. -/
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Distributional `PMF` uniformity instantiations over `ZMod 11` (`n = 4`, `α = 2`, `γ = 6`,
`S = {1, 3}`): exact `(11 : ℝ≥0∞)⁻¹` session-key and `hdr.c₀` probabilities, uniform recipient
decapsulation for `i = 1 ∈ S`, and Dirac `PMF.pure 0` collapse for `i = 0 ∉ S`. -/
theorem bgw_pmf_zmod11 :
    ProbComp.eval (sampleSessionKey (q := 11) (mulPairing 11) 1 1 4 2) 7 = (11 : ℝ≥0∞)⁻¹ ∧
    ProbComp.eval (do
        let hdr ← sampleEncHeader (q := 11) (1 : ZMod 11) 2 6 ({1, 3} : Finset (Fin 4))
        return hdr.c₀) 4 = (11 : ℝ≥0∞)⁻¹ ∧
    ProbComp.eval (do
        let hdr ← sampleEncHeader (q := 11) (1 : ZMod 11) 2 6 ({1, 3} : Finset (Fin 4))
        return decKey (n := 4) (mulPairing 11) 1 2 (userKey (q := 11) 1 2 6 (1 : Fin 4))
          ({1, 3} : Finset (Fin 4)) (1 : Fin 4) hdr) =
      PMF.uniformOfFintype (ZMod 11) ∧
    ProbComp.eval (do
        let hdr ← sampleEncHeader (q := 11) (1 : ZMod 11) 2 6 ({1, 3} : Finset (Fin 4))
        return decKey (n := 4) (mulPairing 11) 1 2 (userKey (q := 11) 1 2 6 (0 : Fin 4))
          ({1, 3} : Finset (Fin 4)) (0 : Fin 4) hdr) =
      PMF.pure 0 := by
  have hpair : mulPairing 11 (1 : ZMod 11) 1 ≠ 0 := by decide
  have hsess : ProbComp.eval (sampleSessionKey (q := 11) (mulPairing 11) 1 1 4 2) =
      PMF.uniformOfFintype (ZMod 11) :=
    eval_sampleSessionKey_uniform (mulPairing 11) 1 1 4 (by decide) hpair (ZMod.card 11)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hsess]
  · rw [eval_sampleHeaderC0_uniform (q := 11) (1 : ZMod 11) 2 6 {1, 3} (by decide) (ZMod.card 11)]
    simp
  · rw [eval_decKey_sampleEncHeader (mulPairing 11) 1 1 2 6 {1, 3} 1]
    simp only [show (1 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)) by decide, ↓reduceIte, hsess]
  · rw [eval_decKey_sampleEncHeader (mulPairing 11) 1 1 2 6 {1, 3} 0]
    simp only [show (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4)) by decide, ↓reduceIte]

end CslibFrontierTests.Crypto.BGWBroadcastEnc
