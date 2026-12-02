/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.TripartiteDH

/-!
# Tests for Joux One-Round Tripartite Diffie–Hellman Key Exchange

Executable `decide` checks and exact `PMF` key-uniformity proofs for
`CslibFrontier.Crypto.Protocols.TripartiteDH`:
- concrete symmetric (`Params` over `ZMod 7` and `ZMod 6`) and asymmetric (`AsymParams` over
  `ZMod 7` and `ZMod 7 × ZMod 7`) instances;
- three-party key agreement, `deriveKey_comm`, `Params.toAsym` correspondence, and
  `AsymPublicKey` decidable equality;
- exact marginal `PMF` uniformity in each party's exponent (`ZMod 7`);
- non-vacuous negative boundaries: zero exponent, degenerate pairing `pair g g = 0`, composite
  `ZMod 6` zero-divisor collapse breaking uniformity (`mass = 0 ≠ 6⁻¹`), and active
  man-in-the-middle substitution `b' = 4 ≠ 5` splitting Alice/Carol from Bob.
-/

public section

namespace CslibFrontierTests.Crypto.TripartiteDH

open scoped ENNReal
open Cslib.Crypto.Protocols.TripartiteDH
open Cslib.Probability

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Symmetric `ZMod 7` instance (`g = 2`, `pair x y = 3 * x * y`, `pair g g = 5 ≠ 0`). -/
@[expose] def symParams7 : Params (ZMod 7) (ZMod 7) 7 where
  g := 2
  pair := LinearMap.mk₂ (ZMod 7) (fun x y => 3 * x * y)
    (fun _ _ _ => by ring)
    (fun _ _ _ => by simp only [smul_eq_mul]; ring)
    (fun _ _ _ => by ring)
    (fun _ _ _ => by simp only [smul_eq_mul]; ring)
  pair_symm u v := by simp only [LinearMap.mk₂_apply]; ring

/-- Degenerate `ZMod 7` instance (`pair = 0`) for testing pairing-collapse bounds. -/
@[expose] def degParams7 : Params (ZMod 7) (ZMod 7) 7 where
  g := 2
  pair := 0
  pair_symm _ _ := rfl

/-- Composite-modulus `ZMod 6` instance (`g = 1`, `pair x y = x * y`, `pair g g = 1 ≠ 0`). -/
@[expose] def symParams6 : Params (ZMod 6) (ZMod 6) 6 where
  g := 1
  pair := LinearMap.mk₂ (ZMod 6) (fun x y => x * y)
    (fun _ _ _ => by ring)
    (fun _ _ _ => by simp only [smul_eq_mul]; ring)
    (fun _ _ _ => by ring)
    (fun _ _ _ => by simp only [smul_eq_mul]; ring)
  pair_symm u v := by simp only [LinearMap.mk₂_apply]; ring

/-- Asymmetric Type-2/Type-3 pairing with `G₁ = ZMod 7`, `G₂ = ZMod 7 × ZMod 7`, `GT = ZMod 7`,
`g₁ = 2`, `g₂ = (3, 5)`, and `pair x (y₁, y₂) = x * (y₁ + 2 * y₂)` (`pair g₁ g₂ = 5 ≠ 0`). -/
@[expose] def asymParams7 : AsymParams (ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) 7 where
  g₁ := 2
  g₂ := (3, 5)
  pair := LinearMap.mk₂ (ZMod 7)
    (fun x y => match y with | (y₁, y₂) => x * (y₁ + 2 * y₂))
    (fun _ _ y => by cases y; ring)
    (fun _ _ y => by cases y; simp only [smul_eq_mul]; ring)
    (fun _ y₁ y₂ => by cases y₁; cases y₂; dsimp only; ring)
    (fun _ _ y => by cases y; simp only [Prod.smul_mk, smul_eq_mul]; ring)

/-- Asymmetric `ZMod 7` instance with degenerate zero pairing for boundary tests. -/
@[expose] def degAsymParams7 : AsymParams (ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) 7 where
  g₁ := 2
  g₂ := (3, 5)
  pair := 0

/-- Executable `decide` checks for symmetric and asymmetric key derivation, three-party
agreement, pairing symmetry, `Params.toAsym`, and `AsymPublicKey` decidability. -/
theorem protocolAgreementDecide :
    symParams7.deriveKey 3 (4 • symParams7.g) (5 • symParams7.g) = 6 ∧
    symParams7.sharedKey 3 4 5 = 6 ∧
    symParams7.deriveKey 4 (3 • symParams7.g) (5 • symParams7.g) = 6 ∧
    symParams7.deriveKey 5 (3 • symParams7.g) (4 • symParams7.g) = 6 ∧
    symParams7.deriveKey 3 (4 • symParams7.g) (5 • symParams7.g) =
      symParams7.deriveKey 3 (5 • symParams7.g) (4 • symParams7.g) ∧
    symParams7.toAsym.deriveKey 3 (symParams7.toAsym.pubKey 4) (symParams7.toAsym.pubKey 5) = 6 ∧
    asymParams7.pubKey 4 = ⟨1, (5, 6)⟩ ∧
    asymParams7.pubKey 4 ≠ ⟨1, (5, 0)⟩ ∧
    asymParams7.deriveKey 3 (asymParams7.pubKey 2) (asymParams7.pubKey 4) = 1 ∧
    asymParams7.deriveKey 4 (asymParams7.pubKey 2) (asymParams7.pubKey 3) = 1 := by
  have h1 : symParams7.deriveKey 3 (4 • symParams7.g) (5 • symParams7.g) = 6 := by decide
  have h2 : symParams7.sharedKey 3 4 5 = 6 := by decide
  have h3 := (symParams7.deriveKey_three_way_eq 3 4 5).left
  have h4 := (symParams7.deriveKey_three_way_eq 3 4 5).right
  have hcomm := symParams7.deriveKey_comm 3 (4 • symParams7.g) (5 • symParams7.g)
  have hasym0 :
      symParams7.toAsym.deriveKey 3 (symParams7.toAsym.pubKey 4)
          (symParams7.toAsym.pubKey 5) = 6 := by decide
  have hpkT : asymParams7.pubKey 4 = ⟨1, (5, 6)⟩ := by decide
  have hpkF : asymParams7.pubKey 4 ≠ ⟨1, (5, 0)⟩ := by decide
  have ha1 : asymParams7.deriveKey 2 (asymParams7.pubKey 3) (asymParams7.pubKey 4) = 1 := by
    decide
  have ha3way := asymParams7.deriveKey_three_way_eq 2 3 4
  exact ⟨h1, h2, h3.trans h1, h4.trans h1, hcomm, hasym0, hpkT, hpkF,
    ha3way.left.trans ha1, ha3way.right.trans ha1⟩

/-- Marginal `PMF` uniformity in all three secret positions for both symmetric (`symParams7`) and
asymmetric (`asymParams7`) prime-order instances. -/
theorem protocolUniformityPMF :
    (PMF.uniformOfFintype (ZMod 7)).map (fun a => symParams7.sharedKey a 3 5) =
      PMF.uniformOfFintype (ZMod 7) ∧
    (PMF.uniformOfFintype (ZMod 7)).map (fun b => symParams7.sharedKey 2 b 5) =
      PMF.uniformOfFintype (ZMod 7) ∧
    (PMF.uniformOfFintype (ZMod 7)).map (fun c => symParams7.sharedKey 2 3 c) =
      PMF.uniformOfFintype (ZMod 7) ∧
    (PMF.uniformOfFintype (ZMod 7)).map (fun a => asymParams7.sharedKey a 3 4) =
      PMF.uniformOfFintype (ZMod 7) ∧
    (PMF.uniformOfFintype (ZMod 7)).map (fun b => asymParams7.sharedKey 2 b 4) =
      PMF.uniformOfFintype (ZMod 7) ∧
    (PMF.uniformOfFintype (ZMod 7)).map (fun c => asymParams7.sharedKey 2 3 c) =
      PMF.uniformOfFintype (ZMod 7) := by
  have hs1 := symParams7.map_sharedKey_fst_uniform (ZMod.card 7) (by decide)
    (by decide : (3 : ZMod 7) ≠ 0) (by decide : (5 : ZMod 7) ≠ 0)
  have hs2 := symParams7.map_sharedKey_snd_uniform (ZMod.card 7) (by decide)
    (by decide : (2 : ZMod 7) ≠ 0) (by decide : (5 : ZMod 7) ≠ 0)
  have hs3 := symParams7.map_sharedKey_thd_uniform (ZMod.card 7) (by decide)
    (by decide : (2 : ZMod 7) ≠ 0) (by decide : (3 : ZMod 7) ≠ 0)
  have ha1 := asymParams7.map_sharedKey_fst_uniform (ZMod.card 7) (by decide)
    (by decide : (3 : ZMod 7) ≠ 0) (by decide : (4 : ZMod 7) ≠ 0)
  have ha2 := asymParams7.map_sharedKey_snd_uniform (ZMod.card 7) (by decide)
    (by decide : (2 : ZMod 7) ≠ 0) (by decide : (4 : ZMod 7) ≠ 0)
  have ha3 := asymParams7.map_sharedKey_thd_uniform (ZMod.card 7) (by decide)
    (by decide : (2 : ZMod 7) ≠ 0) (by decide : (3 : ZMod 7) ≠ 0)
  exact ⟨hs1, hs2, hs3, ha1, ha2, ha3⟩

/-- Negative boundaries: zero-exponent collapse, degenerate pairing collapse (`degParams7`,
`degAsymParams7`), composite-modulus `ZMod 6` zero-divisor collapse breaking uniformity
(`mass 1 = 0 ≠ 6⁻¹`), and active MitM key desynchronization (`b' = 4 ≠ 5` over `ZMod 7`). -/
theorem negativeBoundaryChecks :
    symParams7.sharedKey 0 3 5 = 0 ∧
    asymParams7.sharedKey 2 0 4 = 0 ∧
    degParams7.sharedKey 2 3 5 = 0 ∧
    degAsymParams7.sharedKey 2 3 5 = 0 ∧
    symParams6.sharedKey 2 3 5 = 0 ∧
    symParams6.toAsym.sharedKey 2 3 5 = 0 ∧
    ((PMF.uniformOfFintype (ZMod 6)).map (fun a => symParams6.sharedKey a 3 5)) 1 = 0 ∧
    (PMF.uniformOfFintype (ZMod 6)).map (fun a => symParams6.sharedKey a 3 5) ≠
      PMF.uniformOfFintype (ZMod 6) ∧
    symParams7.deriveKey 2 (4 • symParams7.g) (3 • symParams7.g) = 1 ∧
    symParams7.deriveKey 5 (2 • symParams7.g) (3 • symParams7.g) = 3 ∧
    symParams7.deriveKey 2 (4 • symParams7.g) (3 • symParams7.g) ≠
      symParams7.deriveKey 5 (2 • symParams7.g) (3 • symParams7.g) := by
  have hzSym : symParams7.sharedKey 0 3 5 = 0 := symParams7.sharedKey_eq_zero_of_zero (Or.inl rfl)
  have hzAsym : asymParams7.sharedKey 2 0 4 = 0 :=
    asymParams7.sharedKey_eq_zero_of_zero (Or.inr (Or.inl rfl))
  have hdegSym : degParams7.sharedKey 2 3 5 = 0 :=
    degParams7.sharedKey_eq_zero_of_pair_zero (by decide) 2 3 5
  have hdegAsym : degAsymParams7.sharedKey 2 3 5 = 0 :=
    degAsymParams7.sharedKey_eq_zero_of_pair_zero rfl 2 3 5
  have hmulSym : symParams6.sharedKey 2 3 5 = 0 :=
    symParams6.sharedKey_eq_zero_of_mul_eq_zero (by decide : (2 : ZMod 6) * 3 = 0) 5
  have hmulAsym : symParams6.toAsym.sharedKey 2 3 5 = 0 :=
    symParams6.toAsym.sharedKey_eq_zero_of_mul_eq_zero (by decide : (2 : ZMod 6) * 3 = 0) 5
  have hzeroMass :
      ((PMF.uniformOfFintype (ZMod 6)).map (fun a => symParams6.sharedKey a 3 5)) 1 = 0 := by
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : (1 : ZMod 6) ≠ symParams6.sharedKey a 3 5 := by revert a; decide
    simp [hne]
  have hnonUnif :
      (PMF.uniformOfFintype (ZMod 6)).map (fun a => symParams6.sharedKey a 3 5) ≠
        PMF.uniformOfFintype (ZMod 6) := by
    intro h
    have h1 := DFunLike.congr_fun h 1
    rw [hzeroMass, Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card] at h1
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top 6) h1.symm
  have hmitm := symParams7.deriveKey_mitm_split (by decide)
    (by decide : (2 : ZMod 7) ≠ 0) (by decide : (3 : ZMod 7) ≠ 0) (by decide : (4 : ZMod 7) ≠ 5)
  rcases hmitm with ⟨_, _, _, hsplit⟩
  have hvalA : symParams7.deriveKey 2 (4 • symParams7.g) (3 • symParams7.g) = 1 := by decide
  have hvalB : symParams7.deriveKey 5 (2 • symParams7.g) (3 • symParams7.g) = 3 := by decide
  exact ⟨hzSym, hzAsym, hdegSym, hdegAsym, hmulSym, hmulAsym, hzeroMass, hnonUnif,
    hvalA, hvalB, hsplit⟩

end CslibFrontierTests.Crypto.TripartiteDH
