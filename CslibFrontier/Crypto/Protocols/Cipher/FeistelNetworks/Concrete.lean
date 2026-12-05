/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LubyRackoff
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.Cipher.FeistelNetworks
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete security and sharpness for Feistel networks and Luby–Rackoff ciphers

Concrete finite-resource bounds (`Game.IndistinguishableWithin`) and sharpness attacks for Feistel
networks ([BonehShoup2023], Section 4.5; [LubyRackoff1988]; [KatzLindell2020], Section 8.6),
building on `CslibFrontier/Crypto/Protocols/Cipher/FeistelNetworks.lean`,
`CslibFrontier/Crypto/Protocols/Cipher/LubyRackoff.lean`, and
`CslibFrontier/Crypto/Computational/LubyRackoff.lean`.

## Main results

* `Cslib.Crypto.LubyRackoff.feistel3RandomRounds_randomFunction_indistinguishableWithin`,
  `Cslib.Crypto.LubyRackoff.feistel3RandomRounds_idealPerm_indistinguishableWithin`,
  `Cslib.Crypto.LubyRackoff.feistel3HashIdeal_idealPerm_indistinguishableWithin`, and
  `Cslib.Crypto.LubyRackoff.feistel4StrongRandomRounds_idealStrong_indistinguishableWithin`:
  concrete information-theoretic `Game.IndistinguishableWithin` bounds over arbitrary `{Within}`.
* `Cslib.Crypto.LubyRackoff.feistel3Cipher_prp_indistinguishableWithin` and
  `Cslib.Crypto.LubyRackoff.feistel4Cipher_strongPRP_indistinguishableWithin`: concrete keyed
  3-round PRP and 4-round strong-PRP reductions over finite groups.
* `Cslib.Crypto.lubyRackoffMultiKey_prpIdeal_indistinguishableWithin` and
  `Cslib.Crypto.lubyRackoff4MultiKey_strongPRPIdeal_indistinguishableWithin`: word-model concrete
  3-round and 4-round reductions with explicit birthday terms over arbitrary `{Within}`.
* `Cslib.Crypto.prp_lubyRackoffCipher_of_indistinguishableWithin` and
  `Cslib.Crypto.strongPRP_lubyRackoff4Cipher_of_indistinguishableWithin`: concrete-to-asymptotic
  recovery of `BlockCipher.PRP` and `BlockCipher.StrongPRP`.
* Exact distinguishing sharpness attacks over arbitrary `{Within}`: `1`-round CPA, `2`-round CPA,
  `3`-round repeated-key CPA, `3`-round CCA, and exact `= 1` period-2 zero-round CPA separation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 4.5, Theorem 4.9, and Exercise 4.15.
* [M. Luby, C. Rackoff, *How to construct pseudorandom permutations from pseudorandom
  functions*][LubyRackoff1988].
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 8.6 and Exercises 7.10, 8.16–8.18.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

namespace LubyRackoff

/-! ### Finite-group concrete `IndistinguishableWithin` bounds -/

section FiniteConcrete

variable {G : Type} [AddGroup G] [Fintype G] [DecidableEq G]

/-- **Concrete 3-round random-round Feistel vs random function** over arbitrary `{Within}` with
query bound `q : ℕ → Resource → ℕ`: explicit `2 * q.choose 2 / |G|` distinguishing bound. -/
theorem feistel3RandomRounds_randomFunction_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → OracleComp (fun _ : G × G => G × G) Bool → Prop}
    (q : ℕ → Resource → ℕ)
    (hq : ∀ n r prog, Within n r prog → OracleComp.IsQueryBounded prog (q n r)) :
    Game.IndistinguishableWithin
      (fun prog _ => feistel3RandomRoundsGame prog)
      (fun prog _ => randomFunctionGame prog)
      Within
      (fun n r => 2 * ((q n r).choose 2 : ℝ≥0) * (Fintype.card G : ℝ≥0)⁻¹) := by
  intro n r prog hw
  refine NNReal.coe_le_coe.mp ?_
  have h := advantage_feistel3RandomRoundsGame_randomFunctionGame_le (hq n r prog hw)
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_inv] using h

/-- **Concrete 3-round random-round Luby–Rackoff PRP bound** vs `idealPermGame` over arbitrary
`{Within}`: explicit `2 * q.choose 2 / |G| + q.choose 2 / |G| ^ 2` birthday bound. -/
theorem feistel3RandomRounds_idealPerm_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → OracleComp (fun _ : G × G => G × G) Bool → Prop}
    (q : ℕ → Resource → ℕ)
    (hq : ∀ n r prog, Within n r prog → OracleComp.IsQueryBounded prog (q n r)) :
    Game.IndistinguishableWithin
      (fun prog _ => feistel3RandomRoundsGame prog)
      (fun prog _ => idealPermGame prog)
      Within
      (fun n r => 2 * ((q n r).choose 2 : ℝ≥0) * (Fintype.card G : ℝ≥0)⁻¹ +
        ((q n r).choose 2 : ℝ≥0) * ((Fintype.card G : ℝ≥0)⁻¹) ^ 2) := by
  intro n r prog hw
  refine NNReal.coe_le_coe.mp ?_
  have h := advantage_feistel3RandomRoundsGame_idealPermGame_le (hq n r prog hw)
  simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast,
    NNReal.coe_inv, NNReal.coe_pow] using h

/-- **Concrete 3-round Luby–Rackoff PRP bound with Δ-universal Round 1** over arbitrary
`{Within}`: explicit `q.choose 2 * ε.toNNReal + q.choose 2 / |G| + q.choose 2 / |G| ^ 2` bound. -/
theorem feistel3HashIdeal_idealPerm_indistinguishableWithin {K₁ : Type} {seed₁ : PMF K₁}
    {h₁ : K₁ → G → G} {ε : ℝ≥0∞} (hh₁ : IsDeltaUniversalHash seed₁ h₁ ε) (hε : ε ≠ ⊤)
    {Resource : Type*}
    {Within : ℕ → Resource → OracleComp (fun _ : G × G => G × G) Bool → Prop}
    (q : ℕ → Resource → ℕ)
    (hq : ∀ n r prog, Within n r prog → OracleComp.IsQueryBounded prog (q n r)) :
    Game.IndistinguishableWithin
      (fun prog _ => feistel3HashIdealGame seed₁ h₁ prog)
      (fun prog _ => idealPermGame prog)
      Within
      (fun n r => ((q n r).choose 2 : ℝ≥0) * ε.toNNReal +
        ((q n r).choose 2 : ℝ≥0) * (Fintype.card G : ℝ≥0)⁻¹ +
        ((q n r).choose 2 : ℝ≥0) * ((Fintype.card G : ℝ≥0)⁻¹) ^ 2) := by
  intro n r prog hw
  refine NNReal.coe_le_coe.mp ?_
  have h := advantage_feistel3HashIdealGame_idealPermGame_le hh₁ hε (hq n r prog hw)
  have hcoe : (ε.toNNReal : ℝ) = ε.toReal := by simp [ENNReal.toReal]
  simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_inv,
    NNReal.coe_pow, hcoe] using h

/-- **Concrete 4-round strong random-round Luby–Rackoff bound** vs `idealStrongGame` over arbitrary
`{Within}`: explicit `2 * q.choose 2 / |G| + 2 * q.choose 2 / |G| ^ 2` bound. -/
theorem feistel4StrongRandomRounds_idealStrong_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → OracleComp (fun _ : Bool × (G × G) => G × G) Bool → Prop}
    (q : ℕ → Resource → ℕ)
    (hq : ∀ n r prog, Within n r prog → OracleComp.IsQueryBounded prog (q n r)) :
    Game.IndistinguishableWithin
      (fun prog _ => feistel4StrongRandomRoundsGame prog)
      (fun prog _ => idealStrongGame prog)
      Within
      (fun n r => 2 * ((q n r).choose 2 : ℝ≥0) * (Fintype.card G : ℝ≥0)⁻¹ +
        2 * ((q n r).choose 2 : ℝ≥0) * ((Fintype.card G : ℝ≥0)⁻¹) ^ 2) := by
  intro n r prog hw
  refine NNReal.coe_le_coe.mp ?_
  have h := advantage_feistel4StrongRandomRoundsGame_idealStrongGame_le (hq n r prog hw)
  simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast,
    NNReal.coe_inv, NNReal.coe_pow] using h

/-- **Concrete keyed 3-round Feistel PRP reduction** over arbitrary `{TargetWithin}` and
`{PRFWithin}`: combines the 3 hybrid PRF advantages with
`2 * q.choose 2 / |G| + q.choose 2 / |G| ^ 2`. -/
theorem feistel3Cipher_prp_indistinguishableWithin {K : Type} [Fintype K] [Nonempty K]
    (F : K → G → G) {TargetResource PRFResource : Type*}
    {TargetWithin : ℕ → TargetResource → PRF.Adversary (G × G) (G × G) → Prop}
    {PRFWithin : ℕ → PRFResource → PRF.Adversary G G → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun B _ => ProbComp.eval (PRF.realExperiment F B))
      (fun B _ => ProbComp.eval (PRF.idealExperiment B))
      PRFWithin ε_prf)
    (mapRes : ℕ → TargetResource → Fin 3 → PRFResource)
    (q : ℕ → TargetResource → ℕ)
    (hq : ∀ n r A, TargetWithin n r A → A.IsQueryBounded (q n r))
    (hwithin : ∀ n r A, TargetWithin n r A → ∀ j : Fin 3,
      PRFWithin n (mapRes n r j) (feistel3Reduction F j.val A)) :
    Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (PRP.realExperiment (feistel3Cipher F) A))
      (fun A _ => ProbComp.eval (PRP.idealExperiment A))
      TargetWithin
      (fun n r => ∑ j ∈ Finset.range 3,
        (if h : j < 3 then ε_prf n (mapRes n r ⟨j, h⟩) else 0) +
        (2 * ((q n r).choose 2 : ℝ≥0) * (Fintype.card G : ℝ≥0)⁻¹ +
          ((q n r).choose 2 : ℝ≥0) * ((Fintype.card G : ℝ≥0)⁻¹) ^ 2)) := by
  intro n r A hw
  refine NNReal.coe_le_coe.mp ?_
  have hle := prpAdvantage_feistel3Cipher_le F (hq n r A hw)
  have hsum : ∑ j ∈ Finset.range 3, (PRF.advantage F (feistel3Reduction F j A) : ℝ) ≤
      ∑ j ∈ Finset.range 3,
        ((if h : j < 3 then ε_prf n (mapRes n r ⟨j, h⟩) else 0 : ℝ≥0) : ℝ) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj3 : j < 3 := Finset.mem_range.mp hj
    simp only [hj3, ↓reduceDIte]
    exact NNReal.coe_le_coe.mpr (hPRF n (mapRes n r ⟨j, hj3⟩) (feistel3Reduction F j A)
      (hwithin n r A hw ⟨j, hj3⟩))
  have hres := hle.trans (add_le_add hsum le_rfl)
  simpa only [PRP.advantage, PRF.advantage, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mul,
    NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_inv, NNReal.coe_pow] using hres

/-- **Concrete keyed 4-round Feistel strong-PRP reduction** over arbitrary `{TargetWithin}` and
`{PRFWithin}`: combines the 4 hybrid PRF advantages with
`2 * q.choose 2 / |G| + 2 * q.choose 2 / |G| ^ 2`. -/
theorem feistel4Cipher_strongPRP_indistinguishableWithin {K : Type} [Fintype K] [Nonempty K]
    (F : K → G → G) {TargetResource PRFResource : Type*}
    {TargetWithin : ℕ → TargetResource → PRP.StrongAdversary (G × G) → Prop}
    {PRFWithin : ℕ → PRFResource → PRF.Adversary G G → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun B _ => ProbComp.eval (PRF.realExperiment F B))
      (fun B _ => ProbComp.eval (PRF.idealExperiment B))
      PRFWithin ε_prf)
    (mapRes : ℕ → TargetResource → Fin 4 → PRFResource)
    (q : ℕ → TargetResource → ℕ)
    (hq : ∀ n r A, TargetWithin n r A → A.IsQueryBounded (q n r))
    (hwithin : ∀ n r A, TargetWithin n r A → ∀ j : Fin 4,
      PRFWithin n (mapRes n r j) (feistel4StrongReduction F j.val A)) :
    Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (PRP.strongRealExperiment (feistel4Cipher F) A))
      (fun A _ => ProbComp.eval (PRP.strongIdealExperiment A))
      TargetWithin
      (fun n r => ∑ j ∈ Finset.range 4,
        (if h : j < 4 then ε_prf n (mapRes n r ⟨j, h⟩) else 0) +
        (2 * ((q n r).choose 2 : ℝ≥0) * (Fintype.card G : ℝ≥0)⁻¹ +
          2 * ((q n r).choose 2 : ℝ≥0) * ((Fintype.card G : ℝ≥0)⁻¹) ^ 2)) := by
  intro n r A hw
  refine NNReal.coe_le_coe.mp ?_
  have hle := strongAdvantage_feistel4Cipher_le F (hq n r A hw)
  have hsum : ∑ j ∈ Finset.range 4, (PRF.advantage F (feistel4StrongReduction F j A) : ℝ) ≤
      ∑ j ∈ Finset.range 4,
        ((if h : j < 4 then ε_prf n (mapRes n r ⟨j, h⟩) else 0 : ℝ≥0) : ℝ) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj4 : j < 4 := Finset.mem_range.mp hj
    simp only [hj4, ↓reduceDIte]
    exact NNReal.coe_le_coe.mpr (hPRF n (mapRes n r ⟨j, hj4⟩) (feistel4StrongReduction F j A)
      (hwithin n r A hw ⟨j, hj4⟩))
  have hres := hle.trans (add_le_add hsum le_rfl)
  simpa only [PRP.strongAdvantage, PRF.advantage, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mul,
    NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_inv, NNReal.coe_pow] using hres

end FiniteConcrete

end LubyRackoff

/-! ### Word-model Luby–Rackoff concrete `IndistinguishableWithin` bounds -/

section WordConcrete

/-- **Concrete 3-round random-round Luby–Rackoff bound** in the word model over arbitrary
`{Within}`: explicit `2 * q.choose 2 / 2 ^ n + q.choose 2 / (2 ^ n) ^ 2` birthday bound. -/
theorem lubyRackoffRandomRounds_prpIdeal_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} (q : ℕ → Resource → ℕ)
    (hq : ∀ n r A, Within n r A → (A n []).IsQueryBounded (q n r)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prfMultiIdealGame 3 (lubyRackoffAdversary A) n))
      (fun A n => ProbComp.eval (prpIdealGame (fun n => 2 * n) A n))
      Within
      (fun n r => 2 * ((q n r).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
        ((q n r).choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2) := by
  intro n r A hw
  refine NNReal.coe_le_coe.mp ?_
  have h := advantage_lubyRackoffRandomRounds_prpIdealGame_le A n (q n r) (hq n r A hw)
  simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast,
    NNReal.coe_inv, NNReal.coe_pow] using h

/-- **Concrete 4-round strong random-round Luby–Rackoff bound** in the word model over arbitrary
`{Within}`: explicit `2 * q.choose 2 / 2 ^ n + 2 * q.choose 2 / (2 ^ n) ^ 2` birthday bound. -/
theorem lubyRackoff4RandomRounds_strongPRPIdeal_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → StrongPRPDistinguisher → Prop} (q : ℕ → Resource → ℕ)
    (hq : ∀ n r A, Within n r A → (A n []).IsQueryBounded (q n r)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prfMultiIdealGame 4 (strongLubyRackoffAdversary A) n))
      (fun A n => ProbComp.eval (strongPRPIdealGame (fun n => 2 * n) A n))
      Within
      (fun n r => 2 * ((q n r).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
        2 * ((q n r).choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2) := by
  intro n r A hw
  refine NNReal.coe_le_coe.mp ?_
  have h := advantage_lubyRackoff4RandomRounds_strongPRPIdealGame_le A n (q n r) (hq n r A hw)
  simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast,
    NNReal.coe_inv, NNReal.coe_pow] using h

/-- **Concrete 3-round word Luby–Rackoff reduction** from any concrete
`Game.IndistinguishableWithin` bound on `family`, over arbitrary `{TargetWithin}` and
`{PRFWithin}`, without assuming asymptotic `PseudorandomFunction`. -/
theorem lubyRackoffMultiKey_prpIdeal_indistinguishableWithin
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {TargetResource PRFResource : Type*}
    {TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin ε_prf)
    (mapRes : ℕ → TargetResource → Fin 3 → PRFResource)
    (q : ℕ → TargetResource → ℕ)
    (hq : ∀ n r A, TargetWithin n r A → (A n []).IsQueryBounded (q n r))
    (hwithin : ∀ n r A, TargetWithin n r A → ∀ j : Fin 3,
      PRFWithin n (mapRes n r j) (prfMultiReduction family 3 j.val (lubyRackoffAdversary A))) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prfMultiRealGame family 3 (lubyRackoffAdversary A) n))
      (fun A n => ProbComp.eval (prpIdealGame (fun n => 2 * n) A n))
      TargetWithin
      (fun n r => ∑ j ∈ Finset.range 3,
        (if h : j < 3 then ε_prf n (mapRes n r ⟨j, h⟩) else 0) +
        (2 * ((q n r).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          ((q n r).choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2)) := by
  intro n r A hw
  have hhyb : Game.advantage
      (ProbComp.eval (prfMultiRealGame family 3 (lubyRackoffAdversary A) n))
      (ProbComp.eval (prfMultiIdealGame 3 (lubyRackoffAdversary A) n)) ≤
      ∑ j ∈ Finset.range 3, (if h : j < 3 then ε_prf n (mapRes n r ⟨j, h⟩) else 0) := by
    refine (advantage_prfMultiRealGame_prfMultiIdealGame_le hlength _ n).trans
      (Finset.sum_le_sum fun j hj => ?_)
    have hj3 : j < 3 := Finset.mem_range.mp hj
    simp only [hj3, ↓reduceDIte]
    exact hPRF n (mapRes n r ⟨j, hj3⟩) _ (hwithin n r A hw ⟨j, hj3⟩)
  have hrand := lubyRackoffRandomRounds_prpIdeal_indistinguishableWithin q hq n r A hw
  exact (Game.advantage_triangle _ _ _).trans (add_le_add hhyb hrand)

/-- **Concrete 4-round word strong Luby–Rackoff reduction** from any concrete
`Game.IndistinguishableWithin` bound on `family`, over arbitrary `{TargetWithin}` and
`{PRFWithin}`. -/
theorem lubyRackoff4MultiKey_strongPRPIdeal_indistinguishableWithin
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {TargetResource PRFResource : Type*}
    {TargetWithin : ℕ → TargetResource → StrongPRPDistinguisher → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin ε_prf)
    (mapRes : ℕ → TargetResource → Fin 4 → PRFResource)
    (q : ℕ → TargetResource → ℕ)
    (hq : ∀ n r A, TargetWithin n r A → (A n []).IsQueryBounded (q n r))
    (hwithin : ∀ n r A, TargetWithin n r A → ∀ j : Fin 4,
      PRFWithin n (mapRes n r j)
        (prfMultiReduction family 4 j.val (strongLubyRackoffAdversary A))) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prfMultiRealGame family 4 (strongLubyRackoffAdversary A) n))
      (fun A n => ProbComp.eval (strongPRPIdealGame (fun n => 2 * n) A n))
      TargetWithin
      (fun n r => ∑ j ∈ Finset.range 4,
        (if h : j < 4 then ε_prf n (mapRes n r ⟨j, h⟩) else 0) +
        (2 * ((q n r).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          2 * ((q n r).choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2)) := by
  intro n r A hw
  have hhyb : Game.advantage
      (ProbComp.eval (prfMultiRealGame family 4 (strongLubyRackoffAdversary A) n))
      (ProbComp.eval (prfMultiIdealGame 4 (strongLubyRackoffAdversary A) n)) ≤
      ∑ j ∈ Finset.range 4, (if h : j < 4 then ε_prf n (mapRes n r ⟨j, h⟩) else 0) := by
    refine (advantage_prfMultiRealGame_prfMultiIdealGame_le hlength _ n).trans
      (Finset.sum_le_sum fun j hj => ?_)
    have hj4 : j < 4 := Finset.mem_range.mp hj
    simp only [hj4, ↓reduceDIte]
    exact hPRF n (mapRes n r ⟨j, hj4⟩) _ (hwithin n r A hw ⟨j, hj4⟩)
  have hrand := lubyRackoff4RandomRounds_strongPRPIdeal_indistinguishableWithin q hq n r A hw
  exact (Game.advantage_triangle _ _ _).trans (add_le_add hhyb hrand)

/-! ### Concrete-to-asymptotic recovery -/

/-- Recover asymptotic `PseudorandomFunction family` from any concrete
`Game.IndistinguishableWithin` bound along negligible schedules covering `IsOraclePPT encBool`. -/
theorem pseudorandomFunction_of_indistinguishableWithin
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (h : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n)) Within ε)
    (hsched : ∀ B : OracleDistinguisher, IsOraclePPT encBool B →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) B)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible fun n => ε n (r n)) :
    PseudorandomFunction family where
  polyTime := hpoly
  length_eq := hlength
  secure := h.indistinguishable PolyResource hsched hneg

/-- Recover asymptotic 3-round Luby–Rackoff `BlockCipher.PRP` from concrete PRF security. -/
theorem prp_lubyRackoffCipher_of_indistinguishableWithin
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (h : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n)) Within ε)
    (hsched : ∀ B : OracleDistinguisher, IsOraclePPT encBool B →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) B)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible fun n => ε n (r n)) :
    (lubyRackoffCipher family hpoly hlength).PRP :=
  (pseudorandomFunction_of_indistinguishableWithin hpoly hlength PolyResource h hsched hneg)
    |>.prp_lubyRackoffCipher

/-- Recover asymptotic 4-round Luby–Rackoff `BlockCipher.StrongPRP` from concrete PRF security. -/
theorem strongPRP_lubyRackoff4Cipher_of_indistinguishableWithin
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (h : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n)) Within ε)
    (hsched : ∀ B : OracleDistinguisher, IsOraclePPT encBool B →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) B)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible fun n => ε n (r n)) :
    (lubyRackoff4Cipher family hpoly hlength).StrongPRP :=
  (pseudorandomFunction_of_indistinguishableWithin hpoly hlength PolyResource h hsched hneg)
    |>.strongPRP_lubyRackoff4Cipher

end WordConcrete

namespace LubyRackoff

/-! ### Exact sharpness attacks over arbitrary `{Within}` -/

section SharpnessAttacks

variable {G : Type} [AddGroup G] [Fintype G] [DecidableEq G]

/-- Concrete refutation over arbitrary `{Within}` against 1-round Feistel (`ε < 1 - |G|⁻¹`). -/
theorem not_feistel1_idealPerm_indistinguishableWithin [Nonempty G] (f : G → G) (l₀ r₀ : G)
    {Resource : Type*}
    {Within : ℕ → Resource → OracleComp (fun _ : G × G => G × G) Bool → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (feistel1CPAAttack l₀ r₀))
    (hε : (ε n r : ℝ) < 1 - (Fintype.card G : ℝ)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun prog _ => OracleComp.interpret (fun p => PMF.pure (feistelRoundEquiv f p)) prog)
      (fun prog _ => idealPermGame prog) Within ε := by
  intro h
  have hle := NNReal.coe_le_coe.mpr (h n r _ hw)
  exact absurd ((le_advantage_feistel1CPAAttack_idealPermGame f l₀ r₀).trans hle)
    (not_le_of_gt hε)

/-- Concrete refutation over arbitrary `{Within}` against 2-round Feistel when `2 ≤ |G|` and
`l₀ ≠ l₁` (`ε < 1 - |G| / (|G| ^ 2 - 1)`). -/
theorem not_feistel2_idealPerm_indistinguishableWithin [Nonempty G] (f₁ f₂ : G → G)
    {l₀ l₁ : G} (r₀ : G) (h01 : l₀ ≠ l₁) (hG : 2 ≤ Fintype.card G) {Resource : Type*}
    {Within : ℕ → Resource → OracleComp (fun _ : G × G => G × G) Bool → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (feistel2CPAAttack l₀ l₁ r₀))
    (hε : (ε n r : ℝ) < 1 - (Fintype.card G : ℝ) / ((Fintype.card G : ℝ) ^ 2 - 1)) :
    ¬ Game.IndistinguishableWithin
      (fun prog _ => OracleComp.interpret (fun p => PMF.pure (feistelNetwork [f₁, f₂] p)) prog)
      (fun prog _ => idealPermGame prog) Within ε := by
  intro h
  have hle := NNReal.coe_le_coe.mpr (h n r _ hw)
  exact absurd ((le_advantage_feistel2CPAAttack_idealPermGame f₁ f₂ r₀ h01 hG).trans hle)
    (not_le_of_gt hε)

/-- Concrete refutation over arbitrary `{Within}` against 3-round repeated-key Feistel
`[f, f, f]` over groups of exponent `2` (`ε < 1 - 2 / |G| ^ 2`). -/
theorem not_feistel3RepeatedKey_idealPerm_indistinguishableWithin [Nonempty G]
    (hneg : ∀ a : G, -a = a) (f : G → G) (x : G) (hG : 2 ≤ Fintype.card G) {Resource : Type*}
    {Within : ℕ → Resource → OracleComp (fun _ : G × G => G × G) Bool → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (feistel3RepeatedKeyCPAAttack x))
    (hε : (ε n r : ℝ) < 1 - 2 / (Fintype.card G : ℝ) ^ 2) :
    ¬ Game.IndistinguishableWithin
      (fun prog _ => OracleComp.interpret (fun p => PMF.pure (feistel3 f f f p)) prog)
      (fun prog _ => idealPermGame prog) Within ε := by
  intro h
  have hle := NNReal.coe_le_coe.mpr (h n r _ hw)
  exact absurd
    ((le_advantage_feistel3RepeatedKeyCPAAttack_idealPermGame hneg f x hG).trans hle)
    (not_le_of_gt hε)

/-- Concrete strong-PRP (CCA) refutation over arbitrary `{Within}` against 3-round Feistel
`feistel3 f₁ f₂ f₃` (`ε < 1 - (|G| - 1)⁻¹`). -/
theorem not_feistel3_idealStrong_indistinguishableWithin [Nonempty G] (f₁ f₂ f₃ : G → G)
    {l₀ l₁ : G} (r₀ : G) (h01 : l₀ ≠ l₁) (hG : 2 ≤ Fintype.card G) {Resource : Type*}
    {Within : ℕ → Resource → OracleComp (fun _ : Bool × (G × G) => G × G) Bool → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (feistel3CCAAttack l₀ l₁ r₀))
    (hε : (ε n r : ℝ) < 1 - ((Fintype.card G : ℝ) - 1)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun prog _ => OracleComp.interpret (feistelStrongOracle (feistel3 f₁ f₂ f₃)) prog)
      (fun prog _ => idealStrongGame prog) Within ε := by
  intro h
  have hle := NNReal.coe_le_coe.mpr (h n r _ hw)
  exact absurd
    ((le_advantage_feistel3CCAAttack_idealStrongGame_of_two_le_card f₁ f₂ f₃ r₀ h01 hG).trans hle)
    (not_le_of_gt hε)

/-- `1`-query CPA distinguisher separating `2`-round zero-function Feistel (`id`) from `1`-round
zero-function Feistel (`swap`) with exact advantage `1`: queries `(a, b)` and checks
`out = (a, b)`. -/
def feistelZeroPeriodCPAAttack (a b : G) :
    OracleComp (fun _ : G × G => G × G) Bool := do
  let vw ← OracleComp.query (spec := fun _ : G × G => G × G) (a, b)
  return decide (vw = (a, b))

omit [AddGroup G] [Fintype G] in
/-- `feistelZeroPeriodCPAAttack` makes at most `1` query. -/
theorem isQueryBounded_feistelZeroPeriodCPAAttack (a b : G) :
    OracleComp.IsQueryBounded (feistelZeroPeriodCPAAttack a b) 1 :=
  (OracleComp.IsCostBounded.query (a, b)).bind fun _ => OracleComp.IsCostBounded.pure _ 0

omit [Fintype G] in
/-- **Exact `= 1` distinguishing advantage** between even and odd numbers of zero-function Feistel
rounds (`feistelNetwork (List.replicate 2 0)` vs `feistelNetwork (List.replicate 1 0)`) whenever
`a ≠ b`. -/
theorem advantage_feistelZeroPeriodCPAAttack_eq_one {a b : G} (hab : a ≠ b) :
    Game.advantage
      (OracleComp.interpret (fun p => PMF.pure (feistelNetwork (List.replicate 2 (0 : G → G)) p))
        (feistelZeroPeriodCPAAttack a b))
      (OracleComp.interpret (fun p => PMF.pure (feistelNetwork (List.replicate 1 (0 : G → G)) p))
        (feistelZeroPeriodCPAAttack a b)) = 1 := by
  simp only [feistelZeroPeriodCPAAttack, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.interpret_pure, Probability.PMF.monad_bind_eq_bind,
    Probability.PMF.monad_pure_eq_pure, PMF.pure_bind, feistelNetwork_replicate_zero]
  simp [hab.symm, Game.advantage, Game.succProbability]

omit [Fintype G] in
/-- Concrete refutation over arbitrary `{Within}` for zero-function period-2 vs 1-round Feistel
(`ε < 1`). -/
theorem not_feistelZeroPeriod_indistinguishableWithin {a b : G} (hab : a ≠ b) {Resource : Type*}
    {Within : ℕ → Resource → OracleComp (fun _ : G × G => G × G) Bool → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (feistelZeroPeriodCPAAttack a b)) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun prog _ => OracleComp.interpret
        (fun p => PMF.pure (feistelNetwork (List.replicate 2 (0 : G → G)) p)) prog)
      (fun prog _ => OracleComp.interpret
        (fun p => PMF.pure (feistelNetwork (List.replicate 1 (0 : G → G)) p)) prog)
      Within ε := by
  intro h
  exact absurd ((advantage_feistelZeroPeriodCPAAttack_eq_one hab).symm.trans_le (h n r _ hw))
    (not_le_of_gt hε)

end SharpnessAttacks

end LubyRackoff

end Cslib.Crypto
