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

/-!
# Concrete security and sharpness for Feistel networks and Luby–Rackoff ciphers

Concrete finite-resource bounds (`Game.IndistinguishableWithin`) and sharpness attacks for Feistel
networks ([BonehShoup2023], Section 4.5; [LubyRackoff1988]; [KatzLindell2020], Section 8.6),
building on `CslibFrontier/Crypto/Protocols/Cipher/FeistelNetworks.lean`,
`CslibFrontier/Crypto/Protocols/Cipher/LubyRackoff.lean`, and
`CslibFrontier/Crypto/Computational/LubyRackoff.lean`.

The four keyed reductions below (`…_of_reduction_within`) are conditional algebraic reduction
steps taking an explicit reduction-admissibility hypothesis `hwithin`, with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`). In particular,
under `#5285`, instantiating `Within` predicates with unbounded-description computational classes
(such as `IsOraclePPT`, `Game.WithinOracleTime`, or `Game.WithinTimeAndQueries`) does not by
itself yield an asymptotic adversary schedule.

## Main results

* `Cslib.Crypto.LubyRackoff.feistel3RandomRounds_randomFunction_indistinguishableWithin`,
  `Cslib.Crypto.LubyRackoff.feistel3RandomRounds_idealPerm_indistinguishableWithin`,
  `Cslib.Crypto.LubyRackoff.feistel3HashIdeal_idealPerm_indistinguishableWithin`, and
  `Cslib.Crypto.LubyRackoff.feistel4StrongRandomRounds_idealStrong_indistinguishableWithin`:
  concrete information-theoretic `Game.IndistinguishableWithin` bounds over arbitrary `{Within}`.
* `Cslib.Crypto.LubyRackoff.feistel3Cipher_prp_indistinguishableWithin_of_reduction_within` and
  `Cslib.Crypto.LubyRackoff.feistel4Cipher_strongPRP_indistinguishableWithin_of_reduction_within`:
  conditional algebraic reduction steps from `feistel3Cipher` (PRP) and `feistel4Cipher` (strong
  PRP) over finite groups given `hwithin` (no runtime/description-size certificate; `#4088`,
  `#5285`, `#5293`).
* `Cslib.Crypto.lubyRackoffMultiKey_prpIdeal_indistinguishableWithin_of_reduction_within` and
  `Cslib.Crypto.lubyRackoff4MultiKey_strongPRPIdeal_indistinguishableWithin_of_reduction_within`:
  conditional word-model multi-key `prfMultiRealGame` reduction steps given `hwithin` with explicit
  birthday terms (no runtime/description-size certificate; `#4088`, `#5285`, `#5293`).
* Exact distinguishing sharpness attacks over arbitrary `{Within}`: `1`-round CPA, `2`-round CPA,
  `3`-round repeated-key CPA, `3`-round CCA, and exact `= 1` even-vs-odd zero-round-function CPA
  separation (`advantage_feistel1CPAAttack_zeroPeriod_eq_one`,
  `not_feistelZeroPeriod_indistinguishableWithin`) via `feistel1CPAAttack`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 4.5, Theorem 4.9, and Exercise 4.15.
* [M. Luby, C. Rackoff, *How to construct pseudorandom permutations from pseudorandom
  functions*][LubyRackoff1988].
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 8.6 and Exercises 7.10, 8.16–8.18.
-/

public section

namespace Cslib.Crypto

open Probability
open scoped ENNReal NNReal

namespace LubyRackoff

/-! ### Finite-group concrete `IndistinguishableWithin` bounds -/

section FiniteConcrete

variable {G : Type} [AddGroup G] [Fintype G] [DecidableEq G]

private theorem sum_prfAdvantage_le {K : Type} {PRFResource : Type*} [Fintype K] [Nonempty K]
    (F : K → G → G) {PRFWithin : ℕ → PRFResource → PRF.Adversary G G → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun B _ => ProbComp.eval (PRF.realExperiment F B))
      (fun B _ => ProbComp.eval (PRF.idealExperiment B)) PRFWithin ε_prf)
    {k : ℕ} {res : Fin k → PRFResource} {red : ℕ → PRF.Adversary G G}
    (n : ℕ) (hwithin : ∀ j : Fin k, PRFWithin n (res j) (red j.val)) :
    ∑ j ∈ Finset.range k, (PRF.advantage F (red j) : ℝ) ≤
      ((∑ j : Fin k, ε_prf n (res j) : ℝ≥0) : ℝ) := by
  rw [NNReal.coe_sum,
    ← Fin.sum_univ_eq_sum_range (fun j : ℕ => (PRF.advantage F (red j) : ℝ)) k]
  exact Finset.sum_le_sum fun j _ =>
    NNReal.coe_le_coe.mpr (hPRF n (res j) (red j.val) (hwithin j))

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

/-- Conditional algebraic reduction step for `feistel3Cipher F` (`PRP.realExperiment` vs
`PRP.idealExperiment`), parameterized by `hwithin` over `{TargetWithin}` and `{PRFWithin}`. This
helper is not the cited [BonehShoup2023] Theorem 4.9 / [LubyRackoff1988] endpoint and carries no
encoded TM/Word-RAM running-time or `#5285` description-size certificate (`#4088`, `#5285`,
`#5293`); instantiating `{TargetWithin}`/`{PRFWithin}` with unbounded-description computational
classes does not resolve asymptotic satisfiability. -/
theorem feistel3Cipher_prp_indistinguishableWithin_of_reduction_within
    {K : Type} [Fintype K] [Nonempty K] (F : K → G → G) {TargetResource PRFResource : Type*}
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
      (fun n r => ∑ j : Fin 3, ε_prf n (mapRes n r j) +
        (2 * ((q n r).choose 2 : ℝ≥0) * (Fintype.card G : ℝ≥0)⁻¹ +
          ((q n r).choose 2 : ℝ≥0) * ((Fintype.card G : ℝ≥0)⁻¹) ^ 2)) := by
  intro n r A hw
  refine NNReal.coe_le_coe.mp ?_
  have hres := (prpAdvantage_feistel3Cipher_le F (hq n r A hw)).trans
    (add_le_add (sum_prfAdvantage_le F hPRF n (hwithin n r A hw)) le_rfl)
  simpa only [PRP.advantage, PRF.advantage, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mul,
    NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_inv, NNReal.coe_pow] using hres

/-- Conditional algebraic reduction step for `feistel4Cipher F` (`PRP.strongRealExperiment` vs
`PRP.strongIdealExperiment`), parameterized by `hwithin` over `{TargetWithin}` and `{PRFWithin}`.
This helper is not the cited [BonehShoup2023] Theorem 4.9 / [LubyRackoff1988] endpoint and carries
no encoded TM/Word-RAM running-time or `#5285` description-size certificate (`#4088`, `#5285`,
`#5293`); instantiating `{TargetWithin}`/`{PRFWithin}` with unbounded-description computational
classes does not resolve asymptotic satisfiability. -/
theorem feistel4Cipher_strongPRP_indistinguishableWithin_of_reduction_within
    {K : Type} [Fintype K] [Nonempty K] (F : K → G → G) {TargetResource PRFResource : Type*}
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
      (fun n r => ∑ j : Fin 4, ε_prf n (mapRes n r j) +
        (2 * ((q n r).choose 2 : ℝ≥0) * (Fintype.card G : ℝ≥0)⁻¹ +
          2 * ((q n r).choose 2 : ℝ≥0) * ((Fintype.card G : ℝ≥0)⁻¹) ^ 2)) := by
  intro n r A hw
  refine NNReal.coe_le_coe.mp ?_
  have hres := (strongAdvantage_feistel4Cipher_le F (hq n r A hw)).trans
    (add_le_add (sum_prfAdvantage_le F hPRF n (hwithin n r A hw)) le_rfl)
  simpa only [PRP.strongAdvantage, PRF.advantage, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mul,
    NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_inv, NNReal.coe_pow] using hres

end FiniteConcrete

end LubyRackoff

/-! ### Word-model Luby–Rackoff concrete `IndistinguishableWithin` bounds -/

section WordConcrete

private theorem wordMultiReal_ideal_indistinguishableWithin
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {TargetAdv TargetResource PRFResource : Type*} {k : ℕ}
    {TargetWithin : ℕ → TargetResource → TargetAdv → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin ε_prf)
    (mapRes : ℕ → TargetResource → Fin k → PRFResource)
    (wrap : TargetAdv → MultiKeyDistinguisher k)
    (hwithin : ∀ n r A, TargetWithin n r A → ∀ j : Fin k,
      PRFWithin n (mapRes n r j) (prfMultiReduction family k j.val (wrap A))) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prfMultiRealGame family k (wrap A) n))
      (fun A n => ProbComp.eval (prfMultiIdealGame k (wrap A) n))
      TargetWithin (fun n r => ∑ j : Fin k, ε_prf n (mapRes n r j)) := by
  intro n r A hw
  refine (advantage_prfMultiRealGame_prfMultiIdealGame_le hlength (wrap A) n).trans ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => Game.advantage
    (ProbComp.eval (prfRealGame id family (prfMultiReduction family k j (wrap A)) n))
    (ProbComp.eval (prfIdealGame id id (prfMultiReduction family k j (wrap A)) n))) k]
  exact Finset.sum_le_sum fun j _ => hPRF n (mapRes n r j) _ (hwithin n r A hw j)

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

/-- Conditional algebraic word-model 3-round Luby–Rackoff reduction step between the adapter's
multi-key game `prfMultiRealGame family 3 (lubyRackoffAdversary A)` (rather than
`lubyRackoffCipher.prpRealGame`) and `prpIdealGame (fun n => 2 * n)`, parameterized by `hwithin`
over `{TargetWithin}` and `{PRFWithin}`. This helper is not the cited [BonehShoup2023]
Theorem 4.9 / [LubyRackoff1988] endpoint and carries no encoded TM/Word-RAM running-time or `#5285`
description-size certificate (`#4088`, `#5285`, `#5293`); instantiating
`{TargetWithin}`/`{PRFWithin}` with unbounded-description computational classes does not resolve
asymptotic satisfiability. -/
theorem lubyRackoffMultiKey_prpIdeal_indistinguishableWithin_of_reduction_within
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
      (fun n r => ∑ j : Fin 3, ε_prf n (mapRes n r j) +
        (2 * ((q n r).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          ((q n r).choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2)) :=
  (wordMultiReal_ideal_indistinguishableWithin hlength hPRF mapRes lubyRackoffAdversary
    hwithin).trans (lubyRackoffRandomRounds_prpIdeal_indistinguishableWithin q hq)

/-- Conditional algebraic word-model 4-round strong Luby–Rackoff reduction step between the
adapter's multi-key game `prfMultiRealGame family 4 (strongLubyRackoffAdversary A)` (rather than
`lubyRackoff4Cipher.strongPRPRealGame`) and `strongPRPIdealGame (fun n => 2 * n)`, parameterized by
`hwithin` over `{TargetWithin}` and `{PRFWithin}`. This helper is not the cited [BonehShoup2023]
Theorem 4.9 / [LubyRackoff1988] endpoint and carries no encoded TM/Word-RAM running-time or `#5285`
description-size certificate (`#4088`, `#5285`, `#5293`); instantiating
`{TargetWithin}`/`{PRFWithin}` with unbounded-description computational classes does not resolve
asymptotic satisfiability. -/
theorem lubyRackoff4MultiKey_strongPRPIdeal_indistinguishableWithin_of_reduction_within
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
      (fun n r => ∑ j : Fin 4, ε_prf n (mapRes n r j) +
        (2 * ((q n r).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          2 * ((q n r).choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2)) :=
  (wordMultiReal_ideal_indistinguishableWithin hlength hPRF mapRes strongLubyRackoffAdversary
    hwithin).trans (lubyRackoff4RandomRounds_strongPRPIdeal_indistinguishableWithin q hq)

end WordConcrete

namespace LubyRackoff

/-! ### Exact sharpness attacks over arbitrary `{Within}` -/

section SharpnessAttacks

variable {G : Type} [AddGroup G] [Fintype G] [DecidableEq G]

/-- Concrete refutation over arbitrary `{Within}` against 1-round Feistel (`ε < 1 - |G|⁻¹`). -/
theorem not_feistel1_idealPerm_indistinguishableWithin (f : G → G) (l₀ r₀ : G)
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

/-- Concrete refutation over arbitrary `{Within}` against 2-round Feistel when `l₀ ≠ l₁`
(`ε < 1 - |G| / (|G| ^ 2 - 1)`). -/
theorem not_feistel2_idealPerm_indistinguishableWithin (f₁ f₂ : G → G)
    {l₀ l₁ : G} (r₀ : G) (h01 : l₀ ≠ l₁) {Resource : Type*}
    {Within : ℕ → Resource → OracleComp (fun _ : G × G => G × G) Bool → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (feistel2CPAAttack l₀ l₁ r₀))
    (hε : (ε n r : ℝ) < 1 - (Fintype.card G : ℝ) / ((Fintype.card G : ℝ) ^ 2 - 1)) :
    ¬ Game.IndistinguishableWithin
      (fun prog _ => OracleComp.interpret (fun p => PMF.pure (feistelNetwork [f₁, f₂] p)) prog)
      (fun prog _ => idealPermGame prog) Within ε := by
  intro h
  have hG : 2 ≤ Fintype.card G := (Finset.card_pair h01).symm ▸ Finset.card_le_univ _
  have hle := NNReal.coe_le_coe.mpr (h n r _ hw)
  exact absurd ((le_advantage_feistel2CPAAttack_idealPermGame f₁ f₂ r₀ h01 hG).trans hle)
    (not_le_of_gt hε)

/-- Concrete refutation over arbitrary `{Within}` against 3-round repeated-key Feistel
`[f, f, f]` over groups of exponent `2` (`ε < 1 - 2 / |G| ^ 2`). -/
theorem not_feistel3RepeatedKey_idealPerm_indistinguishableWithin
    (hneg : ∀ a : G, -a = a) (f : G → G) (x : G) {Resource : Type*}
    {Within : ℕ → Resource → OracleComp (fun _ : G × G => G × G) Bool → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (feistel3RepeatedKeyCPAAttack x))
    (hε : (ε n r : ℝ) < 1 - 2 / (Fintype.card G : ℝ) ^ 2) :
    ¬ Game.IndistinguishableWithin
      (fun prog _ => OracleComp.interpret (fun p => PMF.pure (feistel3 f f f p)) prog)
      (fun prog _ => idealPermGame prog) Within ε := by
  intro h
  have hG : 2 ≤ Fintype.card G := by
    by_contra hlt
    have hpos : 0 < Fintype.card G := Fintype.card_pos (α := G)
    have h1 : Fintype.card G = 1 := by omega
    simp only [h1, Nat.cast_one, one_pow, div_one] at hε
    linarith [NNReal.coe_nonneg (ε n r)]
  have hle := NNReal.coe_le_coe.mpr (h n r _ hw)
  exact absurd
    ((le_advantage_feistel3RepeatedKeyCPAAttack_idealPermGame hneg f x hG).trans hle)
    (not_le_of_gt hε)

/-- Concrete strong-PRP (CCA) refutation over arbitrary `{Within}` against 3-round Feistel
`feistel3 f₁ f₂ f₃` when `l₀ ≠ l₁` (`ε < 1 - (|G| - 1)⁻¹`). -/
theorem not_feistel3_idealStrong_indistinguishableWithin (f₁ f₂ f₃ : G → G)
    {l₀ l₁ : G} (r₀ : G) (h01 : l₀ ≠ l₁) {Resource : Type*}
    {Within : ℕ → Resource → OracleComp (fun _ : Bool × (G × G) => G × G) Bool → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (feistel3CCAAttack l₀ l₁ r₀))
    (hε : (ε n r : ℝ) < 1 - ((Fintype.card G : ℝ) - 1)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun prog _ => OracleComp.interpret (feistelStrongOracle (feistel3 f₁ f₂ f₃)) prog)
      (fun prog _ => idealStrongGame prog) Within ε := by
  intro h
  have hG : 2 ≤ Fintype.card G := (Finset.card_pair h01).symm ▸ Finset.card_le_univ _
  have hle := NNReal.coe_le_coe.mpr (h n r _ hw)
  exact absurd
    ((le_advantage_feistel3CCAAttack_idealStrongGame_of_two_le_card f₁ f₂ f₃ r₀ h01 hG).trans hle)
    (not_le_of_gt hε)

omit [Fintype G] in
/-- **Exact `= 1` distinguishing advantage** of `feistel1CPAAttack a b` between any even number
`r₁` and odd number `r₂` of zero-function (`0 : G → G`) Feistel rounds whenever `a ≠ b`. -/
theorem advantage_feistel1CPAAttack_zeroPeriod_eq_one {r₁ r₂ : ℕ} (hr₁ : r₁ % 2 = 0)
    (hr₂ : r₂ % 2 = 1) {a b : G} (hab : a ≠ b) :
    Game.advantage
      (OracleComp.interpret (fun p => PMF.pure (feistelNetwork (List.replicate r₁ (0 : G → G)) p))
        (feistel1CPAAttack a b))
      (OracleComp.interpret (fun p => PMF.pure (feistelNetwork (List.replicate r₂ (0 : G → G)) p))
        (feistel1CPAAttack a b)) = 1 := by
  have hr₂_ne : r₂ % 2 ≠ 0 := by omega
  simp only [feistel1CPAAttack, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.interpret_pure, Probability.PMF.monad_bind_eq_bind,
    Probability.PMF.monad_pure_eq_pure, PMF.pure_bind, feistelNetwork_replicate_zero, hr₁,
    hr₂_ne, ↓reduceIte, Prod.fst_swap]
  simp [hab, Game.advantage, Game.succProbability]

omit [Fintype G] in
/-- Concrete refutation over arbitrary `{Within}` separating even-round `r₁` from odd-round `r₂`
zero-round-function Feistel (`0 : G → G`) via `feistel1CPAAttack a b` whenever `a ≠ b` and
`ε n r < 1`. -/
theorem not_feistelZeroPeriod_indistinguishableWithin {r₁ r₂ : ℕ} (hr₁ : r₁ % 2 = 0)
    (hr₂ : r₂ % 2 = 1) {a b : G} (hab : a ≠ b) {Resource : Type*}
    {Within : ℕ → Resource → OracleComp (fun _ : G × G => G × G) Bool → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (feistel1CPAAttack a b)) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun prog _ => OracleComp.interpret
        (fun p => PMF.pure (feistelNetwork (List.replicate r₁ (0 : G → G)) p)) prog)
      (fun prog _ => OracleComp.interpret
        (fun p => PMF.pure (feistelNetwork (List.replicate r₂ (0 : G → G)) p)) prog)
      Within ε := by
  intro h
  exact absurd ((advantage_feistel1CPAAttack_zeroPeriod_eq_one hr₁ hr₂ hab).symm.trans_le
    (h n r _ hw)) (not_le_of_gt hε)

end SharpnessAttacks

end LubyRackoff

end Cslib.Crypto
