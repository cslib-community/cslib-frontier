/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Defs
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Crypto.Models.AIROM.SaltedVDF.AIROM
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith

/-!
# Unsalted Preprocessing Break, Concrete Separation, and Non-Vacuity for Salted VDF

Without a public salt (`Salt = Unit`), an offline preprocessing adversary knowing the random oracle
`H` can fix a cheating statement `(x0, y0, t0)` with `y0 != vdfEval x0 (steps t0)`, read the
Fiat-Shamir challenge `l = lOf (H ((), (x0, y0, t0)))`, compute an `l`-th root `w` of
`y0 * (vdfEval x0 (steps t0))^-1` whenever `Nat.Coprime l |G|`, and store the cheating proof
`pi = w * vdfProve x0 (steps t0) l` in `S` advice bits (`|G| <= 2 ^ S`). Online, it makes zero RO
queries and breaks VDF soundness with exact probability `1`.

Instantiating with `G = Multiplicative (ZMod 61)` (prime order `61 <= 2 ^ 6`), `Time = Unit`,
`steps _ = 0`, `Chall = Fin 16`, and the 16 odd primes `< 61` (`vdfPrimes16`) separates unsalted
(`Salt = Unit`, exact cheating probability `1 >= 1 / 2` at `S = 6, T = 0`) from salted
(`Salt = BitString 12`, cheating probability `< 1 / 4` unconditionally for every `(6, 0)`-`AI-ROM`
adversary and for every `(6, 1)`-`AI-ROM` adversary whose `P = 20` adaptive-root probability is at
most `1 / 32`).

Also provides closed `T = 1` non-vacuity witnesses (with exact nonzero adaptive-root probability
`1 / 32`), boundary witnesses (`P = 0, T = 0, |Salt| = 1, S = 0`), asymptotic `Negligible`
non-vacuity checks, and a low-order `Multiplicative (ZMod 2)` counterexample validating the
`lOf c < orderOf g` hypothesis.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedVDF.vdfPrimes16`: the 16 odd primes strictly below `61`.
* `Cslib.Crypto.AIROM.SaltedVDF.unsaltedVdfCheatAdversary`: zero-RO-query preprocessing cheating
  prover against unsalted (`Salt = Unit`) Wesolowski VDF.

## Main results

* `Cslib.Crypto.AIROM.SaltedVDF.vdfPrimes16_injective`,
  `Cslib.Crypto.AIROM.SaltedVDF.vdfPrimes16_prime`,
  `Cslib.Crypto.AIROM.SaltedVDF.vdfPrimes16_gt_one`,
  `Cslib.Crypto.AIROM.SaltedVDF.vdfPrimes16_lt_61`: algebraic properties of `vdfPrimes16`.
* `Cslib.Crypto.AIROM.SaltedVDF.isQueryBounded_unsaltedVdfCheatAdversary`,
  `Cslib.Crypto.AIROM.SaltedVDF.succProbability_unsaltedVdfCheatAdversary_eq_one`: exact
  probability-`1` unsalted preprocessing break at `T = 0`.
* `Cslib.Crypto.AIROM.SaltedVDF.salted_vs_unsalted_vdf_separation`: concrete separation witness
  (`= 1` unsalted vs `< 1 / 4` salted at both `T = 0` and `T = 1`).
-/

namespace Cslib.Crypto.AIROM.SaltedVDF

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Concrete Prime Challenge Table -/

/-- The 16 odd primes strictly less than `61`. -/
@[expose] public def vdfPrimes16 (i : Fin 16) : ℕ :=
  match i.val with
  | 0 => 3
  | 1 => 5
  | 2 => 7
  | 3 => 11
  | 4 => 13
  | 5 => 17
  | 6 => 19
  | 7 => 23
  | 8 => 29
  | 9 => 31
  | 10 => 37
  | 11 => 41
  | 12 => 43
  | 13 => 47
  | 14 => 53
  | _ => 59

/-- `vdfPrimes16` is injective. -/
public theorem vdfPrimes16_injective : Function.Injective vdfPrimes16 := by
  decide

/-- Every entry of `vdfPrimes16` is prime. -/
public theorem vdfPrimes16_prime (i : Fin 16) : (vdfPrimes16 i).Prime :=
  (by decide : ∀ j : Fin 16, (vdfPrimes16 j).Prime) i

/-- Every entry of `vdfPrimes16` exceeds `2 ^ 0 = 1`. -/
public theorem vdfPrimes16_gt_one (i : Fin 16) : 2 ^ 0 < vdfPrimes16 i :=
  (by decide : ∀ j : Fin 16, 2 ^ 0 < vdfPrimes16 j) i

/-- Every entry of `vdfPrimes16` is strictly less than `61`. -/
public theorem vdfPrimes16_lt_61 (i : Fin 16) : vdfPrimes16 i < 61 :=
  (by decide : ∀ j : Fin 16, vdfPrimes16 j < 61) i

/-! ### Unsalted Zero-RO-Query Preprocessing Attack -/

private noncomputable def elemEmb {G : Type} [Fintype G] {S : ℕ}
    (hS : Fintype.card G ≤ 2 ^ S) : G ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [BitString.card] using hS))

private theorem pow_mod_card_eq {G : Type} [Group G] [Fintype G] (u : G) (m : ℕ) :
    u ^ (m % Fintype.card G) = u ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m (Fintype.card G), pow_add, pow_mul, pow_card_eq_one,
    one_pow, one_mul]

private noncomputable def coprimeRoot {G : Type} [Group G] [Fintype G] {l : ℕ}
    (hcop : Nat.Coprime l (Fintype.card G)) (u : G) : G :=
  have : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  let invZ : ZMod (Fintype.card G) := Units.val ((ZMod.unitOfCoprime l hcop)⁻¹)
  u ^ ZMod.val invZ

private theorem coprimeRoot_pow {G : Type} [Group G] [Fintype G] {l : ℕ}
    (hcop : Nat.Coprime l (Fintype.card G)) (u : G) :
    (coprimeRoot hcop u) ^ l = u := by
  have : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  let invU := ((ZMod.unitOfCoprime l hcop)⁻¹ : (ZMod (Fintype.card G))ˣ)
  let k : ℕ := ZMod.val (Units.val invU)
  have hcast : ((l * k : ℕ) : ZMod (Fintype.card G)) = (1 : ℕ) := by
    push_cast
    rw [show (k : ZMod (Fintype.card G)) = Units.val invU from ZMod.natCast_zmod_val _,
      ← ZMod.coe_unitOfCoprime l hcop, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hmod : l * k % Fintype.card G = 1 % Fintype.card G :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
  change (u ^ k) ^ l = u
  rw [← pow_mul, mul_comm, ← pow_mod_card_eq, hmod, pow_mod_card_eq, pow_one]

/-- Zero-RO-query preprocessing cheating adversary against unsalted (`Salt = Unit`) Wesolowski VDF:
given `|G| <= 2 ^ S`, fixed cheating statement `(x0, y0, t0)` with `y0 != vdfEval x0 (steps t0)`,
and challenges coprime to `|G|`, offline preprocessing computes the exact cheating proof
`pi = coprimeRoot (y0 * (vdfEval x0 (steps t0))^-1) * vdfProve x0 (steps t0) l` and stores `pi` in
`S` advice bits; online it outputs `((x0, y0, t0), pi)` with zero RO queries. -/
public noncomputable def unsaltedVdfCheatAdversary {G Time Chall : Type}
    [Group G] [Fintype G]
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    (hcop : ∀ c : Chall, Nat.Coprime (lOf c) (Fintype.card G))
    (x₀ y₀ : G) (t₀ : Time) {S : ℕ} (hS : Fintype.card G ≤ 2 ^ S) :
    SaltedVdfAdversary Unit G Time Chall S where
  preprocess H :=
    let c := H ((), ⟨x₀, y₀, t₀⟩)
    let t := steps t₀
    let w := coprimeRoot (hcop c) (y₀ * (vdfEval x₀ t)⁻¹)
    elemEmb hS (w * vdfProve x₀ t (lOf c))
  online σ _ := pure ⟨⟨x₀, y₀, t₀⟩, Function.invFun (elemEmb hS) σ⟩

/-- `unsaltedVdfCheatAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedVdfCheatAdversary {G Time Chall : Type}
    [Group G] [Fintype G]
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    (hcop : ∀ c : Chall, Nat.Coprime (lOf c) (Fintype.card G))
    (x₀ y₀ : G) (t₀ : Time) {S : ℕ} (hS : Fintype.card G ≤ 2 ^ S) :
    (unsaltedVdfCheatAdversary steps lOf hcop x₀ y₀ t₀ hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted VDF Soundness Break.** Without salt (`Salt = Unit`), whenever `|G| <= 2 ^ S`,
`y0 != vdfEval x0 (steps t0)`, and every challenge is coprime to `|G|`, `unsaltedVdfCheatAdversary`
breaks Wesolowski VDF soundness with exact probability `1` using zero online RO queries. -/
public theorem succProbability_unsaltedVdfCheatAdversary_eq_one {G Time Chall : Type}
    [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time] [Fintype Chall] [Nonempty Chall]
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    (hcop : ∀ c : Chall, Nat.Coprime (lOf c) (Fintype.card G))
    {x₀ y₀ : G} (t₀ : Time) (hne : y₀ ≠ vdfEval x₀ (steps t₀))
    {S : ℕ} (hS : Fintype.card G ≤ 2 ^ S) :
    Game.succProbability (saltedVdfSoundnessGame (Salt := Unit) steps lOf
      (unsaltedVdfCheatAdversary steps lOf hcop x₀ y₀ t₀ hS)) = 1 := by
  have hgame : saltedVdfSoundnessGame (Salt := Unit) steps lOf
      (unsaltedVdfCheatAdversary steps lOf hcop x₀ y₀ t₀ hS) = PMF.pure true := by
    unfold saltedVdfSoundnessGame airomGame saltedVdfSoundnessExperiment saltedVdfSoundnessCheck
      unsaltedVdfCheatAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, run_pure, run_query, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
      (PMF.bind_const _ _)
    cases a
    rw [Function.leftInverse_invFun (elemEmb hS).injective]
    have hv : vdfVerify x₀ (steps t₀) y₀
        (coprimeRoot (hcop (H ((), ⟨x₀, y₀, t₀⟩))) (y₀ * (vdfEval x₀ (steps t₀))⁻¹) *
          vdfProve x₀ (steps t₀) (lOf (H ((), ⟨x₀, y₀, t₀⟩))))
        (lOf (H ((), ⟨x₀, y₀, t₀⟩))) = true := by
      rw [vdfVerify_iff_root, mul_inv_cancel_right]
      exact coprimeRoot_pow _ _
    simp [hne, hv]
  rw [hgame]
  simp [Game.succProbability]

/-! ### Concrete Salted-vs-Unsalted Separation Witness -/

/-- **Salted vs. Unsalted Wesolowski VDF Separation Witness.** On `G = Multiplicative (ZMod 61)`,
`Time = Unit`, `steps _ = 0`, `Chall = Fin 16`, `lOf = vdfPrimes16`, and `S = 6` bits of advice:
1. Unsalted (`Salt = Unit`): `unsaltedVdfCheatAdversary` makes `0` RO queries and cheats with exact
   probability `1` (`>= 1 / 2`).
2. Salted (`Salt = BitString 12`): every `(6, 0)`-`AI-ROM` adversary cheats with probability
   strictly below `1 / 4` (unconditionally).
3. Salted (`Salt = BitString 12`): every `(6, 1)`-`AI-ROM` adversary whose `P = 20` adaptive-root
   probability is at most `1 / 32` cheats with probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_vdf_separation :
    let G := Multiplicative (ZMod 61)
    let steps : Unit → ℕ := fun _ => 0
    (∃ (hcop : ∀ c : Fin 16, Nat.Coprime (vdfPrimes16 c) (Fintype.card G))
        (hS : Fintype.card G ≤ 2 ^ 6),
      (unsaltedVdfCheatAdversary steps vdfPrimes16 hcop (1 : G) (Multiplicative.ofAdd (1 : ZMod 61))
        () hS).IsQueryBounded 0 ∧
      (Game.succProbability (saltedVdfSoundnessGame (Salt := Unit) steps vdfPrimes16
        (unsaltedVdfCheatAdversary steps vdfPrimes16 hcop (1 : G)
          (Multiplicative.ofAdd (1 : ZMod 61)) () hS)) : ℝ) = 1) ∧
    (∀ (A : SaltedVdfAdversary (BitString 12) G Unit (Fin 16) 6),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedVdfSoundnessGame steps vdfPrimes16 A) : ℝ) < 1 / 4) ∧
    (∀ (A : SaltedVdfAdversary (BitString 12) G Unit (Fin 16) 6),
      A.IsQueryBounded 1 →
      (∀ (O : BitFixingOracle (SaltedVdfDomain (BitString 12) G Unit) (Fin 16) 20)
          (σ : BitString 6),
        (Game.succProbability (saltedVdfAdaptiveRootGame steps vdfPrimes16 1 O (A.online σ)) :
          ℝ) ≤ 1 / 32) →
      (Game.succProbability (saltedVdfSoundnessGame steps vdfPrimes16 A) : ℝ) < 1 / 4) := by
  intro G steps
  have hcardG : Fintype.card G = 61 := by
    simp [G, Fintype.card_multiplicative, ZMod.card]
  have hp61 : Nat.Prime (Fintype.card G) := by
    rw [hcardG]
    decide
  have hcop : ∀ c : Fin 16, Nat.Coprime (vdfPrimes16 c) (Fintype.card G) := fun c => by
    rw [hcardG]
    exact (by decide : ∀ j : Fin 16, Nat.Coprime (vdfPrimes16 j) 61) c
  have hS : Fintype.card G ≤ 2 ^ 6 := by
    rw [hcardG]
    norm_num
  have hne : Multiplicative.ofAdd (1 : ZMod 61) ≠ vdfEval (1 : G) (steps ()) := by
    simp only [vdfEval, one_pow]
    intro h
    have h1 : (1 : ZMod 61) = 0 := Multiplicative.ofAdd.injective h
    exact absurd h1 (by decide)
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  refine ⟨⟨hcop, hS, isQueryBounded_unsaltedVdfCheatAdversary steps vdfPrimes16 hcop _ _ () hS,
      by simp [succProbability_unsaltedVdfCheatAdversary_eq_one steps vdfPrimes16 hcop () hne hS]⟩,
    fun A hA => ?_, fun A hA hRoot => ?_⟩
  · have hord (g : G) (hg : g ≠ 1) (c : Fin 16) : vdfPrimes16 c < orderOf g := by
      rw [orderOf_eq_card_of_prime hp61 hg, hcardG]
      exact vdfPrimes16_lt_61 c
    have hb := airom_saltedVdfSoundness_zero_queries_le_two (P := 10) (slack := 4)
      steps vdfPrimes16 vdfPrimes16_injective (fun _ => vdfPrimes16_gt_one) hord A hA
      (by norm_num) (by norm_num)
    rw [BitString.card, Fintype.card_fin, h2pow] at hb
    norm_num at hb ⊢
    linarith
  · have hb := airom_saltedVdfSoundness_le_two_of_root_le (T := 1) (P := 20) (slack := 4)
      (eps_root := 1 / 32) steps vdfPrimes16 A hA (by norm_num) (by norm_num) hRoot
    rw [BitString.card, h2pow] at hb
    norm_num at hb ⊢
    linarith

/-! ### Closed `T = 1`, Boundary, and Asymptotic Non-Vacuity Witnesses -/

/-- Closed `1`-RO-query prover on `Multiplicative (ZMod 61)`: queries the honest statement
`(1, 1, ())` (which cannot win adaptive root since `u = 1`) and outputs the cheating claim
`((1, ofAdd 6, ()), ofAdd 2)` (verifying only for `l = 3`, i.e., `c = 0 : Fin 16`). -/
private noncomputable def probeVdfOnline {Salt : Type} :
    SaltedVdfOnline Salt (Multiplicative (ZMod 61)) Unit (Fin 16) :=
  fun a => do
    let _ ← ProbOracleComp.query (a, ⟨1, 1, ()⟩)
    return ⟨⟨1, Multiplicative.ofAdd (6 : ZMod 61), ()⟩, Multiplicative.ofAdd (2 : ZMod 61)⟩

private theorem isQueryBounded_probeVdfOnline {Salt : Type} (a : Salt) :
    (probeVdfOnline a).IsQueryBounded 1 :=
  (IsQueryBounded.query
    (spec := fun _ : SaltedVdfDomain Salt (Multiplicative (ZMod 61)) Unit => Fin 16)
    (a, ⟨1, 1, ()⟩)).bind (m := 0) fun _ => .pure _ 0

private theorem succProb_probeVdf_root_eq {Salt : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] {P : ℕ}
    (O : BitFixingOracle (SaltedVdfDomain Salt (Multiplicative (ZMod 61)) Unit) (Fin 16) P) :
    (Game.succProbability (saltedVdfAdaptiveRootGame (fun _ => 0) vdfPrimes16 1 O
      probeVdfOnline) : ℝ) = 1 / 32 := by
  let G := Multiplicative (ZMod 61)
  let s0 : VdfStatement G Unit := ⟨1, 1, ()⟩
  let s1 : VdfStatement G Unit := ⟨1, Multiplicative.ofAdd (6 : ZMod 61), ()⟩
  let π1 : G := Multiplicative.ofAdd (2 : ZMod 61)
  have hsne : s1 ≠ s0 := fun h => by
    have hy : Multiplicative.ofAdd (6 : ZMod 61) = (1 : G) := congrArg VdfStatement.y h
    exact absurd (Multiplicative.ofAdd.injective hy) (by decide)
  have hok : ∀ c : Fin 16,
      decide (s1.y * (vdfEval s1.x 0)⁻¹ ≠ 1 ∧
        (π1 * (vdfProve s1.x 0 (vdfPrimes16 c))⁻¹) ^ vdfPrimes16 c = s1.y * (vdfEval s1.x 0)⁻¹) =
        decide (c = 0) := by
    decide
  have hinner (a : Salt) (H0 : SaltedVdfDomain Salt G Unit → Fin 16)
      (h : VdfStatement G Unit → Fin 16) :
      ((PMF.uniformOfFintype (Fin 2)).bind fun idx =>
        ProbComp.eval (vdfRootStage1 a H0 h idx.val (probeVdfOnline a) [] >>=
          vdfRootStage2 (fun _ => 0) vdfPrimes16)) true = (32 : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
    have h0 : vdfRootStage1 a H0 h 0 (probeVdfOnline a) [] =
        pure (some (s0, fun _ => pure ⟨s1, π1⟩)) := by
      change vdfRootStage1 a H0 h 0 (.liftBind (.inr (a, s0)) fun _ => .pure ⟨s1, π1⟩) [] = _
      simp [vdfRootStage1, ProbOracleComp.run, OracleComp.interpret]
    have h1 : vdfRootStage1 a H0 h 1 (probeVdfOnline a) [] =
        pure (some (s1, fun _ => pure ⟨s1, π1⟩)) := by
      change vdfRootStage1 a H0 h 1 (.liftBind (.inr (a, s0)) fun _ => .pure ⟨s1, π1⟩) [] = _
      simp [vdfRootStage1, hsne]
    rw [Fin.val_zero, Fin.val_one, h0, h1]
    have ht0 : ProbComp.eval (pure (some (s0, fun _ => pure ⟨s1, π1⟩)) >>=
        vdfRootStage2 (fun _ => 0) vdfPrimes16) true = 0 := by
      simp [vdfRootStage2, vdfEval, s0]
    have ht1 : ProbComp.eval (pure (some (s1, fun _ => pure ⟨s1, π1⟩)) >>=
        vdfRootStage2 (fun _ => 0) vdfPrimes16) true = (16 : ℝ≥0∞)⁻¹ := by
      simp only [pure_bind, vdfRootStage2, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply, tsum_fintype, hok]
      rw [Finset.sum_eq_single (0 : Fin 16)]
      · simp [PMF.uniformOfFintype_apply]
      · intro c _ hne
        simp [hne]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    rw [ht0, ht1, mul_zero, zero_add]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hgame : saltedVdfAdaptiveRootGame (fun _ => 0) vdfPrimes16 1 O probeVdfOnline true =
      (32 : ℝ≥0∞)⁻¹ := by
    unfold saltedVdfAdaptiveRootGame
    simp only [PMF.bind_apply, hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, hgame, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

/-- Non-vacuity check 1: closed `T = 1` concrete `AI-ROM` witness with exact nonzero adaptive-root
probability `1 / 32`, establishing cheating probability `< 1 / 4` via
`salted_vs_unsalted_vdf_separation`. -/
private example :
    let A : SaltedVdfAdversary (BitString 12) (Multiplicative (ZMod 61)) Unit (Fin 16) 6 :=
      { preprocess := fun _ _ => false, online := fun _ => probeVdfOnline }
    (Game.succProbability (saltedVdfSoundnessGame (fun _ => 0) vdfPrimes16 A) : ℝ) < 1 / 4 := by
  intro A
  obtain ⟨_, _, hT1⟩ := salted_vs_unsalted_vdf_separation
  exact hT1 A
    (AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_probeVdfOnline)
    fun O _ => (succProb_probeVdf_root_eq O).le

/-- Non-vacuity check 2: boundary `P = 0, T = 0, Salt = Unit` and `S = 0` pure-ROM divisor-hit
bound (`<= 5 / 16`) on `Multiplicative (ZMod 61)` with `vdfPrimes16`. -/
private example :
    let A : SaltedVdfAdversary Unit (Multiplicative (ZMod 61)) Unit (Fin 16) 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ _ => pure ⟨⟨1, 1, ()⟩, 1⟩ }
    (Game.succProbability (saltedVdfDivisorHitGame (fun _ => 0) vdfPrimes16 A) : ℝ) ≤ 5 / 16 := by
  intro A
  have hb := airom_saltedVdfDivisorHit_zero_le (T := 0) (fun _ => 0) vdfPrimes16
    vdfPrimes16_injective vdfPrimes16_prime A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0)
  have hlog : Nat.log 2 (Fintype.card (Multiplicative (ZMod 61))) = 5 := by
    rw [Fintype.card_multiplicative, ZMod.card]
    decide
  rw [hlog, Fintype.card_fin] at hb
  norm_num at hb ⊢
  linarith

/-- Non-vacuity check 3: closed `T = 1` asymptotic `Negligible` witness for
`negligible_airom_saltedVdfSoundness_of_root_le` (`Salt n = BitString n`, `S n = n`,
`G n = Multiplicative (ZMod 61)`, `Chall n = BitString n`, zero-root claim `(1, 1, ())`). -/
private example :
    let A : ∀ n, SaltedVdfAdversary (BitString n) (Multiplicative (ZMod 61)) Unit (BitString n) n :=
      fun _ => { preprocess := fun _ _ => false, online := fun _ _ => pure ⟨⟨1, 1, ()⟩, 1⟩ }
    Negligible fun n =>
      Game.succProbability
        (saltedVdfSoundnessGame (fun _ => 0) (fun _ : BitString n => 3) (A n)) := by
  intro A
  have hSaltS : Negligible fun n => (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp
    negligible using hle
  refine negligible_airom_saltedVdfSoundness_of_root_le (T := fun _ => 1)
    (fun _ _ => 0) (fun _ _ => 3) (PolynomiallyBounded.const 1) hSaltS (ε := fun _ => 0)
    (by negligible) A
    (.of_forall fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (.of_forall fun n O _ => by
      have h0 := succProbability_saltedVdfAdaptiveRootGame_const (T := 1) (fun _ => 0)
        (fun _ : BitString n => 3) O (⟨⟨1, 1, ()⟩, 1⟩ : VdfClaim (Multiplicative (ZMod 61)) Unit)
      simp only [vdfEval, one_pow, mul_inv_cancel, ne_eq, not_true_eq_false, false_and,
        Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div] at h0
      exact NNReal.coe_le_coe.mp (by simpa using h0.le))

/-- Non-vacuity check 4: low-order group counterexample `G = Multiplicative (ZMod 2)` showing that
without large element order (`lOf c < orderOf g`), `x = 1, y = ofAdd 1, pi = ofAdd 1` passes
`vdfVerify` for every odd prime `l` in `vdfPrimes16` even though `y != vdfEval x 0`. -/
private example :
    let x : Multiplicative (ZMod 2) := 1
    let y : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    y ≠ vdfEval x 0 ∧ ∀ c : Fin 16, vdfVerify x 0 y y (vdfPrimes16 c) = true := by
  decide

end Cslib.Crypto.AIROM.SaltedVDF
