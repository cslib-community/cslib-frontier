/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.GUOAccumulator.Concrete
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Concrete
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Signature.Failure

/-! # Concrete security instantiations for GUOAccumulator and Lyubashevsky -/

-- Private test module validating imports without exporting test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteLyubashevskyGuo

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SigmaProtocol Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal _root_.Matrix

/-! ### 1. GUO Accumulator known-order breaks -/

/-- Concrete `N = 35` (`5 * 7`) RSA parameter descriptor for accumulator attack tests. -/
private def desc35 : RSADesc where
  p := 5
  q := 7
  e := 5
  d := 5
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

/-- Concrete `N = 35` (`φ(35) = 24`) RSA-keyed GUO accumulator break under `H _ = 5`:
`guoKnownOrderForger` is PPT, refutes asymptotic PPT unforgeability, and refutes any `< 1`
`Game.SuccWithin` bound over any `{Within}` admitting it. -/
private theorem guo_rsa35_totient_break :
    (guoKnownOrderForger (fun _ => 5) (fun _ _ => 24) (fun _ _ => [])).IsPPT ∧
    (¬ ∀ A : GUOForger, A.IsPPT → Negligible fun n =>
      Game.succProbability (guoAccumulatorGame (rsaGUOSetup fun _ => PMF.pure desc35)
        (fun _ => 5) A n)) ∧
    ∀ {Resource : Type} {Within : ℕ → Resource → GUOForger → Prop} {ε : ℕ → Resource → ℝ≥0}
      {r : Resource},
      Within 0 r (guoKnownOrderForger (fun _ => 5) (fun _ _ => 24) (fun _ _ => [])) →
      ε 0 r < 1 →
      ¬ Game.SuccWithin (guoAccumulatorGame (rsaGUOSetup fun _ => PMF.pure desc35) (fun _ => 5))
        Within ε := by
  have hH : ComputableInPolyTime (fun _ : List Bool => 5) encBits encNat := by fun_prop
  have htot : ComputableInPolyTime (fun _ : ℕ × GUOParams => 24)
      (encProd encUnary encGUOParams) encNat := by fun_prop
  have hx : ComputableInPolyTime (fun _ : ℕ × GUOParams => ([] : List Bool))
      (encProd encUnary encGUOParams) encBits := by fun_prop
  have htot_eq : ∀ n : ℕ, ∀ p ∈ (rsaGUOSetup (fun _ => PMF.pure desc35) n).support,
      24 = p.modulus.totient ∧ Nat.Coprime 5 p.modulus.totient := by
    intro n p hp
    obtain ⟨d, hd, hmod, _⟩ := exists_of_mem_support_rsaGUOSetup hp
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hd
    have hmod35 : p.modulus = 35 := hmod.trans (by decide)
    rw [hmod35]
    decide
  refine ⟨isPPT_guoKnownOrderForger hH htot hx,
    not_forall_ppt_negligible_guoAccumulatorGame_of_rsaTotient (fun _ => PMF.pure desc35)
      (H := fun _ => 5) (tot := fun _ _ => 24) (x := fun _ _ => []) hH htot hx
      (Filter.Frequently.of_forall htot_eq), ?_⟩
  intro _ _ _ r hA hlt
  exact not_succWithin_guoAccumulatorGame_of_rsaTotient (fun _ => PMF.pure desc35)
    (fun _ => 5) (fun _ _ => 24) (fun _ _ => []) hA (htot_eq 0) hlt

/-- Concrete `N = 35, g = 3` (`3 ^ 12 ≡ 1 [MOD 35]`) exact `1`-probability check, PPT check,
asymptotic refutation, and `Game.SuccWithin` refutation for `guoKnownOrderForger` using order
multiple `u = 12` and hash `H _ = 5`. -/
private theorem guo_mod35_knownOrder_break :
    Game.succProbability (guoAccumulatorGame (fun _ => PMF.pure ⟨35, 3⟩) (fun _ => 5)
      (guoKnownOrderForger (fun _ => 5) (fun _ _ => 12) (fun _ _ => [])) 0) = 1 ∧
    (guoKnownOrderForger (fun _ => 5) (fun _ _ => 12) (fun _ _ => [])).IsPPT ∧
    (¬ ∀ A : GUOForger, A.IsPPT → Negligible fun n =>
      Game.succProbability (guoAccumulatorGame (fun _ => PMF.pure ⟨35, 3⟩) (fun _ => 5) A n)) ∧
    ∀ {Resource : Type} {Within : ℕ → Resource → GUOForger → Prop} {ε : ℕ → Resource → ℝ≥0}
      {r : Resource},
      Within 0 r (guoKnownOrderForger (fun _ => 5) (fun _ _ => 12) (fun _ _ => [])) →
      ε 0 r < 1 →
      ¬ Game.SuccWithin (guoAccumulatorGame (fun _ => PMF.pure ⟨35, 3⟩) (fun _ => 5))
        Within ε := by
  have hH : ComputableInPolyTime (fun _ : List Bool => 5) encBits encNat := by fun_prop
  have hu : ComputableInPolyTime (fun _ : ℕ × GUOParams => 12)
      (encProd encUnary encGUOParams) encNat := by fun_prop
  have hx : ComputableInPolyTime (fun _ : ℕ × GUOParams => ([] : List Bool))
      (encProd encUnary encGUOParams) encBits := by fun_prop
  have hsup : ∀ _ : ℕ, ∀ p ∈ (PMF.pure (⟨35, 3⟩ : GUOParams)).support,
      1 < p.modulus ∧ 0 < 12 ∧ p.base ^ 12 ≡ 1 [MOD p.modulus] ∧ Nat.Coprime 5 12 := by
    intro _ p hp
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp
    decide
  refine ⟨succProbability_guoAccumulatorGame_knownOrder_eq_one _ _ _ _ 0 (hsup 0),
    isPPT_guoKnownOrderForger hH hu hx,
    not_forall_ppt_negligible_guoAccumulatorGame_of_knownOrder (fun _ => PMF.pure ⟨35, 3⟩)
      (H := fun _ => 5) (u := fun _ _ => 12) (x := fun _ _ => []) hH hu hx
      (Filter.Frequently.of_forall hsup), ?_⟩
  intro _ _ _ r hA hlt
  exact not_succWithin_guoAccumulatorGame_of_knownOrder (fun _ => PMF.pure ⟨35, 3⟩)
    (fun _ => 5) (fun _ _ => 12) (fun _ _ => []) hA (hsup 0) hlt

/-! ### 2. Lyubashevsky concrete guessing bounds, signing availability, and simulation witness -/

/-- Concrete `(n, m, k, width, q, γ, β) = (1, 2, 3, 4, 43, 20, 3)` test parameters. -/
private def testParams : LyubashevskyParams where
  n := 1
  m := 2
  k := 3
  width := 4
  q := 43
  γ := 20
  β := 3

/-- Test matrix `A : Matrix (Fin 1) (Fin 2) (ZMod 43)` for `testParams`. -/
private def testMatA : Matrix (Fin 1) (Fin 2) (ZMod 43) := !![1, 2]

/-- Test matrix `T : Matrix (Fin 1) (Fin 3) (ZMod 43)` for `testParams`. -/
private def testMatT : Matrix (Fin 1) (Fin 3) (ZMod 43) := !![3, 5, 7]

private def testParamsFamily (n : ℕ) : LyubashevskyParams :=
  { testParams with q := 43 + n }

private def testStmtFamily (n : ℕ) :
    Matrix (Fin (testParamsFamily n).n) (Fin (testParamsFamily n).m) (ZMod (testParamsFamily n).q) ×
      Matrix (Fin (testParamsFamily n).n) (Fin (testParamsFamily n).k)
        (ZMod (testParamsFamily n).q) :=
  (!![1, 2], !![3, 5, 7])

/-- Concrete `1 / 8` zero-witness guessing lower bounds and `Game.SuccWithin` / asymptotic
refutations for `wordAcceptanceGame lyubashevskyFamily lyubashevskyEncoding` (over the
`n`-varying modulus family `q n = 43 + n`, `k = 3`) and `lyubashevsky.directAttack` at
`k = 3`. -/
private theorem lyub_guessing_concrete_breaks :
    (1 / 8 : ℝ≥0) ≤ Game.succProbability
      ((lyubashevsky 1 2 3 43 20 3).directAttack (lyubashevskyKeyGen 1 2 3 43 1)
        (lyubashevskyDirectGuessingImpersonator 1 2 3 43)) ∧
    (∀ {Resource : Type} {Within : ℕ → Resource →
      Impersonator
        (Matrix (Fin 1) (Fin 2) (ZMod 43) × Matrix (Fin 1) (Fin 3) (ZMod 43))
        (Fin 1 → ZMod 43) (BitString 3) (Option (Fin 2 → ℤ)) → Prop}
      {ε : ℕ → Resource → ℝ≥0} {r : Resource},
      Within 0 r (lyubashevskyDirectGuessingImpersonator 1 2 3 43) →
      ε 0 r < (1 / 8 : ℝ≥0) →
      ¬ Game.SuccWithin
        (fun A _ => (lyubashevsky 1 2 3 43 20 3).directAttack (lyubashevskyKeyGen 1 2 3 43 1) A)
        Within ε) ∧
    lyubashevskyGuessingProver.IsPPT encLyubashevskyParams ∧
    (¬ ∀ A : MaliciousProver LyubashevskyParams, A.IsPPT encLyubashevskyParams →
      Negligible fun n => Game.succProbability
        (wordAcceptanceGame lyubashevskyFamily lyubashevskyEncoding
          (testParamsFamily n) (testStmtFamily n) A n)) ∧
    ∀ {Resource : Type} {Within : ℕ → Resource → MaliciousProver LyubashevskyParams → Prop}
      {ε : ℕ → Resource → ℝ≥0} {r : Resource},
      Within 0 r lyubashevskyGuessingProver →
      ε 0 r < (1 / 8 : ℝ≥0) →
      ¬ Game.SuccWithin
        (wordAcceptanceGame lyubashevskyFamily lyubashevskyEncoding testParams (testMatA, testMatT))
        Within ε := by
  have h1 : (1 / 8 : ℝ≥0) ≤ Game.succProbability
      ((lyubashevsky 1 2 3 43 20 3).directAttack (lyubashevskyKeyGen 1 2 3 43 1)
        (lyubashevskyDirectGuessingImpersonator 1 2 3 43)) := by
    simpa [show ((2 ^ 3 : ℝ≥0)⁻¹) = (1 / 8 : ℝ≥0) by norm_num] using
      inv_two_pow_le_succProbability_lyubashevskyDirectAttack 1 2 3 43 20 3 (by decide)
        (lyubashevskyKeyGen 1 2 3 43 1)
  have h2 : ∀ {Resource : Type} {Within : ℕ → Resource →
      Impersonator
        (Matrix (Fin 1) (Fin 2) (ZMod 43) × Matrix (Fin 1) (Fin 3) (ZMod 43))
        (Fin 1 → ZMod 43) (BitString 3) (Option (Fin 2 → ℤ)) → Prop}
      {ε : ℕ → Resource → ℝ≥0} {r : Resource},
      Within 0 r (lyubashevskyDirectGuessingImpersonator 1 2 3 43) →
      ε 0 r < (1 / 8 : ℝ≥0) →
      ¬ Game.SuccWithin
        (fun A _ => (lyubashevsky 1 2 3 43 20 3).directAttack (lyubashevskyKeyGen 1 2 3 43 1) A)
        Within ε := by
    intro _ _ _ r hA hlt
    exact not_succWithin_lyubashevskyDirectAttack_of_guessing 1 2 3 43 20 3 (by decide)
      (lyubashevskyKeyGen 1 2 3 43 1) hA
      (by simpa [show (1 / 8 : ℝ≥0) = (2 ^ 3 : ℝ≥0)⁻¹ by norm_num] using hlt)
  refine ⟨h1, h2, isPPT_lyubashevskyGuessingProver,
    not_forall_ppt_negligible_lyubashevskyWordAcceptanceGame testParamsFamily testStmtFamily
      ⟨3, Filter.Frequently.of_forall fun _ =>
        ⟨by dsimp [testParamsFamily, testParams]; decide, le_rfl⟩⟩, ?_⟩
  intro _ _ _ r hA hlt
  exact not_succWithin_lyubashevskyAcceptance_of_guessing testParams (testMatA, testMatT)
    (by decide) hA
    (by simpa [testParams, show (1 / 8 : ℝ≥0) = (2 ^ 3 : ℝ≥0)⁻¹ by norm_num] using hlt)

/-- Concrete bounded signing availability at `(n, m, k, q, γ, β, η, K) = (1, 2, 3, 43, 20, 3, 1, 3)`
for secret `S = 0`, statement `(testMatA, 0)`, and constant hash `fun _ _ => false`: abort
probability at most `(24 / 41) ^ 3 ≤ 1 / 4`. -/
private theorem lyub_signing_three_attempts_concrete :
    lyubashevskySignBounded 1 2 3 43 20 3 (fun _ => fun _ => false) 3 0 (testMatA, 0) () none ≤
      (1 / 4 : ℝ≥0∞) := by
  have hS : ∀ (i : Fin 2) (j : Fin 3), |(0 : Matrix (Fin 2) (Fin 3) ℤ) i j| ≤ 1 := by simp
  have hle := lyubashevskySignBounded_apply_none_le (n := 1) (m := 2) (k := 3) (q := 43)
    (by decide : 2 * 3 ≤ 20) (by decide : 3 * 1 ≤ 3) hS (testMatA, 0) (fun _ => fun _ => false)
    3 ()
  have hnum : (4 * (2 : ℝ≥0∞) * 3 / (2 * 20 + 1 : ℝ≥0∞)) ^ 3 ≤ (1 / 4 : ℝ≥0∞) := by
    have h41 :
        (4 * (2 : ℝ≥0∞) * 3 / (2 * 20 + 1 : ℝ≥0∞)) ^ 3 = ((24 / 41 : ℝ≥0) ^ 3 : ℝ≥0∞) := by
      have hdiv :
          (4 * (2 : ℝ≥0∞) * 3 / (2 * 20 + 1 : ℝ≥0∞)) = ((24 / 41 : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_div (by norm_num)]
        norm_num
      rw [hdiv, ← ENNReal.coe_pow]
    rw [h41, show (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by norm_num]
    exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by norm_num))
  exact hle.trans hnum

/-- Concrete `2`-query continuation making two random-oracle queries against the simulated signing
result. -/
private def testSignCont (A : Matrix (Fin 1) (Fin 2) (ZMod 43)) (_ : Unit)
    (sig : Option ((Fin 1 → ZMod 43) × (Fin 2 → ℤ))) :
    OracleComp (fun _ : Unit × (Fin 1 → ZMod 43) => BitString 3) Bool := do
  let w := match sig with | some (w, _) => w | none => fun _ => 0
  let c₁ ← OracleComp.query (spec := fun _ : Unit × (Fin 1 → ZMod 43) => BitString 3) ((), w)
  let c₂ ← OracleComp.query (spec := fun _ : Unit × (Fin 1 → ZMod 43) => BitString 3)
    ((), A *ᵥ fun _ => 1)
  return decide (c₁ 0 && c₂ 0)

/-- Concrete `K = 1` visible ROM simulation `Game.IndistinguishableWithin` instantiation at
`(n, m, k, q, η, γ, β) = (1, 2, 3, 43, 1, 20, 3)` witnessed by the explicit `2`-query continuation
`testSignCont` (zero uninstantiated hypotheses, concrete advantage strictly `< 1 / 5 < 1`). -/
private theorem lyub_simulation_indistinguishable_one :
    WithinLyubashevskyContQueries 1 2 3 43 (fun _ => PMF.pure ()) 0 2 testSignCont ∧
    Game.advantage
      (lyubashevskySignAttemptsProgGame 1 2 3 43 20 3 1 (fun _ => PMF.pure ()) (fun _ => 0)
        (fun _ _ => 0) (fun _ => ()) (fun _ => []) testSignCont 0)
      (lyubashevskySignAttemptsSimGame 1 2 3 43 20 3 1 (fun _ => PMF.pure ()) (fun _ _ => 0)
        (fun _ => ()) (fun _ => []) testSignCont 0) ≤ (1 / 5 : ℝ≥0) := by
  have : Fact (Nat.Prime 43) := ⟨by decide⟩
  have hvalid : ∀ (A : Matrix (Fin 1) (Fin 2) (ZMod 43)) (h : Unit),
      h ∈ (PMF.pure ()).support → lyubashevskyRelation (k := 3) 1 0 (A, 0) := by
    intro A _ _
    simp [lyubashevskyRelation]
  have hcont : WithinLyubashevskyContQueries 1 2 3 43 (fun _ => PMF.pure ()) 0 2 testSignCont := by
    intro A _ sig _
    unfold testSignCont
    exact (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
  have hadv := indistinguishableWithin_lyubashevskySignAttempts_le_one 1 2 3 43 1 20 3 1
    (by decide) (by decide) (by decide) le_rfl (fun _ => PMF.pure ()) (fun _ => 0)
    (fun _ _ => 0) hvalid (fun _ => ()) (fun _ => []) 0 2 testSignCont hcont
  have hsqrt : Real.sqrt ((43 : ℝ) ^ 1 / ((2 * 20 + 1 : ℕ) : ℝ) ^ 2) < 7 / 41 := by
    have h43 : Real.sqrt (43 : ℝ) < 7 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    rw [pow_one, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    linarith
  have hadv' :
      Game.advantage
        (lyubashevskySignAttemptsProgGame 1 2 3 43 20 3 1 (fun _ => PMF.pure ()) (fun _ => 0)
          (fun _ _ => 0) (fun _ => ()) (fun _ => []) testSignCont 0)
        (lyubashevskySignAttemptsSimGame 1 2 3 43 20 3 1 (fun _ => PMF.pure ()) (fun _ _ => 0)
          (fun _ => ()) (fun _ => []) testSignCont 0) ≤
        ((2 : ℝ≥0∞) / 43 +
          ENNReal.ofReal
            (Real.sqrt ((43 : ℝ) ^ 1 / ((2 * 20 + 1 : ℕ) : ℝ) ^ 2) / 2)).toNNReal := by
    simpa [Finset.sum_range_one, ENNReal.add_sub_cancel_right ENNReal.one_ne_top] using hadv
  refine ⟨hcont, hadv'.trans (NNReal.coe_le_coe.mp ?_)⟩
  have hreal :
      (((2 : ℝ≥0∞) / 43 +
          ENNReal.ofReal
            (Real.sqrt ((43 : ℝ) ^ 1 / ((2 * 20 + 1 : ℕ) : ℝ) ^ 2) / 2)).toNNReal : ℝ) =
        2 / 43 + Real.sqrt ((43 : ℝ) ^ 1 / ((2 * 20 + 1 : ℕ) : ℝ) ^ 2) / 2 := by
    change ((2 : ℝ≥0∞) / 43 +
        ENNReal.ofReal
          (Real.sqrt ((43 : ℝ) ^ 1 / ((2 * 20 + 1 : ℕ) : ℝ) ^ 2) / 2)).toReal = _
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_div, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by positivity)]
  rw [hreal]
  push_cast
  linarith [hsqrt]

end CslibFrontierTests.Crypto.ConcreteLyubashevskyGuo
