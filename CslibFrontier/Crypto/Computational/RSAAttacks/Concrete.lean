/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RSAAttacks
public import CslibFrontier.Crypto.Computational.RSAUnitInversion
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.NthRoot.Defs

/-!
# Concrete security of plain RSA attacks and factoring-to-RSA reductions

Concrete `Game.SuccWithin` transfers across the factoring / totient / key-recovery / RSA inversion
hierarchy of `CslibFrontier/Crypto/Computational/RSAAttacks.lean`, paired with certified strict-PPT
attacks refuting concrete security below `1` for three classical plain-RSA failure modes:

* **Hierarchy `Game.SuccWithin` transfers (#5285, #11120):** Resource-indexed step helpers for
  `factorToTotient`, `totientToFactor`, `totientToKeyRecovery`, `keyRecoveryToRSA`, and
  `factorToRSA` (`modulusFactoring_succWithin_of_totient`, `totient_succWithin_of_modulusFactoring`,
  `totient_succWithin_of_rsaKeyRecovery`, `rsaKeyRecovery_succWithin_of_rsaInversion`,
  `modulusFactoring_succWithin_of_rsaInversion`). Each preserves uniform strict PPT via the
  certificates in `RSAAttacks.lean` and leaves computing an explicit concrete step polynomial
  for those wrapper machines outside this module.
* **(a) Small-message / unpadded low-exponent root attack (`smallMsgRootInverter`):** When `m < M n`
  satisfies `M n ^ e ≤ N`, `rsaEval N e m = m ^ e` without modular reduction. The strict-PPT
  inverter `smallMsgRootInverter e` computes `Nat.nthRoot e y % N`, wins
  `smallMsgRsaInversionGame` with probability `1`
  (`succProbability_smallMsgRsaInversionGame`), and refutes `Game.SuccWithin` below `1` over
  arbitrary `{Within}` (`not_smallMsgRsaInversion_succWithin_lt`).
* **(b) Common-modulus / coprime-exponent attack (`commonModulusAttacker`):** Given `(pk₁, e₂)`
  with `Nat.Coprime pk₁.e e₂` and two ciphertexts `(c₁, c₂)` of a uniform unit `x`, Shamir's
  `commonRoot` recovers `x` in strict PPT (`isPPTOn_commonModulusAttacker`) with probability `1`
  (`succProbability_commonModulusGame`), refuting `Game.SuccWithin` below `1`
  (`not_commonModulus_succWithin_lt`).
* **(c) Known-totient factoring and RSA inversion (`knownTotientFactorer`,
  `knownTotientRsaInverter`):** Given `φ(N)`, `factorOfTotient` factors `N` and `BinaryGcd.modInv`
  with `rsaInvert` inverts RSA in strict PPT with probability `1`, refuting `Game.SuccWithin` below
  `1` (`not_knownTotientFactoring_succWithin_lt`, `not_knownTotientRsaInversion_succWithin_lt`).
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete `Game.SuccWithin` hierarchy transfers -/

/-- Step transfer (#5285, #11120): concrete `totientGame` security transfers to
`modulusFactoringGame` on `(gen ·).map RSADesc.modulus` via `factorToTotient` (strict PPT by
`isPPTOn_factorToTotient`). Leaves explicit step bounds for `factorToTotient` outside this
helper. -/
theorem modulusFactoring_succWithin_of_totient {SourceResource TargetResource : Type*}
    {gen : RSAGen}
    {SourceWithin : ℕ → SourceResource → (ℕ → ℕ → ProbComp ℕ) → Prop}
    {TargetWithin : ℕ → TargetResource → (ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsource : Game.SuccWithin (totientGame gen) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r F, TargetWithin n r F →
      SourceWithin n (mapRes n r) (factorToTotient F)) :
    Game.SuccWithin (modulusFactoringGame fun k => (gen k).map RSADesc.modulus) TargetWithin
      (fun n r => ε n (mapRes n r)) := by
  simpa only [one_mul, add_zero] using
    hsource.of_reduction factorToTotient mapRes (fun _ _ => 1) (fun _ _ => 0) hwithin
      fun n _ F _ => by
        rw [totientGame_factorToTotient]
        simp only [one_mul, add_zero, le_rfl]

/-- Step transfer (#5285, #11120): concrete `modulusFactoringGame` security transfers to
`totientGame` via `totientToFactor` (`isPPTOn_totientToFactor`). -/
theorem totient_succWithin_of_modulusFactoring {SourceResource TargetResource : Type*}
    {gen : RSAGen}
    {SourceWithin : ℕ → SourceResource → (ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop}
    {TargetWithin : ℕ → TargetResource → (ℕ → ℕ → ProbComp ℕ) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsource : Game.SuccWithin (modulusFactoringGame fun k => (gen k).map RSADesc.modulus)
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r T, TargetWithin n r T →
      SourceWithin n (mapRes n r) (totientToFactor T)) :
    Game.SuccWithin (totientGame gen) TargetWithin (fun n r => ε n (mapRes n r)) := by
  simpa only [one_mul, add_zero] using
    hsource.of_reduction totientToFactor mapRes (fun _ _ => 1) (fun _ _ => 0) hwithin
      fun n _ T _ => by
        simpa only [one_mul, add_zero] using succProbability_totientGame_le gen T n

/-- Step transfer (#5285, #11120): concrete `rsaKeyRecoveryGame` security transfers to
`totientGame` via `totientToKeyRecovery` (`isPPTOn_totientToKeyRecovery`). -/
theorem totient_succWithin_of_rsaKeyRecovery {SourceResource TargetResource : Type*}
    {gen : RSAGen}
    {SourceWithin : ℕ → SourceResource → (ℕ → RSAPublicKey → ProbComp ℕ) → Prop}
    {TargetWithin : ℕ → TargetResource → (ℕ → ℕ → ProbComp ℕ) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsource : Game.SuccWithin (rsaKeyRecoveryGame gen) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r T, TargetWithin n r T →
      SourceWithin n (mapRes n r) (totientToKeyRecovery T)) :
    Game.SuccWithin (totientGame gen) TargetWithin (fun n r => ε n (mapRes n r)) := by
  simpa only [one_mul, add_zero] using
    hsource.of_reduction totientToKeyRecovery mapRes (fun _ _ => 1) (fun _ _ => 0) hwithin
      fun n _ T _ => by
        simpa only [one_mul, add_zero] using
          succProbability_totientGame_le_rsaKeyRecoveryGame gen T n

/-- Step transfer (#5285, #11120): concrete `rsaInversionGame` security transfers to
`rsaKeyRecoveryGame` via `keyRecoveryToRSA` (`isPPT_keyRecoveryToRSA`). -/
theorem rsaKeyRecovery_succWithin_of_rsaInversion {SourceResource TargetResource : Type*}
    {gen : RSAGen}
    {SourceWithin : ℕ → SourceResource → RSAInverter → Prop}
    {TargetWithin : ℕ → TargetResource → (ℕ → RSAPublicKey → ProbComp ℕ) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsource : Game.SuccWithin (rsaInversionGame gen) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r K, TargetWithin n r K →
      SourceWithin n (mapRes n r) (keyRecoveryToRSA K)) :
    Game.SuccWithin (rsaKeyRecoveryGame gen) TargetWithin (fun n r => ε n (mapRes n r)) := by
  simpa only [one_mul, add_zero] using
    hsource.of_reduction keyRecoveryToRSA mapRes (fun _ _ => 1) (fun _ _ => 0) hwithin
      fun n _ K _ => by
        simpa only [one_mul, add_zero] using succProbability_rsaKeyRecoveryGame_le gen K n

/-- Step transfer (#5285, #11120): concrete `rsaInversionGame` security transfers to
`modulusFactoringGame` on `(gen ·).map RSADesc.modulus` via `factorToRSA` (`isPPT_factorToRSA`). -/
theorem modulusFactoring_succWithin_of_rsaInversion {SourceResource TargetResource : Type*}
    {gen : RSAGen}
    {SourceWithin : ℕ → SourceResource → RSAInverter → Prop}
    {TargetWithin : ℕ → TargetResource → (ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsource : Game.SuccWithin (rsaInversionGame gen) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r F, TargetWithin n r F →
      SourceWithin n (mapRes n r) (factorToRSA F)) :
    Game.SuccWithin (modulusFactoringGame fun k => (gen k).map RSADesc.modulus) TargetWithin
      (fun n r => ε n (mapRes n r)) := by
  simpa only [one_mul, add_zero] using
    hsource.of_reduction factorToRSA mapRes (fun _ _ => 1) (fun _ _ => 0) hwithin
      fun n _ F _ => by
        simpa only [one_mul, add_zero] using
          succProbability_modulusFactoringGame_le_rsaInversionGame gen F n

/-! ### (a) Small-message / unpadded low-exponent root attack -/

/-- RSA inversion experiment for short messages drawn uniformly from `Fin (msgBound n)`. -/
noncomputable def smallMsgRsaInversionGame (gen : RSAGen) (msgBound : ℕ → ℕ)
    [∀ n, NeZero (msgBound n)] (A : RSAInverter) (n : ℕ) : Game := do
  let desc ← gen n
  let m ← PMF.uniformOfFintype (Fin (msgBound n))
  let x : Fin desc.modulus := ⟨(m : ℕ) % desc.modulus, Nat.mod_lt _ desc.modulus_pos⟩
  let x' ← ProbComp.eval (A n desc.publicKey (desc.publicKey.eval x))
  return decide (x' = x)

/-- Unpadded small-message root attacker for public exponent `e`: computes the integer `e`-th
root `Nat.nthRoot e y % N`. -/
def smallMsgRootInverter (e : ℕ) : RSAInverter := fun _ pk y =>
  pure ⟨Nat.nthRoot e y % pk.N, Nat.mod_lt _ y.pos⟩

/-- `smallMsgRootInverter e` is uniform strict PPT for any fixed exponent `e`. -/
theorem isPPT_smallMsgRootInverter (e : ℕ) : (smallMsgRootInverter e).IsPPT := by
  have hroot : ComputableInPolyTime
      (fun x : RSAInput => Nat.nthRoot e x.challenge % x.publicKey.N) encRSAInput encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_nthRoot' (ComputableInPolyTime.const e)
        (RSAInput.computableInPolyTime_challenge_val (by fun_prop)))
      (by fun_prop)
  refine (hroot.isPPTOn).congr fun x => ?_
  simp [smallMsgRootInverter]

/-- Whenever `msgBound n ^ e ≤ desc.modulus` (`0 < e`, `desc.e = e`) across `(gen n).support`,
`smallMsgRootInverter e` wins `smallMsgRsaInversionGame` with probability `1`. -/
theorem succProbability_smallMsgRsaInversionGame (gen : RSAGen) (msgBound : ℕ → ℕ)
    [∀ n, NeZero (msgBound n)] (e n : ℕ)
    (hsmall : ∀ desc ∈ (gen n).support,
      desc.e = e ∧ 0 < e ∧ msgBound n ^ e ≤ desc.modulus) :
    Game.succProbability
      (smallMsgRsaInversionGame gen msgBound (smallMsgRootInverter e) n) = 1 := by
  have hgame :
      smallMsgRsaInversionGame gen msgBound (smallMsgRootInverter e) n = PMF.pure true := by
    rw [smallMsgRsaInversionGame, ← PMF.bind_const (gen n) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun desc hdesc => ?_
    rcases hsmall desc hdesc with ⟨rfl, hepos, hpow⟩
    rw [← PMF.bind_const (PMF.uniformOfFintype (Fin (msgBound n))) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun m _ => ?_
    have hm_pow : (m : ℕ) ^ desc.e < desc.modulus :=
      lt_of_lt_of_le (Nat.pow_lt_pow_left m.isLt hepos.ne') hpow
    have hm_lt : (m : ℕ) < desc.modulus :=
      lt_of_le_of_lt (Nat.le_self_pow hepos.ne' _) hm_pow
    have heval : rsaEval desc.modulus desc.e ((m : ℕ) % desc.modulus) = (m : ℕ) ^ desc.e := by
      rw [Nat.mod_eq_of_lt hm_lt, rsaEval_eq_pow_of_pow_lt hm_pow]
    have hroot : Nat.nthRoot desc.e ((m : ℕ) ^ desc.e) = (m : ℕ) :=
      Nat.nthRoot_pow hepos.ne' (m : ℕ)
    have hfin : (⟨Nat.nthRoot desc.e (rsaEval desc.modulus desc.e ((m : ℕ) % desc.modulus)) %
        desc.modulus, Nat.mod_lt _ desc.modulus_pos⟩ : Fin desc.modulus) =
        ⟨(m : ℕ) % desc.modulus, Nat.mod_lt _ desc.modulus_pos⟩ :=
      Fin.ext (by dsimp only; rw [heval, hroot, Nat.mod_eq_of_lt hm_lt])
    simp only [smallMsgRootInverter, RSAPublicKey.val_eval, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
    rw [hfin]
    simp only [decide_true]
  rw [hgame]
  simp [Game.succProbability]

/-- Refutes any concrete `smallMsgRsaInversionGame` bound `< 1` over arbitrary `{Within}`
admitting `smallMsgRootInverter e`. -/
theorem not_smallMsgRsaInversion_succWithin_lt {Resource : Type*}
    {gen : RSAGen} {msgBound : ℕ → ℕ} [∀ n, NeZero (msgBound n)]
    {Within : ℕ → Resource → RSAInverter → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource) (e : ℕ)
    (hsmall : ∀ desc ∈ (gen n).support,
      desc.e = e ∧ 0 < e ∧ msgBound n ^ e ≤ desc.modulus)
    (hw : Within n r (smallMsgRootInverter e)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (smallMsgRsaInversionGame gen msgBound) Within ε := by
  intro hsec
  have h1 := succProbability_smallMsgRsaInversionGame gen msgBound e n hsmall
  exact absurd ((h1.symm.le).trans (hsec n r _ hw)) (not_le_of_gt hε)

/-! ### (b) Common-modulus / coprime-exponent attack -/

/-- Common-modulus RSA experiment: sample `(desc, e₂) ← gen n` and a uniform unit `x` modulo `N`,
give `(desc.publicKey, e₂, rsaEval N e₁ x, rsaEval N e₂ x)` to `A`, and accept when `A` returns
`x.val`. -/
noncomputable def commonModulusGame (gen : ℕ → PMF (RSADesc × ℕ))
    (A : ℕ → RSAPublicKey → ℕ → ℕ → ℕ → ProbComp ℕ) (n : ℕ) : Game := do
  let p ← gen n
  let x ← PMF.uniformOfFintype (ZMod p.1.modulus)ˣ
  let m' ← ProbComp.eval (A n p.1.publicKey p.2
    (rsaEval p.1.modulus p.1.e (p.1.unitResidue x))
    (rsaEval p.1.modulus p.2 (p.1.unitResidue x)))
  return decide (m' = p.1.unitResidue x)

/-- Shamir's trick as an explicit common-modulus attacker `commonRoot N e₂ e₁ c₁ c₂`. -/
def commonModulusAttacker : ℕ → RSAPublicKey → ℕ → ℕ → ℕ → ProbComp ℕ :=
  fun _ pk e₂ c₁ c₂ => pure (commonRoot pk.N e₂ pk.e c₁ c₂)

/-- `commonModulusAttacker` is uniform strict PPT. -/
theorem isPPTOn_commonModulusAttacker :
    IsPPTOn (encProd encUnary (encProd encRSAPublicKey (encProd encNat (encProd encNat encNat))))
      encNat (fun x => commonModulusAttacker x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  have hroot : ComputableInPolyTime
      (fun x : ℕ × RSAPublicKey × ℕ × ℕ × ℕ =>
        commonRoot x.2.1.N x.2.2.1 x.2.1.e x.2.2.2.1 x.2.2.2.2)
      (encProd encUnary (encProd encRSAPublicKey (encProd encNat (encProd encNat encNat))))
      encNat :=
    computableInPolyTime_commonRoot (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)
  exact hroot.isPPTOn.congr fun _ => by simp [commonModulusAttacker]

/-- Whenever `Nat.Coprime desc.e e₂` across `(gen n).support`, `commonModulusAttacker` wins
`commonModulusGame` with probability `1`. -/
theorem succProbability_commonModulusGame (gen : ℕ → PMF (RSADesc × ℕ)) (n : ℕ)
    (hcop : ∀ p ∈ (gen n).support, Nat.Coprime p.1.e p.2) :
    Game.succProbability (commonModulusGame gen commonModulusAttacker n) = 1 := by
  have hgame : commonModulusGame gen commonModulusAttacker n = PMF.pure true := by
    rw [commonModulusGame, ← PMF.bind_const (gen n) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun p hp => ?_
    rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod p.1.modulus)ˣ) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    have hunit : Nat.Coprime (p.1.unitResidue x : ℕ) p.1.modulus :=
      (p.1.mem_range_unitResidue_iff _).mp ⟨x, rfl⟩
    have hrec : commonRoot p.1.modulus p.2 p.1.e
        (rsaEval p.1.modulus p.1.e (p.1.unitResidue x))
        (rsaEval p.1.modulus p.2 (p.1.unitResidue x)) = (p.1.unitResidue x : ℕ) :=
      (commonRoot_rsaEval (hcop p hp) hunit).trans (Nat.mod_eq_of_lt (p.1.unitResidue x).isLt)
    simp only [commonModulusAttacker, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_bind, hrec, decide_true]
  rw [hgame]
  simp [Game.succProbability]

/-- Refutes any concrete `commonModulusGame` bound `< 1` over arbitrary `{Within}` admitting
`commonModulusAttacker`. -/
theorem not_commonModulus_succWithin_lt {Resource : Type*}
    {gen : ℕ → PMF (RSADesc × ℕ)}
    {Within : ℕ → Resource → (ℕ → RSAPublicKey → ℕ → ℕ → ℕ → ProbComp ℕ) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hcop : ∀ p ∈ (gen n).support, Nat.Coprime p.1.e p.2)
    (hw : Within n r commonModulusAttacker) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (commonModulusGame gen) Within ε := by
  intro hsec
  have h1 := succProbability_commonModulusGame gen n hcop
  exact absurd ((h1.symm.le).trans (hsec n r _ hw)) (not_le_of_gt hε)

/-! ### (c) Known-totient factoring and RSA inversion attacks -/

/-- Factoring experiment with leaked Euler totient `φ(N)`. -/
noncomputable def knownTotientFactoringGame (gen : RSAGen)
    (A : ℕ → ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) : Game := do
  let desc ← gen n
  let ab ← ProbComp.eval (A n desc.modulus desc.totient)
  return decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = desc.modulus)

/-- RSA inversion experiment with leaked Euler totient `φ(N)`. -/
noncomputable def knownTotientRsaInversionGame (gen : RSAGen)
    (A : ℕ → RSAPublicKey → ℕ → ℕ → ProbComp ℕ) (n : ℕ) : Game := do
  let desc ← gen n
  let x ← PMF.uniformOfFintype (Fin desc.modulus)
  let x' ← ProbComp.eval (A n desc.publicKey desc.totient (desc.publicKey.eval x))
  return decide (x' = x)

/-- Attacker that factors `N` from `(N, φ(N))` via `factorOfTotient`. -/
def knownTotientFactorer : ℕ → ℕ → ℕ → ProbComp (ℕ × ℕ) :=
  fun _ N φ => pure (factorOfTotient N φ)

/-- `knownTotientFactorer` is uniform strict PPT. -/
theorem isPPTOn_knownTotientFactorer :
    IsPPTOn (encProd encUnary (encProd encNat encNat)) (encProd encNat encNat)
      (fun x => knownTotientFactorer x.1 x.2.1 x.2.2) := by
  let encIn := encProd encUnary (encProd encNat encNat)
  have hN : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => x.2.1) encIn encNat := by fun_prop
  have hphi : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => x.2.2) encIn encNat := by fun_prop
  exact (computableInPolyTime_factorOfTotient hN hphi).isPPTOn.congr fun _ => by
    simp [knownTotientFactorer]

/-- `knownTotientFactorer` wins `knownTotientFactoringGame` with probability `1`. -/
theorem succProbability_knownTotientFactoringGame (gen : RSAGen) (n : ℕ) :
    Game.succProbability (knownTotientFactoringGame gen knownTotientFactorer n) = 1 := by
  have hgame : knownTotientFactoringGame gen knownTotientFactorer n = PMF.pure true := by
    rw [knownTotientFactoringGame, ← PMF.bind_const (gen n) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun desc _ => ?_
    simp only [knownTotientFactorer, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_bind, desc.factorOfTotient_eq,
      lt_max_of_lt_left desc.hp.one_lt, lt_min desc.hp.one_lt desc.hq.one_lt,
      max_mul_min desc.p desc.q, and_self, decide_true]
  rw [hgame]
  simp [Game.succProbability]

/-- Refutes any concrete `knownTotientFactoringGame` bound `< 1` over arbitrary `{Within}` admitting
`knownTotientFactorer`. -/
theorem not_knownTotientFactoring_succWithin_lt {Resource : Type*}
    {gen : RSAGen} {Within : ℕ → Resource → (ℕ → ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r knownTotientFactorer) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (knownTotientFactoringGame gen) Within ε := by
  intro hsec
  have h1 := succProbability_knownTotientFactoringGame gen n
  exact absurd ((h1.symm.le).trans (hsec n r _ hw)) (not_le_of_gt hε)

/-- RSA inverter that recovers `d' = modInv pk.e φ` and returns `rsaInvert pk.N d' y` (returning
`0` when `pk.N = 0`). -/
def knownTotientRsaInverter : ℕ → RSAPublicKey → ℕ → ℕ → ProbComp ℕ :=
  fun _ pk φ y =>
    if pk.N = 0 then pure 0 else pure (rsaInvert pk.N (BinaryGcd.modInv pk.e φ) y)

/-- `knownTotientRsaInverter` is uniform strict PPT. -/
theorem isPPTOn_knownTotientRsaInverter :
    IsPPTOn
      (encProd encUnary (encProd encRSAPublicKey (encProd encNat encNat)))
      encNat (fun x => knownTotientRsaInverter x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let encIn := encProd encUnary (encProd encRSAPublicKey (encProd encNat encNat))
  have hN : ComputableInPolyTime
      (fun x : ℕ × RSAPublicKey × ℕ × ℕ => x.2.1.N) encIn encNat := by fun_prop
  have he : ComputableInPolyTime
      (fun x : ℕ × RSAPublicKey × ℕ × ℕ => x.2.1.e) encIn encNat := by fun_prop
  have hphi : ComputableInPolyTime
      (fun x : ℕ × RSAPublicKey × ℕ × ℕ => x.2.2.1) encIn encNat := by fun_prop
  have hy : ComputableInPolyTime
      (fun x : ℕ × RSAPublicKey × ℕ × ℕ => x.2.2.2) encIn encNat := by fun_prop
  have hcond : ComputableInPolyTime
      (fun x : ℕ × RSAPublicKey × ℕ × ℕ => decide (x.2.1.N = 0)) encIn encBool :=
    ComputableInPolyTime.decide_eq' hN (ComputableInPolyTime.const 0)
  have hNpos : ComputableInPolyTime
      (fun x : ℕ × RSAPublicKey × ℕ × ℕ => if x.2.1.N = 0 then 1 else x.2.1.N)
      encIn encNat :=
    ComputableInPolyTime.ite_decide hcond (ComputableInPolyTime.const 1) hN
  have hinv := computableInPolyTime_rsaInvert hNpos (ComputableInPolyTime.binary_modInv' he hphi) hy
    fun x => by split_ifs <;> omega
  have hprog : ComputableInPolyTime
      (fun x : ℕ × RSAPublicKey × ℕ × ℕ =>
        if x.2.1.N = 0 then 0
        else rsaInvert (if x.2.1.N = 0 then 1 else x.2.1.N) (BinaryGcd.modInv x.2.1.e x.2.2.1)
          x.2.2.2)
      encIn encNat :=
    ComputableInPolyTime.ite_decide hcond (ComputableInPolyTime.const 0) hinv
  refine hprog.isPPTOn.congr fun x => ?_
  by_cases hz : x.2.1.N = 0
  · simp [knownTotientRsaInverter, hz]
  · simp [knownTotientRsaInverter, hz]

/-- `knownTotientRsaInverter` wins `knownTotientRsaInversionGame` with probability `1`. -/
theorem succProbability_knownTotientRsaInversionGame (gen : RSAGen) (n : ℕ) :
    Game.succProbability (knownTotientRsaInversionGame gen knownTotientRsaInverter n) = 1 := by
  have hgame : knownTotientRsaInversionGame gen knownTotientRsaInverter n = PMF.pure true := by
    rw [knownTotientRsaInversionGame, ← PMF.bind_const (gen n) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun desc _ => ?_
    rw [← PMF.bind_const (PMF.uniformOfFintype (Fin desc.modulus)) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    let desc' : RSADesc :=
      { desc with
        d := BinaryGcd.modInv desc.e desc.totient
        hed := BinaryGcd.mul_modInv_modEq_one (lt_trans zero_lt_one desc.totient_gt_one) desc.he }
    have hrec : rsaInvert desc.modulus (BinaryGcd.modInv desc.e desc.totient)
        (rsaEval desc.modulus desc.e x) = (x : ℕ) :=
      rsaInvert_rsaEval desc' x.isLt
    simp only [knownTotientRsaInverter, desc.modulus_pos.ne', ↓reduceIte, RSAPublicKey.val_eval,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, hrec,
      decide_true]
  rw [hgame]
  simp [Game.succProbability]

/-- Refutes any concrete `knownTotientRsaInversionGame` bound `< 1` over arbitrary `{Within}`
admitting `knownTotientRsaInverter`. -/
theorem not_knownTotientRsaInversion_succWithin_lt {Resource : Type*}
    {gen : RSAGen}
    {Within : ℕ → Resource → (ℕ → RSAPublicKey → ℕ → ℕ → ProbComp ℕ) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r knownTotientRsaInverter) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (knownTotientRsaInversionGame gen) Within ε := by
  intro hsec
  have h1 := succProbability_knownTotientRsaInversionGame gen n
  exact absurd ((h1.symm.le).trans (hsec n r _ hw)) (not_le_of_gt hε)

end Cslib.Crypto
