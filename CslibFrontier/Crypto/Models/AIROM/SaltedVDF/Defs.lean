/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Salted Random-Oracle Wesolowski VDF: Definitions, Algebra, and Experiments

Core definitions, completeness, algebraic root-extraction and group-order lemmas, query bounds, and
security games for a salted random-oracle Wesolowski-style Verifiable Delay Function over an
abstract abelian group `G`:

* Evaluation: `vdfEval x t = x ^ (2 ^ t)`.
* Fiat-Shamir prime challenge: `l = lOf (H (a, (x, y, time)))`.
* Proof: `vdfProve x t l = x ^ (2 ^ t / l)`.
* Verification: `vdfVerify x t y pi l = decide (pi ^ l * x ^ (2 ^ t % l) = y)`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedVDF.VdfStatement`, `Cslib.Crypto.AIROM.SaltedVDF.VdfClaim`,
  `Cslib.Crypto.AIROM.SaltedVDF.SaltedVdfDomain`, `Cslib.Crypto.AIROM.SaltedVDF.SaltedVdfOnline`,
  `Cslib.Crypto.AIROM.SaltedVDF.SaltedVdfAdversary`: structured statement/claim records and
  adversary interfaces.
* `Cslib.Crypto.AIROM.SaltedVDF.vdfEval`, `Cslib.Crypto.AIROM.SaltedVDF.vdfProve`,
  `Cslib.Crypto.AIROM.SaltedVDF.vdfVerify`, `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfProve`,
  `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfVerify`: core and salted random-oracle Wesolowski VDF
  evaluation, proving, and verification.
* `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfSoundnessCheck`,
  `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfSoundnessExperiment`,
  `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfSoundnessGame`: adaptive cheating-prover soundness
  experiment and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfDivisorHitCheck`,
  `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfDivisorHitExperiment`,
  `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfDivisorHitGame`: prime-challenge order-divisor hitting
  experiment and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedVDF.plantTargetOracle`, `Cslib.Crypto.AIROM.SaltedVDF.vdfRootStage1`,
  `Cslib.Crypto.AIROM.SaltedVDF.vdfRootStage2`,
  `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfAdaptiveRootGame`: two-stage adaptive-root extraction game
  committing to `u = y * (x ^ (2 ^ t))^-1` before sampling the fresh challenge `lStar`.

## Main results

* `Cslib.Crypto.AIROM.SaltedVDF.vdfVerify_eval`,
  `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfVerify_prove`: exact completeness for all `t, l : Nat`.
* `Cslib.Crypto.AIROM.SaltedVDF.vdfVerify_iff_root`,
  `Cslib.Crypto.AIROM.SaltedVDF.vdf_extract_root`: exact algebraic root-extraction characterization
  `pi ^ l * x ^ (2 ^ t % l) = y <-> (pi * (x ^ (2 ^ t / l))^-1) ^ l = y * (x ^ (2 ^ t))^-1`.
* `Cslib.Crypto.AIROM.SaltedVDF.vdfVerify_eq_eval_of_no_root`,
  `Cslib.Crypto.AIROM.SaltedVDF.vdfVerify_eq_eval_of_card_dvd`,
  `Cslib.Crypto.AIROM.SaltedVDF.vdfVerify_unique_proof`,
  `Cslib.Crypto.AIROM.SaltedVDF.vdf_order_properties`: algebraic order obstructions and proof
  uniqueness.
* `Cslib.Crypto.AIROM.SaltedVDF.card_prime_divisors_le_log2`,
  `Cslib.Crypto.AIROM.SaltedVDF.card_vdfVerify_le_one_of_lt_orderOf`: prime-divisor and
  fixed-claim challenge collision bounds.
* `Cslib.Crypto.AIROM.SaltedVDF.isQueryBounded_saltedVdfSoundnessExperiment`,
  `Cslib.Crypto.AIROM.SaltedVDF.isQueryBounded_saltedVdfDivisorHitExperiment`: experiment query
  bounds (`T + 1`).
-/

namespace Cslib.Crypto.AIROM.SaltedVDF

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Scheme Records and Adversary Types -/

/-- A Wesolowski VDF statement `(x, y, time)` hashed with the public salt to derive the Fiat-Shamir
challenge. -/
public structure VdfStatement (G Time : Type) where
  /-- Base group element `x`. -/
  x : G
  /-- Claimed VDF output `y`. -/
  y : G
  /-- Encoded delay parameter `time`. -/
  time : Time
  deriving DecidableEq

/-- Equivalence between `VdfStatement G Time` and `G x (G x Time)` for `Fintype` transport. -/
@[expose] public def VdfStatement.equivProd (G Time : Type) :
    VdfStatement G Time ≃ G × G × Time where
  toFun s := (s.x, s.y, s.time)
  invFun
    | (x, y, time) => ⟨x, y, time⟩
  left_inv
    | ⟨_, _, _⟩ => rfl
  right_inv
    | (_, _, _) => rfl

public instance {G Time : Type} [Fintype G] [Fintype Time] : Fintype (VdfStatement G Time) :=
  Fintype.ofEquiv (G × G × Time) (VdfStatement.equivProd G Time).symm

/-- A cheating or honest prover's VDF output carrying a statement `stmt` and Wesolowski proof
`proof`. -/
public structure VdfClaim (G Time : Type) where
  /-- Statement `(x, y, time)` being proved. -/
  stmt : VdfStatement G Time
  /-- Wesolowski proof `pi = x ^ (2 ^ t / l)`. -/
  proof : G
  deriving DecidableEq

/-- Random oracle domain `Salt x VdfStatement G Time` for the salted Wesolowski VDF. -/
public abbrev SaltedVdfDomain (Salt G Time : Type) : Type :=
  Salt × VdfStatement G Time

/-- Online adversary for salted Wesolowski VDF games: receives public salt `a` and outputs a
`VdfClaim G Time`. -/
public abbrev SaltedVdfOnline (Salt G Time Chall : Type) : Type :=
  Salt → ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) (VdfClaim G Time)

/-- `(S, T)`-`AI-ROM` adversary for salted Wesolowski VDF games. -/
public abbrev SaltedVdfAdversary (Salt G Time Chall : Type) (S : ℕ) : Type :=
  AIROMAdversary (SaltedVdfDomain Salt G Time) Chall S Salt (VdfClaim G Time)

/-! ### Wesolowski VDF Operations and Algebraic Lemmas -/

/-- Wesolowski VDF evaluation `x ^ (2 ^ t)`. -/
@[expose] public def vdfEval {G : Type} [Monoid G] (x : G) (t : ℕ) : G :=
  x ^ (2 ^ t)

/-- Wesolowski VDF proof `x ^ (2 ^ t / l)` for challenge `l`. -/
@[expose] public def vdfProve {G : Type} [Monoid G] (x : G) (t l : ℕ) : G :=
  x ^ (2 ^ t / l)

/-- Wesolowski VDF verification `pi ^ l * x ^ (2 ^ t % l) = y` for challenge `l`. -/
@[expose] public def vdfVerify {G : Type} [Monoid G] [DecidableEq G]
    (x : G) (t : ℕ) (y π : G) (l : ℕ) : Bool :=
  decide (π ^ l * x ^ (2 ^ t % l) = y)

/-- Salted random-oracle Wesolowski VDF evaluation and proof generation under oracle `H` and public
salt `a`. -/
@[expose] public def saltedVdfProve {Salt G Time Chall : Type} [Monoid G]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (H : SaltedVdfDomain Salt G Time → Chall)
    (a : Salt) (x : G) (time : Time) : VdfClaim G Time :=
  let y := vdfEval x (steps time)
  let l := lOf (H (a, ⟨x, y, time⟩))
  ⟨⟨x, y, time⟩, vdfProve x (steps time) l⟩

/-- Salted random-oracle Wesolowski VDF verification under oracle `H` and public salt `a`. -/
@[expose] public def saltedVdfVerify {Salt G Time Chall : Type} [Monoid G] [DecidableEq G]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (H : SaltedVdfDomain Salt G Time → Chall)
    (a : Salt) (claim : VdfClaim G Time) : Bool :=
  vdfVerify claim.stmt.x (steps claim.stmt.time) claim.stmt.y claim.proof
    (lOf (H (a, claim.stmt)))

/-- **Exact Completeness.** Honest Wesolowski evaluation and proving always pass verification, for
all `t, l : Nat` (including `l = 0`). -/
@[simp] public theorem vdfVerify_eval {G : Type} [Monoid G] [DecidableEq G]
    (x : G) (t l : ℕ) :
    vdfVerify x t (vdfEval x t) (vdfProve x t l) l = true := by
  simp only [vdfVerify, vdfEval, vdfProve, decide_eq_true_eq, ← pow_mul, ← pow_add,
    mul_comm (2 ^ t / l) l, Nat.div_add_mod]

/-- **Salted RO Completeness.** Honest salted Wesolowski proofs always pass `saltedVdfVerify`. -/
@[simp] public theorem saltedVdfVerify_prove {Salt G Time Chall : Type} [Monoid G] [DecidableEq G]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (H : SaltedVdfDomain Salt G Time → Chall)
    (a : Salt) (x : G) (time : Time) :
    saltedVdfVerify steps lOf H a (saltedVdfProve steps lOf H a x time) = true :=
  vdfVerify_eval x (steps time) _

/-- **Exact Algebraic Root-Extraction Identity.** In any commutative group `G`, Wesolowski
verification holds iff `pi * (x ^ (2 ^ t / l))^-1` is an `l`-th root of `y * (x ^ (2 ^ t))^-1`.
Valid for all `t, l : Nat` (including `l = 0`). -/
public theorem vdfVerify_iff_root {G : Type} [CommGroup G] [DecidableEq G]
    (x y π : G) (t l : ℕ) :
    vdfVerify x t y π l = true ↔
      (π * (vdfProve x t l)⁻¹) ^ l = y * (vdfEval x t)⁻¹ := by
  have hsplit : vdfEval x t = (vdfProve x t l) ^ l * x ^ (2 ^ t % l) := by
    simp only [vdfEval, vdfProve, ← pow_mul, ← pow_add, mul_comm (2 ^ t / l) l, Nat.div_add_mod]
  simp only [vdfVerify, decide_eq_true_eq, mul_pow, inv_pow, hsplit, mul_inv]
  constructor
  · intro h
    rw [← h, mul_assoc, mul_left_comm (x ^ (2 ^ t % l)), mul_inv_cancel, mul_one]
  · intro h
    have hmul := congrArg (· * (vdfProve x t l) ^ l * x ^ (2 ^ t % l)) h
    have hlhs : π ^ l * ((vdfProve x t l) ^ l)⁻¹ * (vdfProve x t l) ^ l * x ^ (2 ^ t % l) =
        π ^ l * x ^ (2 ^ t % l) := by
      rw [inv_mul_cancel_right]
    have hrhs : y * (((vdfProve x t l) ^ l)⁻¹ * (x ^ (2 ^ t % l))⁻¹) * (vdfProve x t l) ^ l *
        x ^ (2 ^ t % l) = y := by
      rw [mul_assoc y, mul_assoc (((vdfProve x t l) ^ l)⁻¹), mul_comm ((x ^ (2 ^ t % l))⁻¹),
        ← mul_assoc (((vdfProve x t l) ^ l)⁻¹), inv_mul_cancel, one_mul, inv_mul_cancel_right]
    rw [hlhs, hrhs] at hmul
    exact hmul

/-- **Algebraic Root Extraction.** Whenever a cheating prover outputs `y != vdfEval x t` and a
verifying proof `pi` for challenge `l`, the extracted element `w = pi * (vdfProve x t l)^-1` is a
nontrivial `l`-th root of the nontrivial group element `u = y * (vdfEval x t)^-1`, and `l != 0`. -/
public theorem vdf_extract_root {G : Type} [CommGroup G] [DecidableEq G]
    {x y π : G} {t l : ℕ} (hne : y ≠ vdfEval x t) (hver : vdfVerify x t y π l = true) :
    let u := y * (vdfEval x t)⁻¹
    let w := π * (vdfProve x t l)⁻¹
    u ≠ 1 ∧ w ≠ 1 ∧ l ≠ 0 ∧ w ^ l = u := by
  intro u w
  have hu : u ≠ 1 := fun h => hne (mul_inv_eq_one.mp h)
  have hpow : w ^ l = u := (vdfVerify_iff_root x y π t l).mp hver
  have hw : w ≠ 1 := fun h => hu (by rw [← hpow, h, one_pow])
  have hl : l ≠ 0 := fun h => hu (by rw [← hpow, h, pow_zero])
  exact ⟨hu, hw, hl, hpow⟩

/-- If `y * (vdfEval x t)^-1` admits no `l`-th root in `G`, verification forces
`y = vdfEval x t`. -/
public theorem vdfVerify_eq_eval_of_no_root {G : Type} [CommGroup G] [DecidableEq G]
    {x y π : G} {t l : ℕ} (hno : ∀ w : G, w ^ l ≠ y * (vdfEval x t)⁻¹)
    (hver : vdfVerify x t y π l = true) :
    y = vdfEval x t :=
  by_contra fun hne =>
    let ⟨_, _, _, hpow⟩ := vdf_extract_root hne hver
    hno _ hpow

/-- If `|G| | l`, every `l`-th power in `G` is `1`, so verification forces `y = vdfEval x t`. -/
public theorem vdfVerify_eq_eval_of_card_dvd {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    {x y π : G} {t l : ℕ} (hdvd : Fintype.card G ∣ l)
    (hver : vdfVerify x t y π l = true) :
    y = vdfEval x t := by
  by_contra hne
  obtain ⟨hu, _, _, hpow⟩ := vdf_extract_root hne hver
  obtain ⟨k, rfl⟩ := hdvd
  rw [pow_mul, pow_card_eq_one, one_pow] at hpow
  exact hu hpow.symm

/-- **Proof Uniqueness for Coprime Challenges.** Whenever `Nat.Coprime l |G|` (in particular for
any prime `l` not dividing `|G|`), at most one proof `pi` verifies for any `(x, t, y)`. -/
public theorem vdfVerify_unique_proof {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    {x y π₁ π₂ : G} {t l : ℕ} (hcop : Nat.Coprime l (Fintype.card G))
    (h₁ : vdfVerify x t y π₁ l = true) (h₂ : vdfVerify x t y π₂ l = true) :
    π₁ = π₂ := by
  have hr₁ := (vdfVerify_iff_root x y π₁ t l).mp h₁
  have hr₂ := (vdfVerify_iff_root x y π₂ t l).mp h₂
  have hpow : (π₁ * π₂⁻¹) ^ l = 1 := by
    rw [mul_pow, inv_pow, mul_inv_eq_one]
    have hmul := hr₁.trans hr₂.symm
    rw [mul_pow, mul_pow] at hmul
    exact mul_right_cancel hmul
  have hdvd : orderOf (π₁ * π₂⁻¹) ∣ Nat.gcd l (Fintype.card G) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow) orderOf_dvd_card
  rw [hcop.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at hdvd
  exact mul_inv_eq_one.mp hdvd

/-- Order properties of the extracted root `w` and discrepancy `u = y * (vdfEval x t)^-1`:
`orderOf w` cannot divide `l`, and `orderOf u` divides `orderOf w`. -/
public theorem vdf_order_properties {G : Type} [CommGroup G] [DecidableEq G]
    {x y π : G} {t l : ℕ} (hne : y ≠ vdfEval x t) (hver : vdfVerify x t y π l = true) :
    let u := y * (vdfEval x t)⁻¹
    let w := π * (vdfProve x t l)⁻¹
    ¬ (orderOf w ∣ l) ∧ orderOf u ∣ orderOf w := by
  intro u w
  obtain ⟨hu, _, _, hpow⟩ := vdf_extract_root hne hver
  refine ⟨fun hdvd => hu (hpow.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hdvd)), ?_⟩
  change orderOf (y * (vdfEval x t)⁻¹) ∣ orderOf (π * (vdfProve x t l)⁻¹)
  rw [← hpow]
  exact orderOf_pow_dvd l

/-- In a finite group of prime order `p`, every non-identity element has order `p`. -/
public theorem orderOf_eq_card_of_prime {G : Type} [Group G] [Fintype G]
    (hp : Nat.Prime (Fintype.card G)) {g : G} (hg : g ≠ 1) :
    orderOf g = Fintype.card G :=
  (hp.eq_one_or_self_of_dvd _ orderOf_dvd_card).resolve_left (fun h => hg (orderOf_eq_one_iff.mp h))

/-- **Prime-Divisor Counting Bound.** For an injective map `lOf : Chall -> Nat` into primes and any
`1 <= m`, at most `Nat.log 2 m` challenges satisfy `lOf c | m`. -/
public theorem card_prime_divisors_le_log2 {Chall : Type} [Fintype Chall]
    (lOf : Chall → ℕ) (hinj : Function.Injective lOf) (hprime : ∀ c, (lOf c).Prime)
    {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter fun c : Chall => lOf c ∣ m).card ≤ Nat.log 2 m := by
  set S : Finset Chall := Finset.univ.filter fun c => lOf c ∣ m
  set P : Finset ℕ := S.image lOf
  have hcard : P.card = S.card := Finset.card_image_of_injective S hinj
  have hdvd : (∏ p ∈ P, p) ∣ m :=
    Finset.prod_primes_dvd m
      (fun p hp => by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hp
        exact (hprime c).prime)
      (fun p hp => by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
        exact (Finset.mem_filter.mp hc).2)
  have hprod_le : ∏ p ∈ P, p ≤ m := Nat.le_of_dvd hm hdvd
  have hpow_le : 2 ^ S.card ≤ ∏ p ∈ P, p := by
    calc 2 ^ S.card = ∏ _p ∈ P, 2 := by rw [Finset.prod_const, hcard]
      _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod fun p hp => by
          obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hp
          exact (hprime c).two_le
  exact Nat.le_log_of_pow_le Nat.one_lt_two (hpow_le.trans hprod_le)

/-- **Fixed-Claim Pre-Challenge Collision Bound.** If `2 ^ t < lOf c < orderOf g` for every
challenge `c` and every non-identity `g : G`, and `lOf` is injective, then any fixed cheating
claim `(x, y, t, pi)` with `y != vdfEval x t` passes `vdfVerify` for at most one challenge `c`. -/
public theorem card_vdfVerify_le_one_of_lt_orderOf {G Chall : Type}
    [CommGroup G] [DecidableEq G] [Fintype Chall]
    (lOf : Chall → ℕ) (hinj : Function.Injective lOf)
    {x y π : G} {t : ℕ} (hne : y ≠ vdfEval x t)
    (hgt : ∀ c : Chall, 2 ^ t < lOf c)
    (hlt : ∀ g : G, g ≠ 1 → ∀ c : Chall, lOf c < orderOf g) :
    (Finset.univ.filter fun c : Chall => vdfVerify x t y π (lOf c) = true).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => ?_
  have hv₁ : vdfVerify x t y π (lOf c₁) = true := (Finset.mem_filter.mp hc₁).2
  have hv₂ : vdfVerify x t y π (lOf c₂) = true := (Finset.mem_filter.mp hc₂).2
  have hq (c : Chall) : vdfProve x t (lOf c) = 1 := by
    simp [vdfProve, Nat.div_eq_of_lt (hgt c)]
  have hp₁ : π ^ lOf c₁ = y * (vdfEval x t)⁻¹ := by
    simpa [hq c₁] using (vdfVerify_iff_root x y π t (lOf c₁)).mp hv₁
  have hp₂ : π ^ lOf c₂ = y * (vdfEval x t)⁻¹ := by
    simpa [hq c₂] using (vdfVerify_iff_root x y π t (lOf c₂)).mp hv₂
  have hπ : π ≠ 1 := fun h => by
    have ⟨hu, _, _, _⟩ := vdf_extract_root hne hv₁
    rw [h, one_pow] at hp₁
    exact hu hp₁.symm
  have hord_lt (a b : Chall) (hab : lOf a < lOf b) (ha : π ^ lOf a = y * (vdfEval x t)⁻¹)
      (hb : π ^ lOf b = y * (vdfEval x t)⁻¹) : False := by
    have hdiff : π ^ (lOf b - lOf a) = 1 := by
      have heq : π ^ (lOf b - lOf a) * π ^ lOf a = 1 * π ^ lOf a := by
        rw [← pow_add, Nat.sub_add_cancel hab.le, one_mul, hb, ha]
      exact mul_right_cancel heq
    have hdvd : orderOf π ∣ (lOf b - lOf a) := orderOf_dvd_of_pow_eq_one hdiff
    have hle : orderOf π ≤ lOf b - lOf a := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hdvd
    have hltb : lOf b < orderOf π := hlt π hπ b
    omega
  by_contra hne_c
  rcases lt_or_gt_of_ne (fun h => hne_c (hinj h)) with hlt12 | hgt12
  · exact hord_lt c₁ c₂ hlt12 hp₁ hp₂
  · exact hord_lt c₂ c₁ hgt12 hp₂ hp₁

/-! ### Adaptive Soundness, Prime-Divisor, and Adaptive-Root Experiments -/

/-- Single-salt adaptive soundness check: run `p` to obtain `claim`, query the Fiat-Shamir
challenge `c <- H (a, claim.stmt)`, and accept iff `claim.stmt.y != vdfEval claim.stmt.x (steps t)`
and `vdfVerify` returns `true`. -/
@[expose] public noncomputable def saltedVdfSoundnessCheck {Salt G Time Chall : Type}
    [Monoid G] [DecidableEq G] (steps : Time → ℕ) (lOf : Chall → ℕ) (a : Salt)
    (p : ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) (VdfClaim G Time)) :
    ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) Bool := do
  let claim ← p
  let c ← ProbOracleComp.query (a, claim.stmt)
  let t := steps claim.stmt.time
  return decide (claim.stmt.y ≠ vdfEval claim.stmt.x t ∧
    vdfVerify claim.stmt.x t claim.stmt.y claim.proof (lOf c) = true)

/-- Adaptive soundness experiment for salted Wesolowski VDF: samples uniform public salt `a <- Salt`
and runs `saltedVdfSoundnessCheck steps lOf a (B a)`. -/
@[expose] public noncomputable def saltedVdfSoundnessExperiment {Salt G Time Chall : Type}
    [Fintype Salt] [Nonempty Salt] [Monoid G] [DecidableEq G]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (B : SaltedVdfOnline Salt G Time Chall) :
    ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedVdfSoundnessCheck steps lOf a (B a)

/-- The `AI-ROM` adaptive soundness game for salted Wesolowski VDF. -/
@[expose] public noncomputable def saltedVdfSoundnessGame {Salt G Time Chall : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Monoid G] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time]
    [Fintype Chall] [Nonempty Chall] {S : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ) (A : SaltedVdfAdversary Salt G Time Chall S) : Game :=
  airomGame (saltedVdfSoundnessExperiment steps lOf) A

/-- Single-salt prime-divisor hitting check: accepts iff `claim.stmt.y != vdfEval claim.stmt.x t`
and the Fiat-Shamir challenge `lOf (H (a, claim.stmt))` divides
`orderOf (claim.stmt.y * (vdfEval claim.stmt.x t)^-1)`. -/
@[expose] public noncomputable def saltedVdfDivisorHitCheck {Salt G Time Chall : Type}
    [CommGroup G] [DecidableEq G] (steps : Time → ℕ) (lOf : Chall → ℕ) (a : Salt)
    (p : ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) (VdfClaim G Time)) :
    ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) Bool := do
  let claim ← p
  let c ← ProbOracleComp.query (a, claim.stmt)
  let t := steps claim.stmt.time
  return decide (claim.stmt.y ≠ vdfEval claim.stmt.x t ∧
    lOf c ∣ orderOf (claim.stmt.y * (vdfEval claim.stmt.x t)⁻¹))

/-- Prime-challenge order-divisor hitting experiment for salted Wesolowski VDF. -/
@[expose] public noncomputable def saltedVdfDivisorHitExperiment {Salt G Time Chall : Type}
    [Fintype Salt] [Nonempty Salt] [CommGroup G] [DecidableEq G]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (B : SaltedVdfOnline Salt G Time Chall) :
    ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedVdfDivisorHitCheck steps lOf a (B a)

/-- The `AI-ROM` prime-challenge order-divisor hitting game for salted Wesolowski VDF. -/
@[expose] public noncomputable def saltedVdfDivisorHitGame {Salt G Time Chall : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time]
    [Fintype Chall] [Nonempty Chall] {S : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ) (A : SaltedVdfAdversary Salt G Time Chall S) : Game :=
  airomGame (saltedVdfDivisorHitExperiment steps lOf) A

/-- `saltedVdfSoundnessExperiment` lifts a `T`-query prover to a `(T + 1)`-query experiment. -/
public theorem isQueryBounded_saltedVdfSoundnessExperiment {Salt G Time Chall : Type}
    [Fintype Salt] [Nonempty Salt] [Monoid G] [DecidableEq G] {T : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    {B : SaltedVdfOnline Salt G Time Chall} (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedVdfSoundnessExperiment steps lOf B).IsQueryBounded (T + 1) := by
  unfold saltedVdfSoundnessExperiment saltedVdfSoundnessCheck
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (hB a).bind fun claim =>
      (IsQueryBounded.query (a, claim.stmt)).bind fun _ => .pure _ 0).mono (by omega)

/-- `saltedVdfDivisorHitExperiment` lifts a `T`-query prover to a `(T + 1)`-query experiment. -/
public theorem isQueryBounded_saltedVdfDivisorHitExperiment {Salt G Time Chall : Type}
    [Fintype Salt] [Nonempty Salt] [CommGroup G] [DecidableEq G] {T : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    {B : SaltedVdfOnline Salt G Time Chall} (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedVdfDivisorHitExperiment steps lOf B).IsQueryBounded (T + 1) := by
  unfold saltedVdfDivisorHitExperiment saltedVdfDivisorHitCheck
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (hB a).bind fun claim =>
      (IsQueryBounded.query (a, claim.stmt)).bind fun _ => .pure _ 0).mono (by omega)

/-! ### Two-Stage Adaptive-Root Extraction Game -/

/-- Deterministic oracle answering `H0` off salt `a`, `lStar` at `(a, sTarget)`, and `h` elsewhere
on salt `a`. -/
@[expose] public def plantTargetOracle {Salt G Time Chall : Type}
    [DecidableEq Salt] [DecidableEq G] [DecidableEq Time]
    (a : Salt) (H0 : SaltedVdfDomain Salt G Time → Chall)
    (h : VdfStatement G Time → Chall) (sTarget : VdfStatement G Time) (lStar : Chall) :
    SaltedVdfDomain Salt G Time → Chall :=
  fun q =>
    let (a', s') := q
    if a' ≠ a then H0 (a', s') else if s' = sTarget then lStar else h s'

/-- Stage 1 of the two-stage Wesolowski adaptive-root game: runs `p` against `H0` off salt `a` and
`h` on salt `a` until either the `targetIdx`-th distinct fresh salt-`a` query `(a, s)` arrives
(pausing before any challenge `lStar` is sampled) or `p` returns an unqueried `claim` when
`seen.length = targetIdx`. Returns `none` if `targetIdx` is not reached. -/
@[expose] public def vdfRootStage1 {Salt G Time Chall : Type}
    [DecidableEq Salt] [DecidableEq G] [DecidableEq Time]
    (a : Salt) (H0 : SaltedVdfDomain Salt G Time → Chall)
    (h : VdfStatement G Time → Chall) (targetIdx : ℕ) :
    ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) (VdfClaim G Time) →
    List (VdfStatement G Time) →
    ProbComp (Option (VdfStatement G Time × (Chall → ProbComp (VdfClaim G Time))))
  | .pure claim, seen =>
    if claim.stmt ∉ seen ∧ seen.length = targetIdx then
      pure (some (claim.stmt, fun _ => pure claim))
    else pure none
  | .liftBind q cont, seen =>
    match q with
    | .inl n => ProbComp.unifFin n >>= fun c => vdfRootStage1 a H0 h targetIdx (cont c) seen
    | .inr (a', s) =>
      if a' ≠ a then vdfRootStage1 a H0 h targetIdx (cont (H0 (a', s))) seen
      else if s ∈ seen then vdfRootStage1 a H0 h targetIdx (cont (h s)) seen
      else if seen.length = targetIdx then
        pure (some (s, fun lStar =>
          ProbOracleComp.run (cont lStar) fun q' => pure (plantTargetOracle a H0 h s lStar q')))
      else vdfRootStage1 a H0 h targetIdx (cont (h s)) (seen ++ [s])

/-- Stage 2 of the two-stage Wesolowski adaptive-root game: given Stage 1's committed statement `s`
(which fixes `u = s.y * (vdfEval s.x (steps s.time))^-1`) and continuation `resume`, samples an
independent uniform challenge `lStar <- Chall`, runs `claim <- resume lStar`, extracts
`w = claim.proof * (vdfProve s.x (steps s.time) (lOf lStar))^-1`, and accepts iff
`u != 1 /\ w ^ (lOf lStar) = u`. -/
@[expose] public noncomputable def vdfRootStage2 {G Time Chall : Type}
    [CommGroup G] [DecidableEq G] [Fintype Chall] [Nonempty Chall]
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    (out : Option (VdfStatement G Time × (Chall → ProbComp (VdfClaim G Time)))) :
    ProbComp Bool :=
  match out with
  | none => pure false
  | some (s, resume) => do
    let lStar ← $ᵗ Chall
    let claim ← resume lStar
    let t := steps s.time
    let u := s.y * (vdfEval s.x t)⁻¹
    let w := claim.proof * (vdfProve s.x t (lOf lStar))⁻¹
    return decide (u ≠ 1 ∧ w ^ (lOf lStar) = u)

/-- Two-stage adaptive-root extraction game for salted Wesolowski VDF: samples uniform salt
`a <- Salt`, base oracle `H0 <- O.toPMF`, fresh salt-`a` slice `h <- uniformOracle`, and uniform
target query index `idx <- Fin (T + 1)`, runs Stage 1 (`vdfRootStage1`) to commit to a statement
`s` before `lStar` exists, and evaluates Stage 2 (`vdfRootStage2`) against fresh `lStar <- Chall`.
Carries no adversary efficiency class or inverter efficiency witness, so bounding it directly is a
reduction step rather than a standalone adaptive-root hardness assumption. -/
@[expose] public noncomputable def saltedVdfAdaptiveRootGame {Salt G Time Chall : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time]
    [Fintype Chall] [Nonempty Chall] {P : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ) (T : ℕ)
    (O : BitFixingOracle (SaltedVdfDomain Salt G Time) Chall P)
    (B : SaltedVdfOnline Salt G Time Chall) : Game :=
  (PMF.uniformOfFintype Salt).bind fun a =>
    O.toPMF.bind fun H0 =>
      (uniformOracle (VdfStatement G Time) Chall).bind fun h =>
        (PMF.uniformOfFintype (Fin (T + 1))).bind fun idx =>
          ProbComp.eval (vdfRootStage1 a H0 h idx.val (B a) [] >>= vdfRootStage2 steps lOf)

/-- Sanity and non-vacuity formula: a constant adversary outputting `claim` succeeds in
`saltedVdfAdaptiveRootGame` with probability `((T + 1) * |Chall|)^-1 * |{c | root succeeds}|`. -/
public theorem succProbability_saltedVdfAdaptiveRootGame_const {Salt G Time Chall : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time]
    [Fintype Chall] [Nonempty Chall] {P T : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    (O : BitFixingOracle (SaltedVdfDomain Salt G Time) Chall P) (claim : VdfClaim G Time) :
    (Game.succProbability (saltedVdfAdaptiveRootGame steps lOf T O
      fun _ => pure claim) : ℝ) =
      (((Finset.univ.filter fun c : Chall =>
        let t := steps claim.stmt.time
        let u := claim.stmt.y * (vdfEval claim.stmt.x t)⁻¹
        let w := claim.proof * (vdfProve claim.stmt.x t (lOf c))⁻¹
        u ≠ 1 ∧ w ^ (lOf c) = u).card : ℕ) : ℝ) /
        (((T + 1 : ℕ) : ℝ) * (Fintype.card Chall : ℝ)) := by
  let t := steps claim.stmt.time
  let u := claim.stmt.y * (vdfEval claim.stmt.x t)⁻¹
  let ok (c : Chall) : Prop :=
    u ≠ 1 ∧ (claim.proof * (vdfProve claim.stmt.x t (lOf c))⁻¹) ^ lOf c = u
  have hinner (a : Salt) (H0 : SaltedVdfDomain Salt G Time → Chall)
      (h : VdfStatement G Time → Chall) :
      ((PMF.uniformOfFintype (Fin (T + 1))).bind fun idx =>
        ProbComp.eval (vdfRootStage1 a H0 h idx.val (pure claim) [] >>= vdfRootStage2 steps lOf))
        true = ((T + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          ((Finset.univ.filter fun c : Chall => ok c).card : ℝ≥0∞) *
          (Fintype.card Chall : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (0 : Fin (T + 1))]
    · have hst1 : vdfRootStage1 a H0 h 0 (pure claim) [] =
          pure (some (claim.stmt, fun _ => pure claim)) := by
        change vdfRootStage1 a H0 h 0 (.pure claim) [] = _
        simp [vdfRootStage1]
      rw [Fin.val_zero, hst1, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, vdfRootStage2, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply, tsum_fintype,
        pure_bind, eq_comm (a := true), decide_eq_true_eq, ← Finset.mul_sum, Finset.sum_boole]
      rw [mul_left_comm, mul_comm ((Fintype.card Chall : ℝ≥0∞)⁻¹)]
    · intro idx _ hne
      have hval : idx.val ≠ 0 := fun h0 => hne (Fin.ext h0)
      have hst1 : vdfRootStage1 a H0 h idx.val (pure claim) [] = pure none := by
        change vdfRootStage1 a H0 h idx.val (.pure claim) [] = _
        simp [vdfRootStage1, Ne.symm hval]
      rw [hst1, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      simp [vdfRootStage2, ProbComp.eval_pure]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hgame : saltedVdfAdaptiveRootGame steps lOf T O (fun _ => pure claim) true =
      ((T + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun c : Chall => ok c).card : ℝ≥0∞) *
        (Fintype.card Chall : ℝ≥0∞)⁻¹ := by
    unfold saltedVdfAdaptiveRootGame
    simp only [PMF.bind_apply, hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, hgame, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  ring

end Cslib.Crypto.AIROM.SaltedVDF
