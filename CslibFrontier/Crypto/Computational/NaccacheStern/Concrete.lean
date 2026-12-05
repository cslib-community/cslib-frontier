/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.NaccacheStern
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete security reductions and attacks for Naccache–Stern encryption

This module equips fixed-modulus Naccache–Stern encryption
(`CslibFrontier/Crypto/Computational/NaccacheStern.lean`, Naccache and Stern, CCS 1998) with
game-level `Game.IndistinguishableWithin` reductions and concrete non-vacuity attacks:

* **`σ`-residuosity to IND-CPA reduction**: `nsCpaToSigmaRes` reduces Naccache–Stern IND-CPA over
  plaintexts `< msgModulus (s κ)` (`nsCpaGame`) to the higher composite residuosity problem modulo
  `p κ * q κ` (`nsSigmaResRealGame` vs. `nsSigmaResRandomGame`), yielding the conditional step
  helper `nsCpa_indistinguishableWithin_of_reduction_le` (`adv ≤ 2 * ε` for arbitrary
  `{Resource, Within}`).
* **Full-totient `σ`-residuosity cofactor attack**: given `totientVal (p κ) (q κ)`,
  `cofactorDistinguisher` tests `y ^ (φ / σ) = 1` and achieves concrete `σ`-residuosity
  distinguishing advantage at least `1 - (msgModulus (s κ) : ℝ≥0)⁻¹`
  (`one_sub_inv_le_advantage_nsSigmaRes_cofactor`).
* **`1`-query IND-CCA2 (post-challenge decryption query) malleability attack**:
  `nsMalleabilityAdversary` multiplies the challenge ciphertext by `g κ` and queries the decryption
  oracle once (`NsCcaQueryWithin`), breaking `nsCcaGame` with exact advantage `1`
  (`not_nsCca_indistinguishableWithin`).

## Scope and honest security caveats

* The CPA bound is a game-level `Game.IndistinguishableWithin` reduction step over caller-supplied
  `Within` / `SrcWithin` resource predicates and explicit admissibility transport `hwithin`; it
  does not prove uniform machine-time bounds or `IsPPT` certificates (`#5285`, `#11120`).
* Moduli and public keys `(p κ, q κ, s κ, g κ)` are deterministic parameter sequences indexed by
  the security parameter `κ : ℕ`, matching `NaccacheStern.lean`.

## Main definitions

* `Cslib.Crypto.NaccacheStern.NsCpaChoice`: challenge plaintext pair and saved adversary state.
* `Cslib.Crypto.NaccacheStern.NsCpaAdversary`: two-stage Naccache–Stern CPA adversary.
* `Cslib.Crypto.NaccacheStern.nsCpaGame`: concrete Naccache–Stern IND-CPA game enforcing
  `msg₀ < msgModulus (s κ) ∧ msg₁ < msgModulus (s κ)`.
* `Cslib.Crypto.NaccacheStern.nsSigmaResRealGame`,
  `Cslib.Crypto.NaccacheStern.nsSigmaResRandomGame`: `σ`-residuosity real and random games modulo
  `p κ * q κ`.
* `Cslib.Crypto.NaccacheStern.nsCpaToSigmaRes`: CPA-to-`σ`-residuosity distinguisher reduction.
* `Cslib.Crypto.NaccacheStern.cofactorDistinguisher`: `σ`-residuosity trapdoor distinguisher
  testing `y ^ (φ / σ) = 1`.
* `Cslib.Crypto.NaccacheStern.NsDecOracleSpec`, `Cslib.Crypto.NaccacheStern.NsCcaAdversary`,
  `Cslib.Crypto.NaccacheStern.NsCcaQueryWithin`, `Cslib.Crypto.NaccacheStern.nsDecOracle`,
  `Cslib.Crypto.NaccacheStern.nsCcaGame`, `Cslib.Crypto.NaccacheStern.nsMalleabilityAdversary`:
  concrete IND-CCA2 oracle game, query-budget predicate, and `1`-query malleability adversary.

## Main results

* `Cslib.Crypto.NaccacheStern.eval_nsSigmaResRealGame_nsCpaToSigmaRes`: real `σ`-residuosity
  world of `nsCpaToSigmaRes` equals `nsCpaGame`.
* `Cslib.Crypto.NaccacheStern.eval_nsSigmaResRandomGame_nsCpaToSigmaRes_eq`: random
  `σ`-residuosity world of `nsCpaToSigmaRes` is independent of the challenge bit.
* `Cslib.Crypto.NaccacheStern.nsCpa_indistinguishableWithin_of_reduction_le`: conditional
  concrete reduction step helper from `σ`-residuosity to Naccache–Stern IND-CPA.
* `Cslib.Crypto.NaccacheStern.one_sub_inv_le_advantage_nsSigmaRes_cofactor`: concrete
  `1 - (msgModulus (s κ) : ℝ≥0)⁻¹` advantage lower bound for `cofactorDistinguisher`.
* `Cslib.Crypto.NaccacheStern.nsMalleabilityAdversary_guess_isQueryBounded`: `1`-query bound for
  `nsMalleabilityAdversary`.
* `Cslib.Crypto.NaccacheStern.advantage_nsCca_malleability_eq_one`,
  `Cslib.Crypto.NaccacheStern.not_nsCca_indistinguishableWithin`: unconditional `1`-query IND-CCA2
  (post-challenge decryption query) malleability break with advantage `1`.

## References

* D. Naccache and J. Stern, *A New Public Key Cryptosystem Based on Higher Residues*, CCS 1998.
-/

@[expose] public section

namespace Cslib.Crypto.NaccacheStern

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Two-stage IND-CPA game and `σ`-residuosity reduction -/

/-- Challenge plaintext pair `(msg₀, msg₁)` and saved state returned by stage 1 of a
Naccache–Stern IND-CPA or IND-CCA adversary. -/
structure NsCpaChoice (State : Type) : Type where
  /-- Left plaintext as a natural number (valid when `< msgModulus (s κ)`). -/
  msg₀ : ℕ
  /-- Right plaintext as a natural number (valid when `< msgModulus (s κ)`). -/
  msg₁ : ℕ
  /-- State passed from `choose` to `guess`. -/
  state : State

/-- Two-stage IND-CPA adversary against Naccache–Stern encryption for modulus families `(p, q)`. -/
structure NsCpaAdversary (p q : ℕ → ℕ) (State : Type) : Type where
  /-- Stage 1 selects challenge plaintexts and outputs a saved state. -/
  choose : (κ : ℕ) → ProbComp (NsCpaChoice State)
  /-- Stage 2 receives the saved state and challenge ciphertext and guesses the challenge bit. -/
  guess : (κ : ℕ) → State → (ZMod (p κ * q κ))ˣ → ProbComp Bool

/-- Concrete Naccache–Stern IND-CPA game with fixed challenge bit `b : Bool`, returning `false`
when either chosen message is `≥ msgModulus (s κ)`. -/
noncomputable def nsCpaGame (p q : ℕ → ℕ) {len : ℕ → ℕ} (s : (κ : ℕ) → Fin (len κ) → ℕ)
    (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ) [∀ κ, NeZero (p κ * q κ)] {State : Type}
    (b : Bool) (adv : NsCpaAdversary p q State) (κ : ℕ) : Game :=
  ProbComp.eval do
    let choice ← adv.choose κ
    if choice.msg₀ < msgModulus (s κ) && choice.msg₁ < msgModulus (s κ) then
      let c ← encProb (p κ) (q κ) (s κ) (g κ) (bif b then choice.msg₁ else choice.msg₀)
      adv.guess κ choice.state c
    else
      pure false

/-- Higher `σ`-residuosity real game at parameter `κ`: gives the distinguisher
`r ^ msgModulus (s κ)` for a uniform `r : (ZMod (p κ * q κ))ˣ`. -/
noncomputable def nsSigmaResRealGame (p q : ℕ → ℕ) {len : ℕ → ℕ}
    (s : (κ : ℕ) → Fin (len κ) → ℕ) [∀ κ, NeZero (p κ * q κ)]
    (dist : (κ : ℕ) → (ZMod (p κ * q κ))ˣ → ProbComp Bool) (κ : ℕ) : Game :=
  ProbComp.eval do
    let r ← ProbComp.uniform (ZMod (p κ * q κ))ˣ
    dist κ (r ^ msgModulus (s κ))

/-- Higher `σ`-residuosity random game at parameter `κ`: gives the distinguisher a uniform unit
`y : (ZMod (p κ * q κ))ˣ`. -/
noncomputable def nsSigmaResRandomGame (p q : ℕ → ℕ) [∀ κ, NeZero (p κ * q κ)]
    (dist : (κ : ℕ) → (ZMod (p κ * q κ))ˣ → ProbComp Bool) (κ : ℕ) : Game :=
  ProbComp.eval do
    let y ← ProbComp.uniform (ZMod (p κ * q κ))ˣ
    dist κ y

/-- Reduction mapping a Naccache–Stern IND-CPA adversary `adv` and challenge bit `b` to a
`σ`-residuosity distinguisher modulo `p κ * q κ`. -/
noncomputable def nsCpaToSigmaRes (p q : ℕ → ℕ) {len : ℕ → ℕ} (s : (κ : ℕ) → Fin (len κ) → ℕ)
    (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ) {State : Type} (b : Bool)
    (adv : NsCpaAdversary p q State) (κ : ℕ) (y : (ZMod (p κ * q κ))ˣ) : ProbComp Bool := do
  let choice ← adv.choose κ
  if choice.msg₀ < msgModulus (s κ) && choice.msg₁ < msgModulus (s κ) then
    adv.guess κ choice.state (g κ ^ (bif b then choice.msg₁ else choice.msg₀) * y)
  else
    pure false

/-- In the real `σ`-residuosity game, `nsCpaToSigmaRes p q s g b adv` has the exact law of
`nsCpaGame p q s g b adv`. -/
theorem eval_nsSigmaResRealGame_nsCpaToSigmaRes (p q : ℕ → ℕ) {len : ℕ → ℕ}
    (s : (κ : ℕ) → Fin (len κ) → ℕ) (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ)
    [∀ κ, NeZero (p κ * q κ)] {State : Type} (b : Bool) (adv : NsCpaAdversary p q State)
    (κ : ℕ) :
    nsSigmaResRealGame p q s (nsCpaToSigmaRes p q s g b adv) κ = nsCpaGame p q s g b adv κ := by
  simp only [nsSigmaResRealGame, nsCpaGame, nsCpaToSigmaRes, encProb, rerand,
    ProbComp.eval_bind, ProbComp.eval_uniform, bind_assoc, pure_bind]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : (choice.msg₀ < msgModulus (s κ) && choice.msg₁ < msgModulus (s κ)) = true
  · simp only [hv, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]

/-- In the random `σ`-residuosity game, `nsCpaToSigmaRes p q s g b adv` is independent of the
challenge bit `b`. -/
theorem eval_nsSigmaResRandomGame_nsCpaToSigmaRes_eq (p q : ℕ → ℕ) {len : ℕ → ℕ}
    (s : (κ : ℕ) → Fin (len κ) → ℕ) (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ)
    [∀ κ, NeZero (p κ * q κ)] {State : Type} (adv : NsCpaAdversary p q State) (κ : ℕ) :
    nsSigmaResRandomGame p q (nsCpaToSigmaRes p q s g false adv) κ =
      nsSigmaResRandomGame p q (nsCpaToSigmaRes p q s g true adv) κ := by
  have uniform_eq : ∀ b : Bool,
      nsSigmaResRandomGame p q (nsCpaToSigmaRes p q s g b adv) κ =
        (ProbComp.eval (adv.choose κ)).bind fun choice =>
          if choice.msg₀ < msgModulus (s κ) && choice.msg₁ < msgModulus (s κ) then
            (PMF.uniformOfFintype (ZMod (p κ * q κ))ˣ).bind fun u =>
              ProbComp.eval (adv.guess κ choice.state u)
          else
            PMF.pure false := by
    intro b
    simp only [nsSigmaResRandomGame, nsCpaToSigmaRes, ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun choice => ?_)
    by_cases hv : (choice.msg₀ < msgModulus (s κ) && choice.msg₁ < msgModulus (s κ)) = true
    · simp only [hv, ↓reduceIte]
      relabel_uniform (Equiv.mulLeft (g κ ^ (bif b then choice.msg₁ else choice.msg₀))) with u
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]
  rw [uniform_eq false, uniform_eq true]

/-- Conditional concrete reduction step helper (see `#5285`, `#11120`): transfers concrete
`σ`-residuosity `Game.IndistinguishableWithin` security to Naccache–Stern IND-CPA with factor `2`
loss over caller-supplied resource predicates `Within` and `SrcWithin`. Does not construct uniform
machine-time bounds or `IsPPT` certificates for `nsCpaToSigmaRes`. -/
theorem nsCpa_indistinguishableWithin_of_reduction_le
    {State : Type} {Resource SrcResource : Type*} {p q : ℕ → ℕ} {len : ℕ → ℕ}
    {s : (κ : ℕ) → Fin (len κ) → ℕ} {g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ}
    [∀ κ, NeZero (p κ * q κ)]
    {Within : ℕ → Resource → NsCpaAdversary p q State → Prop}
    {SrcWithin : ℕ → SrcResource → ((κ : ℕ) → (ZMod (p κ * q κ))ˣ → ProbComp Bool) → Prop}
    {ε : ℕ → SrcResource → ℝ≥0}
    (hres : Game.IndistinguishableWithin (nsSigmaResRealGame p q s)
      (nsSigmaResRandomGame p q) SrcWithin ε)
    (mapRes : ℕ → Resource → SrcResource)
    (hwithin : ∀ κ r adv b, Within κ r adv →
      SrcWithin κ (mapRes κ r) (nsCpaToSigmaRes p q s g b adv)) :
    Game.IndistinguishableWithin (nsCpaGame p q s g false) (nsCpaGame p q s g true) Within
      (fun κ r => 2 * ε κ (mapRes κ r)) := by
  intro κ r adv hw
  have h0 := hres κ (mapRes κ r) (nsCpaToSigmaRes p q s g false adv) (hwithin κ r adv false hw)
  have h1 := hres κ (mapRes κ r) (nsCpaToSigmaRes p q s g true adv) (hwithin κ r adv true hw)
  rw [eval_nsSigmaResRealGame_nsCpaToSigmaRes] at h0 h1
  have htri :
      Game.advantage (nsCpaGame p q s g false adv κ) (nsCpaGame p q s g true adv κ) ≤
        Game.advantage (nsCpaGame p q s g false adv κ)
          (nsSigmaResRandomGame p q (nsCpaToSigmaRes p q s g false adv) κ) +
        Game.advantage (nsCpaGame p q s g true adv κ)
          (nsSigmaResRandomGame p q (nsCpaToSigmaRes p q s g true adv) κ) := by
    refine (Game.advantage_triangle _
      (nsSigmaResRandomGame p q (nsCpaToSigmaRes p q s g false adv) κ) _).trans ?_
    rw [eval_nsSigmaResRandomGame_nsCpaToSigmaRes_eq,
      Game.advantage_comm (nsSigmaResRandomGame p q _ κ)]
  exact htri.trans ((add_le_add h0 h1).trans_eq (two_mul _).symm)

/-! ### Unconditional `σ`-residuosity cofactor trapdoor attack -/

/-- Trapdoor `σ`-residuosity distinguisher testing `y ^ (totientVal (p κ) (q κ) / msgModulus (s κ))
= 1`. -/
def cofactorDistinguisher (p q : ℕ → ℕ) {len : ℕ → ℕ} (s : (κ : ℕ) → Fin (len κ) → ℕ)
    (κ : ℕ) (y : (ZMod (p κ * q κ))ˣ) : ProbComp Bool :=
  pure (decide (y ^ (totientVal (p κ) (q κ) / msgModulus (s κ)) = 1))

private theorem msgModulus_pos_of_valid {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (p * q))ˣ}
    (hkey : ValidKey p q k s g) : 0 < msgModulus s := by
  unfold msgModulus
  refine List.prod_pos fun m hm => ?_
  simp only [List.mem_map] at hm
  obtain ⟨i, _, rfl⟩ := hm
  exact (hkey.s_prime i).pos

private theorem card_pow_cofactor_eq_one_mul_le {p q k : ℕ} {s : Fin k → ℕ}
    {g : (ZMod (p * q))ˣ} (hkey : ValidKey p q k s g) :
    let _ : NeZero (p * q) := ⟨Nat.mul_ne_zero hkey.p_prime.ne_zero hkey.q_prime.ne_zero⟩
    msgModulus s *
        Fintype.card { y : (ZMod (p * q))ˣ // y ^ (totientVal p q / msgModulus s) = 1 } ≤
      Fintype.card (ZMod (p * q))ˣ := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hkey.p_prime.ne_zero hkey.q_prime.ne_zero⟩
  let cof : ℕ := totientVal p q / msgModulus s
  let f : Fin (msgModulus s) × { y : (ZMod (p * q))ˣ // y ^ cof = 1 } → (ZMod (p * q))ˣ :=
    fun ⟨i, ⟨y, _⟩⟩ => g ^ (i : ℕ) * y
  have hf : Function.Injective f := by
    rintro ⟨i₁, ⟨y₁, hy₁⟩⟩ ⟨i₂, ⟨y₂, hy₂⟩⟩ heq
    have hpow : (g ^ cof) ^ (i₁ : ℕ) = (g ^ cof) ^ (i₂ : ℕ) := by
      calc (g ^ cof) ^ (i₁ : ℕ)
          = (g ^ (i₁ : ℕ)) ^ cof * y₁ ^ cof := by
              rw [← pow_mul, mul_comm cof, pow_mul, hy₁, mul_one]
        _ = (g ^ (i₁ : ℕ) * y₁) ^ cof := by rw [mul_pow]
        _ = (g ^ (i₂ : ℕ) * y₂) ^ cof := congrArg (· ^ cof) heq
        _ = (g ^ cof) ^ (i₂ : ℕ) := by
              rw [mul_pow, hy₂, mul_one, ← pow_mul, mul_comm _ cof, pow_mul]
    have hi_of : ∀ a b : Fin (msgModulus s), (a : ℕ) ≤ (b : ℕ) →
        (g ^ cof) ^ (a : ℕ) = (g ^ cof) ^ (b : ℕ) → a = b := by
      intro a b hle hab
      have hsub : (g ^ cof) ^ ((b : ℕ) - (a : ℕ)) = 1 := by
        have hadd : (g ^ cof) ^ (a : ℕ) * (g ^ cof) ^ ((b : ℕ) - (a : ℕ)) =
            (g ^ cof) ^ (a : ℕ) * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hab]
        exact mul_left_cancel hadd
      have hdvd : msgModulus s ∣ (b : ℕ) - (a : ℕ) :=
        Nat.dvd_trans (dvd_of_eq hkey.orderOf_gen_pow_cofactor.symm)
          (orderOf_dvd_of_pow_eq_one hsub)
      have hzero : (b : ℕ) - (a : ℕ) = 0 := by
        by_contra hne
        have hle_msg := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
        exact absurd hle_msg (not_le_of_gt (lt_of_le_of_lt (Nat.sub_le _ _) b.isLt))
      exact Fin.ext (by omega)
    have hi : i₁ = i₂ := by
      rcases le_total (i₁ : ℕ) (i₂ : ℕ) with hle | hle
      · exact hi_of i₁ i₂ hle hpow
      · exact (hi_of i₂ i₁ hle hpow.symm).symm
    subst hi
    exact congrArg (fun x => (i₁, x)) (Subtype.ext (mul_left_cancel heq))
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod, Fintype.card_fin] using hcard

/-- **Unconditional `σ`-residuosity cofactor attack:** under `ValidKey`, `cofactorDistinguisher`
achieves distinguishing advantage at least `1 - (msgModulus (s κ) : ℝ≥0)⁻¹`. -/
theorem one_sub_inv_le_advantage_nsSigmaRes_cofactor (p q : ℕ → ℕ) {len : ℕ → ℕ}
    (s : (κ : ℕ) → Fin (len κ) → ℕ) (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ)
    [∀ κ, NeZero (p κ * q κ)] {κ : ℕ}
    (hkey : ValidKey (p κ) (q κ) (len κ) (s κ) (g κ)) :
    (1 : ℝ≥0) - (msgModulus (s κ) : ℝ≥0)⁻¹ ≤
      Game.advantage (nsSigmaResRealGame p q s (cofactorDistinguisher p q s) κ)
        (nsSigmaResRandomGame p q (cofactorDistinguisher p q s) κ) := by
  have hreal_const : (fun r : (ZMod (p κ * q κ))ˣ =>
      ProbComp.eval (cofactorDistinguisher p q s κ (r ^ msgModulus (s κ)))) =
      fun _ => PMF.pure true := by
    funext r
    have hpow : (r ^ msgModulus (s κ)) ^ (totientVal (p κ) (q κ) / msgModulus (s κ)) = 1 :=
      (isSigmaResidue_iff_pow_cofactor_eq_one hkey.p_prime hkey.q_prime hkey.p_ne_q
        hkey.sigma_dvd_totient hkey.coprime_sigma_cofactor (r ^ msgModulus (s κ))).mp ⟨r, rfl⟩
    simp only [cofactorDistinguisher, ProbComp.eval_pure, hpow, decide_true]
  have hreal : nsSigmaResRealGame p q s (cofactorDistinguisher p q s) κ = PMF.pure true := by
    simp only [nsSigmaResRealGame, ProbComp.eval_bind, ProbComp.eval_uniform, hreal_const,
      PMF.bind_const]
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq]
  refine tsub_le_tsub_left ?_ 1
  have hsucc : (Game.succProbability
      (nsSigmaResRandomGame p q (cofactorDistinguisher p q s) κ) : ℝ) =
      (Fintype.card { y : (ZMod (p κ * q κ))ˣ //
          y ^ (totientVal (p κ) (q κ) / msgModulus (s κ)) = 1 } : ℝ) /
        (Fintype.card (ZMod (p κ * q κ))ˣ : ℝ) := by
    simp only [Game.coe_succProbability, nsSigmaResRandomGame, cofactorDistinguisher,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_apply,
      PMF.uniformOfFintype_apply, PMF.pure_apply]
    rw [tsum_fintype, ← Finset.mul_sum]
    simp only [eq_comm (a := true), decide_eq_true_eq, Finset.sum_boole, Fintype.card_subtype,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
  rw [← NNReal.coe_le_coe, hsucc, NNReal.coe_inv, NNReal.coe_natCast, inv_eq_one_div]
  have hcard_pos : (0 : ℝ) < (Fintype.card (ZMod (p κ * q κ))ˣ : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := (ZMod (p κ * q κ))ˣ)
  have hmsg_pos : (0 : ℝ) < (msgModulus (s κ) : ℝ) := by
    exact_mod_cast msgModulus_pos_of_valid hkey
  rw [div_le_div_iff₀ hcard_pos hmsg_pos, one_mul]
  exact_mod_cast (mul_comm _ _).trans_le (card_pow_cofactor_eq_one_mul_le hkey)

/-! ### Unconditional `1`-query IND-CCA2 homomorphic malleability attack -/

/-- Decryption oracle interface for Naccache–Stern IND-CCA2: takes a ciphertext unit in
`(ZMod (p * q))ˣ` and returns `Option ℕ` (`none` when forbidden or decryption fails). -/
abbrev NsDecOracleSpec (p q : ℕ) : (ZMod (p * q))ˣ → Type :=
  fun _ => Option ℕ

/-- Two-stage adaptive IND-CCA2 adversary with access to `NsDecOracleSpec`. -/
structure NsCcaAdversary (p q : ℕ → ℕ) (State : Type) : Type where
  /-- Stage 1 chooses challenge plaintexts and saved state using `NsDecOracleSpec`. -/
  choose : (κ : ℕ) → ProbOracleComp (NsDecOracleSpec (p κ) (q κ)) (NsCpaChoice State)
  /-- Stage 2 outputs a bit guess given state, challenge ciphertext, and `NsDecOracleSpec`. -/
  guess : (κ : ℕ) → State → (ZMod (p κ * q κ))ˣ →
    ProbOracleComp (NsDecOracleSpec (p κ) (q κ)) Bool

/-- Query budget predicate for Naccache–Stern IND-CCA2 adversaries: at parameter `κ`, both stages
make at most `qBound` decryption oracle queries on every execution path. -/
def NsCcaQueryWithin (p q : ℕ → ℕ) {State : Type} (κ qBound : ℕ)
    (adv : NsCcaAdversary p q State) : Prop :=
  (adv.choose κ).IsQueryBounded qBound ∧ ∀ st c, (adv.guess κ st c).IsQueryBounded qBound

/-- Stateful Naccache–Stern decryption oracle returning `none` if `c` equals the forbidden
`challenge` ciphertext and `dec p q s g c` otherwise. -/
noncomputable def nsDecOracle (p q : ℕ) {k : ℕ} (s : Fin k → ℕ) (g : (ZMod (p * q))ˣ)
    (challenge : Option (ZMod (p * q))ˣ) (c : (ZMod (p * q))ˣ) (st : Unit) :
    PMF (Option ℕ × Unit) :=
  PMF.pure (if challenge = some c then none else dec p q s g c, st)

/-- Concrete Naccache–Stern IND-CCA2 game with fixed challenge bit `b : Bool`. -/
noncomputable def nsCcaGame (p q : ℕ → ℕ) {len : ℕ → ℕ} (s : (κ : ℕ) → Fin (len κ) → ℕ)
    (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ) [∀ κ, NeZero (p κ * q κ)] {State : Type}
    (b : Bool) (adv : NsCcaAdversary p q State) (κ : ℕ) : Game :=
  (ProbOracleComp.runWith (nsDecOracle (p κ) (q κ) (s κ) (g κ) none)
    (adv.choose κ) ()).bind fun ⟨choice, _⟩ =>
    if choice.msg₀ < msgModulus (s κ) && choice.msg₁ < msgModulus (s κ) then
      (ProbComp.eval
        (encProb (p κ) (q κ) (s κ) (g κ) (bif b then choice.msg₁ else choice.msg₀))).bind
        fun cStar =>
          (ProbOracleComp.runWith (nsDecOracle (p κ) (q κ) (s κ) (g κ) (some cStar))
            (adv.guess κ choice.state cStar) ()).map Prod.fst
    else
      PMF.pure false

/-- Canonical `1`-query IND-CCA2 (post-challenge decryption query) malleability adversary for
Naccache–Stern: chooses plaintexts `0` and `1`, queries the decryption oracle on `cStar * g κ`,
and checks whether it decrypts to `2 % msgModulus (s κ)`. -/
def nsMalleabilityAdversary (p q : ℕ → ℕ) {len : ℕ → ℕ} (s : (κ : ℕ) → Fin (len κ) → ℕ)
    (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ) : NsCcaAdversary p q Unit where
  choose _ := pure ⟨0, 1, ()⟩
  guess κ _ cStar := do
    let m? ← ProbOracleComp.query (spec := NsDecOracleSpec (p κ) (q κ)) (cStar * g κ)
    return decide (m? = some (2 % msgModulus (s κ)))

/-- `nsMalleabilityAdversary` makes at most `1` decryption query in stage 2 (hence at most `qBound`
for every `1 ≤ qBound`). -/
theorem nsMalleabilityAdversary_guess_isQueryBounded (p q : ℕ → ℕ) {len : ℕ → ℕ}
    (s : (κ : ℕ) → Fin (len κ) → ℕ) (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ) {κ qBound : ℕ}
    (hq : 1 ≤ qBound) (st : Unit) (c : (ZMod (p κ * q κ))ˣ) :
    ((nsMalleabilityAdversary p q s g).guess κ st c).IsQueryBounded qBound :=
  ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono hq

private theorem two_le_msgModulus_of_fin {p q k : ℕ} {s : Fin k → ℕ} {g : (ZMod (p * q))ˣ}
    (hkey : ValidKey p q k s g) (i : Fin k) : 2 ≤ msgModulus s :=
  (hkey.s_prime i).two_le.trans
    (Nat.le_of_dvd (msgModulus_pos_of_valid hkey)
      (List.dvd_prod (List.mem_map_of_mem (List.mem_finRange i))))

private theorem nsCcaGame_malleability_bit (p q : ℕ → ℕ) {len : ℕ → ℕ}
    (s : (κ : ℕ) → Fin (len κ) → ℕ) (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ)
    [∀ κ, NeZero (p κ * q κ)] {κ : ℕ}
    (hkey : ValidKey (p κ) (q κ) (len κ) (s κ) (g κ)) (i : Fin (len κ)) (b : Bool) :
    nsCcaGame p q s g b (nsMalleabilityAdversary p q s g) κ = PMF.pure b := by
  have hmsg2 : 2 ≤ msgModulus (s κ) := two_le_msgModulus_of_fin hkey i
  have hv : (0 < msgModulus (s κ) && 1 < msgModulus (s κ)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hg_ne_one : g κ ≠ 1 := fun hg1 =>
    hkey.gen_nontrivial i (by simp only [hg1, one_pow])
  have h12 : (1 % msgModulus (s κ) = 2 % msgModulus (s κ)) = False := by
    refine eq_false fun h => ?_
    rcases Nat.eq_or_lt_of_le hmsg2 with h2 | hgt
    · simp only [← h2] at h
      omega
    · rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (by omega) hgt), Nat.mod_eq_of_lt hgt] at h
      omega
  have hconst : ∀ m : ℕ, ∀ r : (ZMod (p κ * q κ))ˣ,
      (ProbOracleComp.runWith (nsDecOracle (p κ) (q κ) (s κ) (g κ)
        (some (enc (p κ) (q κ) (s κ) (g κ) m r)))
        ((nsMalleabilityAdversary p q s g).guess κ ()
          (enc (p κ) (q κ) (s κ) (g κ) m r)) ()).map Prod.fst =
        PMF.pure (decide ((m + 1) % msgModulus (s κ) = 2 % msgModulus (s κ))) := by
    intro m r
    have henc_mul :
        enc (p κ) (q κ) (s κ) (g κ) m r * g κ = enc (p κ) (q κ) (s κ) (g κ) (m + 1) r := by
      rw [enc, enc, pow_succ, mul_right_comm _ (r ^ msgModulus (s κ)) (g κ)]
    have hc_ne :
        (enc (p κ) (q κ) (s κ) (g κ) m r = enc (p κ) (q κ) (s κ) (g κ) (m + 1) r) = False :=
      eq_false fun h => hg_ne_one (mul_eq_left.mp (h.trans henc_mul.symm).symm)
    simp only [nsMalleabilityAdversary, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, nsDecOracle, henc_mul, Option.some.injEq, hc_ne,
      ↓reduceIte, dec_enc_mod hkey, PMF.pure_bind, _root_.PMF.pure_map]
  have hchoose : (nsMalleabilityAdversary p q s g).choose κ = pure ⟨0, 1, ()⟩ := rfl
  rw [nsCcaGame, hchoose]
  simp only [hv, ↓reduceIte, encProb, rerand, ProbOracleComp.runWith_pure, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  cases b
  · have hfalse : ∀ r, (ProbOracleComp.runWith (nsDecOracle (p κ) (q κ) (s κ) (g κ)
        (some (g κ ^ 0 * r ^ msgModulus (s κ))))
        ((nsMalleabilityAdversary p q s g).guess κ ()
          (g κ ^ 0 * r ^ msgModulus (s κ))) ()).map Prod.fst = PMF.pure false := fun r => by
      have hshow : g κ ^ 0 * r ^ msgModulus (s κ) = enc (p κ) (q κ) (s κ) (g κ) 0 r := rfl
      rw [hshow]
      simpa only [zero_add, h12, decide_false] using hconst 0 r
    simp only [Bool.cond_false, hfalse, PMF.bind_const]
  · have htrue : ∀ r, (ProbOracleComp.runWith (nsDecOracle (p κ) (q κ) (s κ) (g κ)
        (some (g κ ^ 1 * r ^ msgModulus (s κ))))
        ((nsMalleabilityAdversary p q s g).guess κ ()
          (g κ ^ 1 * r ^ msgModulus (s κ))) ()).map Prod.fst = PMF.pure true := fun r => by
      have hshow : g κ ^ 1 * r ^ msgModulus (s κ) = enc (p κ) (q κ) (s κ) (g κ) 1 r := rfl
      rw [hshow]
      simpa only [decide_true] using hconst 1 r
    simp only [Bool.cond_true, htrue, PMF.bind_const]

/-- `nsMalleabilityAdversary` achieves exact IND-CCA2 advantage `1` against Naccache–Stern for
every valid key with at least one message prime `s κ i`. -/
theorem advantage_nsCca_malleability_eq_one (p q : ℕ → ℕ) {len : ℕ → ℕ}
    (s : (κ : ℕ) → Fin (len κ) → ℕ) (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ)
    [∀ κ, NeZero (p κ * q κ)] {κ : ℕ}
    (hkey : ValidKey (p κ) (q κ) (len κ) (s κ) (g κ)) (i : Fin (len κ)) :
    Game.advantage (nsCcaGame p q s g false (nsMalleabilityAdversary p q s g) κ)
      (nsCcaGame p q s g true (nsMalleabilityAdversary p q s g) κ) = 1 := by
  rw [nsCcaGame_malleability_bit p q s g hkey i false,
    nsCcaGame_malleability_bit p q s g hkey i true,
    Game.advantage_pure_false_left, Game.succProbability]
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- **Unconditional `1`-query IND-CCA2 break for Naccache–Stern:** for any `qBound ≥ 1` and any
`ε κ qBound < 1`, Naccache–Stern encryption is not `Game.IndistinguishableWithin`-secure under
`NsCcaQueryWithin p q`. -/
theorem not_nsCca_indistinguishableWithin (p q : ℕ → ℕ) {len : ℕ → ℕ}
    (s : (κ : ℕ) → Fin (len κ) → ℕ) (g : (κ : ℕ) → (ZMod (p κ * q κ))ˣ)
    [∀ κ, NeZero (p κ * q κ)] {κ qBound : ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hkey : ValidKey (p κ) (q κ) (len κ) (s κ) (g κ)) (i : Fin (len κ))
    (hq : 1 ≤ qBound) (hε : ε κ qBound < 1) :
    ¬ Game.IndistinguishableWithin
      (nsCcaGame p q s g false (State := Unit))
      (nsCcaGame p q s g true (State := Unit))
      (NsCcaQueryWithin p q) ε := by
  intro hsec
  have hw : NsCcaQueryWithin p q κ qBound (nsMalleabilityAdversary p q s g) :=
    ⟨(OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le qBound),
      nsMalleabilityAdversary_guess_isQueryBounded p q s g hq⟩
  have hle := hsec κ qBound (nsMalleabilityAdversary p q s g) hw
  rw [advantage_nsCca_malleability_eq_one p q s g hkey i] at hle
  exact absurd hle (not_le_of_gt hε)

end Cslib.Crypto.NaccacheStern
