/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Pairing.BDN.Forking
public import CslibFrontier.Crypto.Computational.Pairing.BDN.Security
public import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete security, finite-control recovery, and refutations for `Pairing.BDN`

Provides concrete security bounds, finite-control co-CDH recovery, multiplicity-zero
impossibilities, and `0`-query sharpness/refutation witnesses for the BDN multi-signature models in
`CslibFrontier.Crypto.Computational.Pairing.BDN`,
`CslibFrontier.Crypto.Computational.Pairing.BDN.Security`, and
`CslibFrontier.Crypto.Computational.Pairing.BDN.Forking`:

* **Finite-control co-CDH bridge (`WithinCoCDHControl`, `coCdh_of_controlWithin`)**: concrete
  `ControlProfile` admissibility predicate for `PrimeOrderGroupFamily.CoCDHAdversary` and
  asymptotic recovery of `PrimeOrderGroupFamily.CoCDH` from `Game.SuccWithin` over all
  polynomially bounded `ControlProfile`s.
* **Word-level KOSK concrete `(t, q, ε)` Coron bound and recovery**:
  `exists_koskWordGame_concrete_le_coCdh` binds any uniform strict oracle-PPT `KoskWordForger`
  to a compiled saved-coin banked co-CDH solver `blsBankedCoCDHAdversary` together with a
  polynomially bounded `ControlProfile` witnessing `WithinCoCDHControl`, and
  `koskWordUnforgeable_of_controlWithin` recovers asymptotic `KoskWordUnforgeable` from concrete
  `WithinCoCDHControl` hardness.
* **Multiplicity-zero impossibility**: any typed `KoskForger` or word-level `KoskWordForger`
  whose outputs always satisfy `(out.mult : ZMod (P.G₀.order d)) = 0` wins `koskGame` /
  `koskWordGame` with probability `0` (`koskGame_eq_pure_false_of_mult_mod_eq_zero`,
  `koskWordGame_eq_pure_false_of_mult_mod_eq_zero`).
* **`0`-query guessing bounds and `Game.SuccWithin` refutations**:
  - `koskZeroSigWordForger` (`0`-query uniform strict oracle-PPT word forger) achieves win
    probability at least `(P.G₀.order (description n))⁻¹` in `koskWordGame`, refuting concrete
    `Game.SuccWithin` below `(P.G₀.order (description n))⁻¹`
    (`not_succWithin_koskWordGame_of_zeroSig`).
  - `koskZeroSigForger` (`0`-query `CallBounded 0 0` typed KOSK forger) achieves exact win
    probability `(2 * q - 1) / q ^ 2` in `koskGame` (`succProbability_koskGame_zeroSig_eq`),
    refuting `Game.SuccWithin` below `(2 * q - 1) / q ^ 2` (`not_succWithin_koskGame_of_zeroSig`).
  - `bdnZeroSigForger` (`0`-query `CallBounded 0 0 0` plain-PK BDN forger) achieves exact win
    probability `(q ^ 3 - (q - 1) ^ 3) / q ^ 3` in `BDN.eufCmaGame`
    (`succProbability_bdnEufCmaGame_zeroSig_eq`), refuting `Game.SuccWithin` below
    `(q ^ 3 - (q - 1) ^ 3) / q ^ 3` (`not_succWithin_bdnEufCmaGame_of_zeroSig`).

## Main definitions

* `Cslib.Crypto.BDN.WithinCoCDHControl`: finite-control `ControlProfile` admissibility predicate for
  co-CDH adversaries.
* `Cslib.Crypto.BDN.koskZeroSigWordForger`, `Cslib.Crypto.BDN.koskZeroSigForger`,
  `Cslib.Crypto.BDN.bdnZeroSigForger`: explicit `0`-query signature-guessing forgers for
  `koskWordGame`, `koskGame`, and `BDN.eufCmaGame`.

## Main results

* `Cslib.Crypto.BDN.coCdh_of_controlWithin`: asymptotic co-CDH recovery from concrete
  `WithinCoCDHControl` bounds.
* `Cslib.Crypto.BDN.exists_koskWordGame_concrete_le_coCdh`,
  `Cslib.Crypto.BDN.koskWordUnforgeable_of_controlWithin`: concrete word-level KOSK reduction bound
  and asymptotic recovery under `WithinCoCDHControl`.
* `Cslib.Crypto.BDN.koskGame_eq_pure_false_of_mult_mod_eq_zero`,
  `Cslib.Crypto.BDN.koskWordGame_eq_pure_false_of_mult_mod_eq_zero`: zero-multiplicity
  impossibility theorems.
* `Cslib.Crypto.BDN.succProbability_koskWordGame_zeroSig_ge`,
  `Cslib.Crypto.BDN.not_succWithin_koskWordGame_of_zeroSig`,
  `Cslib.Crypto.BDN.succProbability_koskGame_zeroSig_eq`,
  `Cslib.Crypto.BDN.not_succWithin_koskGame_of_zeroSig`,
  `Cslib.Crypto.BDN.succProbability_bdnEufCmaGame_zeroSig_eq`,
  `Cslib.Crypto.BDN.not_succWithin_bdnEufCmaGame_of_zeroSig`: exact `0`-query guessing floors
  and `Game.SuccWithin` refutations.

## References

* [D. Boneh, M. Drijvers, G. Neven, *Compact Multi-Signatures for Smaller Blockchains*,
  ASIACRYPT 2018][BonehDrijversNeven2018].
* [A. Boldyreva, *Threshold Signatures, Multisignatures and Blind Signatures Based on the
  Gap-Diffie-Hellman-Group Signature Scheme*, PKC 2003][Boldyreva2003].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 3.11 and 15.5.1.
-/

public section

namespace Cslib.Crypto.BDN

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Turing Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Finite-control co-CDH bridge -/

/-- Finite-control `ControlProfile` admissibility predicate for a co-CDH adversary over pairing
group family `P`, bounding the encoded `G₀` output computation from `P.G₀.encCoCDHInput P.G₁` at
security parameter `n`. -/
abbrev WithinCoCDHControl (P : PairingGroupFamily) (n : ℕ) (B : ControlProfile)
    (adv : P.G₀.CoCDHAdversary P.G₁) : Prop :=
  WithinControlProfile (P.G₀.encCoCDHInput P.G₁) encBits n B fun x =>
    P.G₀.encode x.groupParameters <$>
      adv x.secParam x.groupParameters x.leftZero x.leftOne x.rightZero

/-- **Asymptotic co-CDH recovery from concrete finite-control bounds**: if `P.G₀.coCdhGame P.G₁
setup` has negligible success probability `ε n b` against `WithinCoCDHControl P` along every
polynomially bounded `ControlProfile` `b`, then `P.G₀.CoCDH P.G₁ setup` holds. -/
theorem coCdh_of_controlWithin {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hε : Game.SuccWithin (P.G₀.coCdhGame P.G₁ setup) (WithinCoCDHControl P) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    P.G₀.CoCDH P.G₁ setup := by
  intro adv hA
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  negligible using fun n => hε n b adv (hw n)

/-! ### Word-level KOSK concrete bounds and finite-control recovery -/

/-- **Concrete word-level KOSK bound and finite-control certificate**: for every uniform strict
oracle-PPT word-level KOSK forger `A` and polynomial-time description schedule `description`, there
exist a compiled saved-coin native machine `(k, Control, machine)`, polynomial parameters
`(c, e, keyC, keyD)`, and a polynomially bounded `ControlProfile` `B` such that the banked co-CDH
adversary `P.blsBankedCoCDHAdversary machine c e keyC keyD` satisfies both `IsPPT` and
`WithinCoCDHControl P n B` at every `n`, and bounds `koskWordGame` by Coron's `(t, q, ε)`
inequality with budget `savedCoinBudget c e keyC keyD n`. -/
theorem exists_koskWordGame_concrete_le_coCdh (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {A : KoskWordForger P.toPairingGroupFamily} (hA : A.IsOraclePPT) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) (B : ControlProfile),
      PolynomiallyBounded B.profile ∧
      (P.blsBankedCoCDHAdversary machine c e keyC keyD).IsPPT ∧
      (∀ n : ℕ,
        WithinCoCDHControl P.toPairingGroupFamily n B
          (P.blsBankedCoCDHAdversary machine c e keyC keyD)) ∧
      ∀ n : ℕ,
        let budget := savedCoinBudget c e keyC keyD n
        (Game.succProbability (koskWordGame P description A n) : ℝ) ≤
          3 * ((2 * (budget + 1) : ℕ) : ℝ) *
            ((Game.succProbability
              (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m))
                (P.blsBankedCoCDHAdversary machine c e keyC keyD) n) : ℝ) +
              ((budget + budget + 1 : ℕ) : ℝ) / 2 ^ n) + 1 / 2 ^ n := by
  have hdescPB : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length :=
    polynomiallyBounded_iff_le.mpr (by
      simpa only [encUnary_apply, List.length_replicate] using hdesc.polyBounded_length.exists_le)
  obtain ⟨k, Control, hfin, machine, c, e, keyC, keyD, hAdvPPT, hle⟩ :=
    PrimeOrderGroupFamily.exists_wordEufCma_blsNativeROMScheme_le_coCdh P hdescPB
      (isOraclePPT_koskToBlsWord P hdesc hA)
  obtain ⟨B, hBpoly, hBwithin⟩ := exists_withinControlProfile_of_isPPTOn hAdvPPT
  refine ⟨k, Control, hfin, machine, c, e, keyC, keyD, B, hBpoly, hAdvPPT, hBwithin, fun n => ?_⟩
  exact (NNReal.coe_le_coe.mpr (succProbability_koskWordGame_le_bls P description A n)).trans
    (hle n)

/-- **Asymptotic recovery of word-level KOSK unforgeability from finite-control co-CDH**: if
`P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m))` satisfies `Game.SuccWithin` against
`WithinCoCDHControl P` with negligible concrete error along every polynomially bounded
`ControlProfile`, then `KoskWordUnforgeable P description` holds. -/
theorem koskWordUnforgeable_of_controlWithin (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCoCDH : Game.SuccWithin
      (P.G₀.coCdhGame P.G₁ fun m => PMF.pure (description m))
      (WithinCoCDHControl P.toPairingGroupFamily) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    KoskWordUnforgeable P description :=
  CoCDH.koskWordUnforgeable P (coCdh_of_controlWithin hCoCDH hneg) hdesc

/-! ### Multiplicity-zero impossibility -/

/-- Any typed `KoskForger` whose outputs always satisfy `(out.mult : ZMod (P.G₀.order d)) = 0`
never wins `koskGame` (`koskGame P d A = PMF.pure false`). -/
theorem koskGame_eq_pure_false_of_mult_mod_eq_zero (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (A : KoskForger P d)
    (hzero : ∀ pk sk coins out cache signed,
      (out, cache, signed) ∈ ((OracleComp.interpret (handler (P.blsTypedROMScheme d) sk)
        (A.forge pk coins)).run ([], [])).support →
        (out.mult : ZMod (P.G₀.order d)) = 0) :
    koskGame P d A = PMF.pure false := by
  rw [koskGame_eq]
  refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun s _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨out, cache, signed⟩ hres => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun h _ => ?_
  have hm : (out.mult : ZMod (P.G₀.order d)) = 0 := hzero pk sk s out cache signed hres
  have hnw : ¬ KoskWins pk out h.1 signed := fun hwin => hwin.1 hm
  simp only [PMF.monad_pure_eq_pure, decide_eq_false hnw]

/-- Any word-level `KoskWordForger` whose outputs always satisfy
`(out.mult : ZMod (P.G₀.order (description n))) = 0` on supported keys never wins `koskWordGame`
(`koskWordGame P description A n = PMF.pure false`). -/
theorem koskWordGame_eq_pure_false_of_mult_mod_eq_zero (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    (A : KoskWordForger P.toPairingGroupFamily) (n : ℕ)
    (hzero : ∀ keys ∈ (ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n (description n))).support,
      ∀ out cache signed,
        (out, cache, signed) ∈ (ProbOracleComp.runWith
          (koskFunctionOracle P n (description n) keys.2) (A n (description n) keys.1)
          ([], [])).support →
        (out.mult : ZMod (P.G₀.order (description n))) = 0) :
    koskWordGame P description A n = PMF.pure false := by
  unfold koskWordGame
  refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ hkeys => ?_
  have hkeys' := hkeys
  supp_cases hkeys [PrimeOrderGroupFamily.eval_schnorrSigKeyGen] with ⟨α, -, hpk, -⟩
  rw [← hpk]
  refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨out, cache, signed⟩ hres => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨hStar, _⟩ _ => ?_
  have hm : (out.mult : ZMod (P.G₀.order (description n))) = 0 :=
    hzero _ hkeys' out cache signed (by simpa only [hpk] using hres)
  have hbad : koskWordVerify P (description n)
      (P.G₁.encode (description n) (α • P.G₁.generator (description n)))
      (P.G₀.encode (description n) hStar) out = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_
    obtain ⟨_, _, hne, _⟩ := (koskWordVerify_eq_true_iff P (description n) _ _ out).mp h
    exact hne hm
  simp [hbad]

/-! ### `0`-query guessing bounds and `Game.SuccWithin` refutations -/

private theorem smul_eq_zero_iff_of_prime {q : ℕ} [Fact q.Prime] {G : Type}
    [AddCommGroup G] [Module (ZMod q) G] (a : ZMod q) (x : G) :
    a • x = 0 ↔ a = 0 ∨ x = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have := congrArg (a⁻¹ • ·) h
      simpa [smul_smul, inv_mul_cancel₀ ha] using this
  · rintro (rfl | rfl) <;> simp

private theorem card_carrier_G0 (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] :
    Fintype.card (P.G₀.Carrier d) = P.G₀.order d := by
  simpa only [Nat.card_eq_fintype_card] using P.G₀.card_carrier d

/-- Explicit `0`-query uniform strict oracle-PPT word-level KOSK guesser outputting `mult = 1`,
`coSignerSks = []`, `msg = []`, and `sig = encode 0`. -/
@[expose] def koskZeroSigWordForger (P : PairingGroupFamily) : KoskWordForger P :=
  fun _ d _ => pure ⟨1, [], [], P.G₀.encode d 0⟩

/-- `koskZeroSigWordForger` is uniform strict oracle-PPT. -/
theorem isOraclePPT_koskZeroSigWordForger (P : PairingGroupFamily) :
    (koskZeroSigWordForger P).IsOraclePPT := by
  realize_ppt [KoskWordForger.IsOraclePPT, koskZeroSigWordForger]

/-- `koskZeroSigWordForger` wins `koskWordGame` with probability at least `(P.G₀.order
(description n))⁻¹` whenever `H₀([]) = 0`. -/
theorem succProbability_koskWordGame_zeroSig_ge (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))] (n : ℕ) :
    ((P.G₀.order (description n) : ℝ≥0)⁻¹) ≤
      Game.succProbability
        (koskWordGame P description (koskZeroSigWordForger P.toPairingGroupFamily) n) := by
  let d := description n
  let keyLaw := ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
  have hge : (((P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      koskWordGame P description (koskZeroSigWordForger P.toPairingGroupFamily) n true := by
    simp only [koskWordGame, koskZeroSigWordForger, ProbOracleComp.runWith_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
    rw [PMF.bind_apply]
    calc (((P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)
        = ∑' keys, keyLaw keys * (((P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ _ := tsum_le_tsum fun keys => by
          by_cases hk : keyLaw keys = 0
          · simp [hk]
          · refine mul_le_mul_of_nonneg_left ?_ zero_le
            have hkeys : keys ∈ keyLaw.support := (PMF.mem_support_iff _ _).mpr hk
            supp_cases hkeys [keyLaw, PrimeOrderGroupFamily.eval_schnorrSigKeyGen] with
              ⟨α, -, rfl⟩
            have hne1 : ((1 : ℕ) : ZMod (P.G₀.order d)) ≠ 0 := by
              have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
              simp
            have h0 : koskWordVerify P (description n)
                (P.G₁.encode d (α • P.G₁.generator d))
                (P.G₀.encode (description n) (0 : P.G₀.Carrier (description n)))
                ⟨1, [], [], P.G₀.encode (description n) (0 : P.G₀.Carrier (description n))⟩ =
                true := by
              simpa [d] using koskWordVerify_honest P d α 1 [] [] (0 : P.G₀.Carrier d) hne1
            simp only [List.contains_nil, Bool.not_false, Bool.and_true, oracle, Cslib.memoize,
              List.lookup_nil, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
              PMF.pure_bind, PMF.bind_apply]
            refine le_trans ?_ (le_tsum _ (0 : P.G₀.Carrier (description n)))
            simp only [h0, ↓reduceIte, mul_one, PMF.uniformOfFintype_apply, PMF.pure_apply,
              card_carrier_G0,
              ENNReal.coe_inv (Nat.cast_ne_zero.mpr (P.G₀.prime_order (description n)).pos.ne'),
              ENNReal.coe_natCast, d, le_rfl]
  rw [Game.succProbability]
  exact ENNReal.coe_le_coe.mp (hge.trans (ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)).ge)

/-- Any concrete resource predicate `Within` admitting `koskZeroSigWordForger` at `(n, r)`
cannot satisfy `Game.SuccWithin` below `(P.G₀.order (description n))⁻¹`. -/
theorem not_succWithin_koskWordGame_of_zeroSig (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    {Resource : Type*}
    {Within : ℕ → Resource → KoskWordForger P.toPairingGroupFamily → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hwithin : Within n r (koskZeroSigWordForger P.toPairingGroupFamily))
    (hε : ε n r < (P.G₀.order (description n) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (fun A k => koskWordGame P description A k) Within ε :=
  Game.SuccWithin.not_of_lt n r (koskZeroSigWordForger P.toPairingGroupFamily) hwithin
    (hε.trans_le (succProbability_koskWordGame_zeroSig_ge P description n))

/-- Explicit `0`-query typed `KoskForger` outputting `mult = 1`, `coSignerSks = []`, `msg = []`,
and `sig = 0`. -/
@[expose] noncomputable def koskZeroSigForger (P : PairingGroupFamily) (d : P.G₀.Desc) :
    KoskForger P d where
  Coins := Unit
  coins := PMF.pure ()
  forge _ _ := pure ⟨1, [], [], 0⟩

/-- `koskZeroSigForger` makes zero signing and zero hash queries. -/
theorem callBounded_koskZeroSigForger (P : PairingGroupFamily) (d : P.G₀.Desc) :
    (koskZeroSigForger P d).CallBounded 0 0 := fun _ _ =>
  ⟨.pure _ 0, .pure _ 0⟩

/-- Exact success probability of `koskZeroSigForger` in `koskGame`:
`(2 * q - 1) / q ^ 2` where `q = P.G₀.order d`. -/
theorem succProbability_koskGame_zeroSig_eq (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] :
    Game.succProbability (koskGame P d (koskZeroSigForger P d)) =
      ((2 * P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  have hq : P.G₀.order d = q := rfl
  have hqpos : 0 < q := (P.G₀.prime_order d).pos
  have hwin_iff : ∀ (α : ZMod q) (h : P.G₀.Carrier d),
      KoskWins (α • P.G₁.generator d) ⟨1, [], [], (0 : P.G₀.Carrier d)⟩ h [] ↔
        α = 0 ∨ h = 0 := by
    intro α h
    have h1 : ((1 : ℕ) : ZMod q) ≠ 0 := by simp
    have hm : ([] : List Bool) ∉ ([] : List (List Bool)) := by simp
    have hmv : multiVerify (P.pair d) (P.G₁.generator d) (fun _ _ => 1)
        (koskKeys (α • P.G₁.generator d) 1 []) h 0 ↔ α = 0 ∨ h = 0 := by
      simp only [multiVerify, koskKeys, List.replicate_succ, List.replicate_zero, List.map_nil,
        List.append_nil, List.map_cons, List.sum_cons, List.sum_nil, keyAgg, one_smul, add_zero,
        map_zero, LinearMap.zero_apply]
      have hlin : P.pair d h (α • P.G₁.generator d) = P.pair d (α • h) (P.G₁.generator d) := by
        simp [map_smul]
      rw [hlin, eq_comm, ← show P.pair d 0 (P.G₁.generator d) = 0 by simp,
        (P.pair_right_generator_injective d).eq_iff]
      exact smul_eq_zero_iff_of_prime α h
    exact ⟨fun hw => hmv.mp hw.2.2, fun h' => ⟨h1, hm, hmv.mpr h'⟩⟩
  have henn : koskGame P d (koskZeroSigForger P d) true =
      (((2 * q - 1 : ℕ) : ℝ≥0∞)) / ((q : ℝ≥0∞) ^ 2) := by
    rw [koskGame_eq]
    simp only [koskZeroSigForger, PairingGroupFamily.blsTypedROMScheme, interp_norm,
      StateT.run_pure, oracle, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.pure_bind, PMF.bind_map]
    rw [PMF.bind_apply]
    simp only [Function.comp_apply, Cslib.memoize, List.lookup_nil,
      StateT.run, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
      PMF.pure_bind, PMF.uniformOfFintype_apply, ZMod.card, tsum_fintype]
    have hinner : ∀ α : ZMod q,
        ((PMF.uniformOfFintype (P.G₀.Carrier d)).bind fun h =>
          PMF.pure (decide (KoskWins (α • P.G₁.generator d) ⟨1, [], [], 0⟩ h []))) true =
          if α = 0 then 1 else (q : ℝ≥0∞)⁻¹ := by
      intro α
      rw [PMF.bind_apply]
      simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, card_carrier_G0, tsum_fintype]
      change (∑ x : P.G₀.Carrier d, (q : ℝ≥0∞)⁻¹ * _) = _
      by_cases hα : α = 0
      · subst hα
        simp only [↓reduceIte]
        have htr : ∀ h : P.G₀.Carrier d,
            KoskWins ((0 : ZMod q) • P.G₁.generator d) ⟨1, [], [], 0⟩ h [] :=
          fun h => (hwin_iff 0 h).mpr (Or.inl rfl)
        simp only [htr, decide_true, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          card_carrier_G0, nsmul_eq_mul]
        simpa only [mul_one] using
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hqpos.ne') (ENNReal.natCast_ne_top q)
      · simp only [hα, ↓reduceIte]
        rw [Finset.sum_eq_single (0 : P.G₀.Carrier d)]
        · have htr : KoskWins (α • P.G₁.generator d) ⟨1, [], [], 0⟩ 0 [] :=
            (hwin_iff α 0).mpr (Or.inr rfl)
          simp [htr]
        · intro h _ hne
          have hfl : ¬ KoskWins (α • P.G₁.generator d) ⟨1, [], [], 0⟩ h [] := by
            rw [hwin_iff]
            exact not_or.mpr ⟨hα, hne⟩
          simp [hfl]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    trans ∑ α : ZMod q, (q : ℝ≥0∞)⁻¹ * (if α = 0 then 1 else (q : ℝ≥0∞)⁻¹)
    · exact Finset.sum_congr rfl fun α _ => congrArg ((q : ℝ≥0∞)⁻¹ * ·) (hinner α)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod q))]
    have hrest : ∑ α ∈ Finset.univ.erase (0 : ZMod q), (q : ℝ≥0∞)⁻¹ *
        (if α = 0 then (1 : ℝ≥0∞) else (q : ℝ≥0∞)⁻¹) =
        ((q - 1 : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) := by
      have hterm : ∀ α ∈ Finset.univ.erase (0 : ZMod q),
          (q : ℝ≥0∞)⁻¹ * (if α = 0 then (1 : ℝ≥0∞) else (q : ℝ≥0∞)⁻¹) =
          (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹ := fun α hmem => by
        simp only [(Finset.mem_erase.mp hmem).1, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm]
      simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod q)), ZMod.card, nsmul_eq_mul]
    simp only [↓reduceIte, mul_one, hrest]
    have hq1 : (q : ℝ≥0∞)⁻¹ = (q : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hqpos.ne')
        (ENNReal.natCast_ne_top q), one_mul]
    nth_rw 1 [hq1]
    rw [← add_mul, ← Nat.cast_add, show q + (q - 1) = 2 * q - 1 by omega, div_eq_mul_inv,
      pow_two, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hqpos.ne'))
        (Or.inl (ENNReal.natCast_ne_top q))]
  rw [Game.succProbability, henn]
  apply ENNReal.coe_injective
  rw [ENNReal.coe_toNNReal (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hqpos.ne'))),
    ENNReal.coe_div (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hqpos.ne'))]
  simp only [ENNReal.coe_natCast, ENNReal.coe_pow, hq]

/-- Any concrete resource predicate `Within` admitting `koskZeroSigForger P d` at `(n, r)`
cannot satisfy `Game.SuccWithin` below `(2 * q - 1) / q ^ 2`. -/
theorem not_succWithin_koskGame_of_zeroSig (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {Resource : Type*}
    {Within : ℕ → Resource → KoskForger P d → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hwithin : Within n r (koskZeroSigForger P d))
    (hε : ε n r < ((2 * P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2) :
    ¬ Game.SuccWithin (fun A _ => koskGame P d A) Within ε :=
  Game.SuccWithin.not_of_lt n r (koskZeroSigForger P d) hwithin
    (by rwa [succProbability_koskGame_zeroSig_eq])

/-- Explicit `0`-query plain-PK BDN `Forger` outputting `pks = [pk]`, `msg = []`, `sig = 0`. -/
@[expose] noncomputable def bdnZeroSigForger (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Forger P d where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := pure ⟨[pk], [], 0⟩

/-- `bdnZeroSigForger` makes zero signing, `H₀`, and `H₁` queries. -/
theorem callBounded_bdnZeroSigForger (P : PairingGroupFamily) (d : P.G₀.Desc) :
    (bdnZeroSigForger P d).CallBounded 0 0 0 := fun _ _ =>
  ⟨.pure _ 0, .pure _ 0, .pure _ 0⟩

/-- Exact success probability of `bdnZeroSigForger` in plain-PK `BDN.eufCmaGame`:
`(q ^ 3 - (q - 1) ^ 3) / q ^ 3` where `q = P.G₀.order d`, strictly larger than the single-key
guess floor `(2 * q - 1) / q ^ 2` due to `H₁([pk])(pk) = 0`. -/
theorem succProbability_bdnEufCmaGame_zeroSig_eq (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] :
    Game.succProbability (eufCmaGame P d (bdnZeroSigForger P d)) =
      ((P.G₀.order d ^ 3 - (P.G₀.order d - 1) ^ 3 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 3 := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  have hq : P.G₀.order d = q := rfl
  have hqpos : 0 < q := (P.G₀.prime_order d).pos
  have hwin_iff : ∀ (α : ZMod q) (h : P.G₀.Carrier d) (w₀ : ZMod q),
      multiVerify (P.pair d) (P.G₁.generator d) (fun _ _ => w₀) [α • P.G₁.generator d] h 0 ↔
        α = 0 ∨ w₀ = 0 ∨ h = 0 := by
    intro α h w₀
    simp only [multiVerify, keyAgg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, map_zero, LinearMap.zero_apply]
    have hlin : P.pair d h (w₀ • (α • P.G₁.generator d)) =
        P.pair d ((w₀ * α) • h) (P.G₁.generator d) := by
      simp [smul_smul, map_smul]
    rw [hlin, eq_comm, ← show P.pair d 0 (P.G₁.generator d) = 0 by simp,
      (P.pair_right_generator_injective d).eq_iff, smul_eq_zero_iff_of_prime, mul_eq_zero]
    tauto
  have h1le : (q - 1) ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left (Nat.sub_le q 1) 3
  have hcard1 : P.G₀.order d ^ 3 - (P.G₀.order d - 1) ^ 3 =
      q * q + (q - 1) * (q + (q - 1)) := by
    change q ^ 3 - (q - 1) ^ 3 = _
    zify [hqpos, h1le]
    ring
  have henn : eufCmaGame P d (bdnZeroSigForger P d) true =
      (((P.G₀.order d ^ 3 - (P.G₀.order d - 1) ^ 3 : ℕ) : ℝ≥0∞)) / ((q : ℝ≥0∞) ^ 3) := by
    rw [eufCmaGame_eq]
    have hrun : ∀ α : ZMod (P.G₀.order d),
        (OracleComp.interpret (gameHandler α)
          (bdnRun (bdnZeroSigForger P d) (α • P.G₁.generator d) ())).run ⟨[], [], []⟩ =
          (PMF.uniformOfFintype (P.G₀.Carrier d)).bind fun h =>
            (PMF.uniformOfFintype (P.G₁.Carrier d → ZMod (P.G₀.order d))).bind fun w =>
              PMF.pure (⟨⟨[α • P.G₁.generator d], [], 0⟩, h, w⟩,
                ⟨[([], h)], [([α • P.G₁.generator d], w)], []⟩) := fun α => by
      simp only [bdnZeroSigForger, bdnRun]
      rw [pure_bind]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
        StateT.run_bind, StateT.run_pure, gameHandler, ROMSignature.oracle]
      simp only [StateT.run, Cslib.memoize, List.lookup_nil, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    change ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
      (PMF.pure ()).bind fun s => _) true = _
    simp_rw [PMF.pure_bind, hrun, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_apply]
    have hinner : ∀ α : ZMod q,
        ((PMF.uniformOfFintype (P.G₀.Carrier d)).bind fun h =>
          (PMF.uniformOfFintype (P.G₁.Carrier d → ZMod q)).map fun w =>
            decide (Wins (α • P.G₁.generator d)
              ⟨⟨[α • P.G₁.generator d], [], 0⟩, h, w⟩ [])) true =
          if α = 0 then 1 else ((q + (q - 1) : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 2 := by
      intro α
      have hswap : ∀ h : P.G₀.Carrier d,
          ((PMF.uniformOfFintype (P.G₁.Carrier d → ZMod q)).map fun w =>
            decide (Wins (α • P.G₁.generator d)
              ⟨⟨[α • P.G₁.generator d], [], 0⟩, h, w⟩ [])) =
            ((PMF.uniformOfFintype (P.G₁.Carrier d → ZMod q)).map
              (fun w => w (α • P.G₁.generator d))).map fun w₀ =>
              decide (multiVerify (P.pair d) (P.G₁.generator d) (fun _ _ => w₀)
                [α • P.G₁.generator d] h 0) := fun h => by
        rw [PMF.map_comp]
        congr 1 with w
        exact decide_eq_decide.mpr (by simp [Wins, multiVerify, keyAgg])
      simp_rw [hswap, PMF.uniformOfFintype_pi_map_eval]
      rw [PMF.bind_apply]
      simp only [PMF.map_apply, PMF.uniformOfFintype_apply, card_carrier_G0, hq,
        tsum_fintype, hwin_iff]
      have hz : ∀ x : ZMod q, (PMF.uniformOfFintype (ZMod q)) x = (q : ℝ≥0∞)⁻¹ := fun x => by
        simp [PMF.uniformOfFintype_apply, ZMod.card]
      simp only [hz]
      by_cases hα : α = 0
      · subst hα
        simp only [↓reduceIte, true_or, decide_true, Finset.sum_const, Finset.card_univ, ZMod.card,
          card_carrier_G0, nsmul_eq_mul]
        dsimp only [q]
        rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hqpos.ne') (ENNReal.natCast_ne_top q),
          mul_one, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hqpos.ne')
            (ENNReal.natCast_ne_top q)]
      · simp only [hα, ↓reduceIte, false_or]
        rw [← Finset.add_sum_erase (Finset.univ : Finset (P.G₀.Carrier d)) _ (Finset.mem_univ 0)]
        have h0 : ∑ x : ZMod q,
            (if true = decide (x = 0 ∨ (0 : P.G₀.Carrier d) = 0) then (q : ℝ≥0∞)⁻¹ else 0) = 1 := by
          simp [Finset.sum_const, ZMod.card, nsmul_eq_mul,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hqpos.ne') (ENNReal.natCast_ne_top q)]
        have hne0 : ∑ h ∈ Finset.univ.erase (0 : P.G₀.Carrier d), (q : ℝ≥0∞)⁻¹ *
            ∑ x : ZMod q, (if true = decide (x = 0 ∨ h = 0) then (q : ℝ≥0∞)⁻¹ else 0) =
            ((q - 1 : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) := by
          have hterm : ∀ h ∈ Finset.univ.erase (0 : P.G₀.Carrier d),
              (q : ℝ≥0∞)⁻¹ * ∑ x : ZMod q,
                (if true = decide (x = 0 ∨ h = 0) then (q : ℝ≥0∞)⁻¹ else 0) =
                (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹ := fun h hh => by
            congr 1
            rw [Finset.sum_eq_single (0 : ZMod q)]
            · simp
            · intro x _ hx; simp [hx, (Finset.mem_erase.mp hh).1]
            · intro hx; exact absurd (Finset.mem_univ _) hx
          rw [Finset.sum_congr rfl hterm]
          simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : P.G₀.Carrier d)),
            card_carrier_G0, hq, nsmul_eq_mul]
        change (q : ℝ≥0∞)⁻¹ * _ + _ = _
        rw [h0, mul_one, hne0]
        have hq1 : (q : ℝ≥0∞)⁻¹ = (q : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hqpos.ne')
            (ENNReal.natCast_ne_top q), one_mul]
        nth_rw 1 [hq1]
        rw [← add_mul, ← Nat.cast_add, div_eq_mul_inv, pow_two,
          ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hqpos.ne'))
            (Or.inl (ENNReal.natCast_ne_top q))]
    have hinner' : ∀ α : ZMod q,
        (q : ℝ≥0∞)⁻¹ * ((PMF.uniformOfFintype (P.G₀.Carrier d)).bind fun h =>
          (PMF.uniformOfFintype (P.G₁.Carrier d → ZMod q)).map fun w =>
            decide (Wins (α • P.G₁.generator d)
              ⟨⟨[α • P.G₁.generator d], [], 0⟩, h, w⟩ [])) true =
          (q : ℝ≥0∞)⁻¹ *
            (if α = 0 then 1 else ((q + (q - 1) : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 2) := fun α =>
      congrArg ((q : ℝ≥0∞)⁻¹ * ·) (hinner α)
    simp only [PMF.uniformOfFintype_apply, ZMod.card, tsum_fintype]
    change (∑ α : ZMod q, (q : ℝ≥0∞)⁻¹ * ((PMF.uniformOfFintype (P.G₀.Carrier d)).bind fun h =>
      (PMF.uniformOfFintype (P.G₁.Carrier d → ZMod q)).map fun w =>
        decide (Wins (α • P.G₁.generator d)
          ⟨⟨[α • P.G₁.generator d], [], 0⟩, h, w⟩ [])) true) = _
    simp_rw [hinner']
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod q))]
    have hrest : ∑ α ∈ Finset.univ.erase (0 : ZMod q), (q : ℝ≥0∞)⁻¹ *
        (if α = 0 then 1 else ((q + (q - 1) : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 2) =
        (((q - 1) * (q + (q - 1)) : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 3 := by
      have hterm : ∀ α ∈ Finset.univ.erase (0 : ZMod q),
          (q : ℝ≥0∞)⁻¹ * (if α = 0 then 1 else ((q + (q - 1) : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 2) =
          (q : ℝ≥0∞)⁻¹ * (((q + (q - 1) : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 2) := fun α hmem => by
        simp only [(Finset.mem_erase.mp hmem).1, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm]
      have hcard : (Finset.univ.erase (0 : ZMod q)).card = q - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      simp only [Nat.cast_mul, div_eq_mul_inv, pow_succ',
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hqpos.ne'))
          (Or.inl (ENNReal.natCast_ne_top _))]
      ring
    simp only [↓reduceIte, mul_one, hrest]
    have hq2 : (q : ℝ≥0∞)⁻¹ = ((q * q : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 3 := by
      have hinv : (q : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hqpos.ne') (ENNReal.natCast_ne_top q)
      rw [Nat.cast_mul, div_eq_mul_inv, show (q : ℝ≥0∞) ^ 3 = (q : ℝ≥0∞) * ((q : ℝ≥0∞) * q) by ring,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hqpos.ne'))
          (Or.inl (ENNReal.natCast_ne_top _)),
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hqpos.ne'))
          (Or.inl (ENNReal.natCast_ne_top _))]
      calc
        (q : ℝ≥0∞)⁻¹ =
            ((q : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹) * ((q : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹) * (q : ℝ≥0∞)⁻¹ := by
          rw [hinv, one_mul, one_mul]
        _ = (q : ℝ≥0∞) * (q : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹)) := by
          ring
    rw [hq2, ← ENNReal.add_div, ← Nat.cast_add, ← hcard1]
  rw [Game.succProbability, henn]
  apply ENNReal.coe_injective
  rw [ENNReal.coe_toNNReal (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
    (pow_ne_zero 3 (Nat.cast_ne_zero.mpr hqpos.ne'))),
    ENNReal.coe_div (pow_ne_zero 3 (Nat.cast_ne_zero.mpr hqpos.ne'))]
  simp only [ENNReal.coe_natCast, ENNReal.coe_pow, hq]

/-- Any concrete resource predicate `Within` admitting `bdnZeroSigForger P d` at `(n, r)`
cannot satisfy `Game.SuccWithin` below `(q ^ 3 - (q - 1) ^ 3) / q ^ 3`. -/
theorem not_succWithin_bdnEufCmaGame_of_zeroSig (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] {Resource : Type*}
    {Within : ℕ → Resource → Forger P d → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hwithin : Within n r (bdnZeroSigForger P d))
    (hε : ε n r <
      ((P.G₀.order d ^ 3 - (P.G₀.order d - 1) ^ 3 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 3) :
    ¬ Game.SuccWithin (fun A _ => eufCmaGame P d A) Within ε :=
  Game.SuccWithin.not_of_lt n r (bdnZeroSigForger P d) hwithin
    (by rwa [succProbability_bdnEufCmaGame_zeroSig_eq])

end Cslib.Crypto.BDN
