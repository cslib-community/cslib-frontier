/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ChaumBlindRSA.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete security bounds, sharpness, and separations for Chaum blind RSA

This module complements `CslibFrontier.Crypto.Computational.ChaumBlindRSA.{Scheme, Security}`
and `CslibFrontier.Crypto.Protocols.ChaumBlindRSA.Concrete` with concrete game-level security
guarantees, quantitative reduction transfers, and tightness / separation witnesses for word-level
FDH-ROM Chaum blind RSA:

1. **Concrete malicious-signer blindness (`wordBlindnessGame` /
   `wordBlindness_indistinguishableWithin`):**
   Lifts `wordBlindnessView_eq` over any `gen : RSAGen` and key-aware stateful signer and
   distinguisher, giving exact `ε = 0` `Game.IndistinguishableWithin` security across arbitrary
   `(Resource, Within)`.
2. **Concrete `(q, m)` and `(t, q)` `OMUF` to `OMRSA` transfers:**
   - Conditional `Game.SuccWithin` reduction (`succWithin_omufGame_of_omrsa_of_reduction_within`)
     for caller-supplied resource mappings (`#4088`, `#5285`).
   - Exact `(q + m)` query-and-claim transfer (`succWithin_omufGame_withinQueries_of_omrsa`) over
     `WithinOMUFQueries auxLen` / `WithinOMRSAQueries auxLen` and joint time-and-query
     specialization (`succWithin_omufGame_withinTimeAndQueries_of_omrsa`, `r.2 + r.1` queries)
     using `isQueryBounded_omufToOMRSA`. Note (`#5285`): `WithinOMRSAQueries` and
     `ComputesOracleInTime` leave finite-control state count, work-tape count, and description size
     unbounded under pointwise `Game.SuccWithin`.
   - Concrete-to-asymptotic recovery (`omufSecure_of_succWithin`) recovering `OMUFSecure gen` from
     any `Game.SuccWithin (omufGame gen) (WithinOMUFQueries pkLen) ε` that is negligible along
     polynomially bounded `(Q, M)` schedules.
3. **Exact `0`-query `φ(N)⁻¹` information-theoretic bound and sharpness (`OMUF`):**
   - For any `0`-query `OMUF` adversary (regardless of runtime or description size),
     `succProbability_omufGame_zeroQueries_le` bounds `succProbability (omufGame gen A n)` by
     `(∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹).toNNReal`
     (and `(M : ℝ≥0)⁻¹` when supported totients are at least `M`).
   - The uniform `IsOraclePPT` `0`-query constant adversary `trivialZeroQueryOMUF` (outputting
     `[⟨[], 1⟩]`) attains that exact probability (`succProbability_omufGame_trivialZeroQueryOMUF`),
     proving the `φ(N)⁻¹` bound tight and refuting `Game.SuccWithin` below `(M : ℝ≥0)⁻¹` when
     supported totients are at most `M`.
4. **Trapdoor-free `1`-RO-query `e = 1` concrete separation (`eOneIdentityOMUF`):**
   - `eOneIdentityOMUF` queries only the random oracle on `[]` (`1` RO query, `0` blind-signing
     queries, uniform `IsOraclePPT`), achieving exact probability `1` whenever every descriptor in
     `(gen n).support` has `desc.e = 1`, refuting concrete `Game.SuccWithin` below `1` and
     asymptotic `OMUFSecure` for randomized `e = 1` key generators.

## Main definitions

* `Cslib.Crypto.ChaumBlindRSA.wordBlindnessGame`: two-message malicious-signer word blindness
  game over `RSAGen`.
* `Cslib.Crypto.ChaumBlindRSA.WithinOMRSAQueries`,
  `Cslib.Crypto.ChaumBlindRSA.WithinOMUFQueries`,
  `Cslib.Crypto.ChaumBlindRSA.WithinOMUFTimeAndQueries`: concrete query and `(t, q)` resource
  predicates on key words of length at most `auxLen n`.
* `Cslib.Crypto.ChaumBlindRSA.trivialZeroQueryOMUF`: `0`-query uniform strict oracle-PPT
  guesser `[⟨[], 1⟩]`.
* `Cslib.Crypto.ChaumBlindRSA.eOneIdentityOMUF`: trapdoor-free `1`-RO-query, `0`-signing-query
  uniform strict oracle-PPT adversary breaking `e = 1`.

## Main results

* `Cslib.Crypto.ChaumBlindRSA.wordBlindness_indistinguishableWithin`: `ε = 0` concrete
  malicious-signer word blindness across arbitrary `(Resource, Within)`.
* `Cslib.Crypto.ChaumBlindRSA.succWithin_omufGame_of_omrsa_of_reduction_within`,
  `Cslib.Crypto.ChaumBlindRSA.succWithin_omufGame_withinQueries_of_omrsa`,
  `Cslib.Crypto.ChaumBlindRSA.succWithin_omufGame_withinTimeAndQueries_of_omrsa`,
  `Cslib.Crypto.ChaumBlindRSA.omufSecure_of_succWithin`: concrete `OMUF` to `OMRSA` transfers and
  asymptotic `OMUFSecure` recovery.
* `Cslib.Crypto.ChaumBlindRSA.succProbability_omufGame_zeroQueries_le`,
  `Cslib.Crypto.ChaumBlindRSA.succProbability_omufGame_zeroQueries_le_of_totient_ge`,
  `Cslib.Crypto.ChaumBlindRSA.succProbability_omufGame_trivialZeroQueryOMUF`,
  `Cslib.Crypto.ChaumBlindRSA.not_succWithin_omufGame_zeroQuery_of_totient_le`: exact `φ(N)⁻¹`
  `0`-query upper bound and matching tightness witness.
* `Cslib.Crypto.ChaumBlindRSA.succProbability_omufGame_eOneIdentityOMUF_eq_one`,
  `Cslib.Crypto.ChaumBlindRSA.not_succWithin_omufGame_of_eOne`,
  `Cslib.Crypto.ChaumBlindRSA.not_omufSecure_of_frequently_eOne`: randomized `e = 1` concrete and
  asymptotic `OMUFSecure` separations.

## References

* [PointchevalStern2000] D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures
  and Blind Signatures*, J. Cryptology 13(3), 2000.
* M. Bellare, C. Namprempre, D. Pointcheval, M. Semanko, *The One-More-RSA-Inversion Problems and
  the Security of Chaum's Blind Signature Scheme*, J. Cryptology 16(3), 2003 (FC 2001).
* [BonehShoup2023] D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6,
  Sections 3.1, 3.11, 4.1, 10.6.2, 13.1.
-/

public section

namespace Cslib.Crypto.ChaumBlindRSA

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Concrete game-level malicious-signer blindness -/

section ConcreteBlindness

/-- Two-message malicious-signer word blindness game over RSA key generator `gen` for challenge
bit `b`, key-aware stateful word signer `signer`, unit message pair `(m₀, m₁)`, and key-aware
distinguisher `distinguisher`. -/
@[expose] noncomputable def wordBlindnessGame {St : Type} (gen : RSAGen)
    (signer : RSADesc → List Bool × List Bool → PMF (St × List Bool × List Bool))
    (m₀ m₁ : ∀ desc : RSADesc, (ZMod desc.modulus)ˣ) (b : Bool)
    (distinguisher : RSADesc → WordBlindnessView St → PMF Bool) (n : ℕ) : Game :=
  (gen n).bind fun desc =>
    (wordBlindnessView desc (signer desc) (m₀ desc) (m₁ desc) b).bind (distinguisher desc)

/-- For every `RSAGen`, stateful signer, unit digests, and distinguisher, `wordBlindnessGame` has
the exact same distribution for `b = false` and `b = true`. -/
theorem wordBlindnessGame_eq {St : Type} (gen : RSAGen)
    (signer : RSADesc → List Bool × List Bool → PMF (St × List Bool × List Bool))
    (m₀ m₁ : ∀ desc : RSADesc, (ZMod desc.modulus)ˣ)
    (distinguisher : RSADesc → WordBlindnessView St → PMF Bool) (n : ℕ) :
    wordBlindnessGame gen signer m₀ m₁ false distinguisher n =
      wordBlindnessGame gen signer m₀ m₁ true distinguisher n := by
  simp only [wordBlindnessGame]
  congr 1
  funext desc
  rw [wordBlindnessView_eq]

/-- **Concrete `ε = 0` word-level malicious-signer blindness**: holds over any `(Resource, Within)`
predicate on key-aware distinguishers with exact advantage `0`. -/
theorem wordBlindness_indistinguishableWithin {St : Type} {Resource : Type*} (gen : RSAGen)
    (signer : RSADesc → List Bool × List Bool → PMF (St × List Bool × List Bool))
    (m₀ m₁ : ∀ desc : RSADesc, (ZMod desc.modulus)ˣ)
    (Within : ℕ → Resource → (RSADesc → WordBlindnessView St → PMF Bool) → Prop) :
    Game.IndistinguishableWithin
      (wordBlindnessGame gen signer m₀ m₁ false)
      (wordBlindnessGame gen signer m₀ m₁ true)
      Within (fun _ _ => 0) := by
  intro n _ distinguisher _
  rw [wordBlindnessGame_eq]
  simp

end ConcreteBlindness

/-! ### 2. Concrete `(q, m)` and `(t, q)` `OMUF` to `OMRSA` transfers -/

section ConcreteOMUFReduction

/-- Concrete query-budget predicate for `OMRSAAdversary`: on every key word of length at most
`auxLen n`, `B n pkBits` makes at most `q` external oracle calls.

Subject to `#5285`, this bounds query count only and leaves runtime and machine description size
unbounded under pointwise `Game.SuccWithin`. -/
@[expose] def WithinOMRSAQueries (auxLen : ℕ → ℕ) (n q : ℕ) (B : OMRSAAdversary) : Prop :=
  ∀ pkBits : List Bool, pkBits.length ≤ auxLen n → (B n pkBits).IsQueryBounded q

/-- Concrete query-and-claim-count predicate for `OMUFAdversary`: on every key word of length at
most `auxLen n`, `A n pkBits` makes at most `r.1` external oracle calls and outputs claim lists of
length at most `r.2`.

Subject to `#5285`, this leaves runtime and machine description size unbounded under pointwise
`Game.SuccWithin`. -/
@[expose] def WithinOMUFQueries (auxLen : ℕ → ℕ) (n : ℕ) (r : ℕ × ℕ)
    (A : OMUFAdversary) : Prop :=
  ∀ pkBits : List Bool, pkBits.length ≤ auxLen n →
    (A n pkBits).IsQueryBounded r.1 ∧ ∀ claims ∈ OracleComp.support (A n pkBits),
      claims.length ≤ r.2

/-- Concrete `(t, q)` halting-time and query-count predicate for `OMUFAdversary` on key words of
length at most `auxLen n`: `r.1` bounds halting steps via `Game.WithinOracleTimeUpTo` and `r.2`
bounds external queries.

Subject to `#5285`, `ComputesOracleInTime` leaves control-state count, work-tape count, and
encoded description size unbounded under pointwise `Game.SuccWithin`. -/
@[expose] def WithinOMUFTimeAndQueries (auxLen : ℕ → ℕ) (n : ℕ) (r : ℕ × ℕ)
    (A : OMUFAdversary) : Prop :=
  Game.WithinOracleTimeUpTo (encList encClaim) auxLen n r.1 A ∧
    ∀ pkBits : List Bool, pkBits.length ≤ auxLen n → (A n pkBits).IsQueryBounded r.2

/-- **Conditional concrete `OMUF` to `OMRSA` transfer step (`#4088`, `#5285`)**: lifts any
caller-supplied resource map `mapRes` preserved by `omufToOMRSA` (`hwithin`) into a zero-loss
`Game.SuccWithin` transfer from `omrsaGame gen` to `omufGame gen`. -/
theorem succWithin_omufGame_of_omrsa_of_reduction_within
    {ResourceOMRSA ResourceOMUF : Type*} {gen : RSAGen}
    {WithinOMRSA : ℕ → ResourceOMRSA → OMRSAAdversary → Prop}
    {WithinOMUF : ℕ → ResourceOMUF → OMUFAdversary → Prop}
    {ε : ℕ → ResourceOMRSA → ℝ≥0}
    (mapRes : ℕ → ResourceOMUF → ResourceOMRSA)
    (hwithin : ∀ n r A, WithinOMUF n r A → WithinOMRSA n (mapRes n r) (omufToOMRSA A))
    (homrsa : Game.SuccWithin (omrsaGame gen) WithinOMRSA ε) :
    Game.SuccWithin (omufGame gen) WithinOMUF (fun n r => ε n (mapRes n r)) := by
  simpa using Game.SuccWithin.of_reduction homrsa omufToOMRSA mapRes (fun _ _ => 1)
    (fun _ _ => 0) hwithin fun n _ A _ => by
      simpa using succProbability_omufGame_le gen A n

/-- **Concrete `(q, m)` query-bounded `OMUF` to `OMRSA` transfer**: `omufToOMRSA A` turns an
`OMUF` adversary making at most `r.1` queries and emitting at most `r.2` claims on keys of length
at most `auxLen n` into an `OMRSA` adversary making at most `r.1 + r.2` queries. -/
theorem succWithin_omufGame_withinQueries_of_omrsa {gen : RSAGen} (auxLen : ℕ → ℕ)
    {ε : ℕ → ℕ → ℝ≥0}
    (homrsa : Game.SuccWithin (omrsaGame gen) (WithinOMRSAQueries auxLen) ε) :
    Game.SuccWithin (omufGame gen) (WithinOMUFQueries auxLen) (fun n r => ε n (r.1 + r.2)) :=
  succWithin_omufGame_of_omrsa_of_reduction_within
    (WithinOMRSA := WithinOMRSAQueries auxLen) (WithinOMUF := WithinOMUFQueries auxLen)
    (fun _ (r : ℕ × ℕ) => r.1 + r.2)
    (fun _ _ _ hA pkBits hpk =>
      let ⟨hq, hm⟩ := hA pkBits hpk
      isQueryBounded_omufToOMRSA hq hm)
    homrsa

private noncomputable def popListOracle :
    Bool × List Bool → List (List Bool) → PMF (List Bool × List (List Bool))
  | _, [] => PMF.pure ([], [])
  | _, y :: ys => PMF.pure (y, ys)

private theorem mem_support_runWith_popListOracle_of_mem_support {α : Type} :
    ∀ (p : FunctionOracleComp Bool α) {x : α}, x ∈ OracleComp.support p →
      ∃ ans s', (x, s') ∈ (ProbOracleComp.runWith popListOracle p ans).support
  | .pure a, x, hx => by
    have hax : x = a := by simpa [OracleComp.support] using hx
    subst hax
    refine ⟨[], [], ?_⟩
    have hrun : ProbOracleComp.runWith popListOracle (pure x) [] = PMF.pure (x, []) :=
      ProbOracleComp.runWith_pure popListOracle x []
    change (x, []) ∈ (ProbOracleComp.runWith popListOracle (pure x) []).support
    rw [hrun]
    simp
  | .liftBind q cont, x, hx => by
    simp only [OracleComp.support, OracleComp.supportWith, Set.mem_iUnion, exists_prop] at hx
    obtain ⟨a, -, hca⟩ := hx
    obtain ⟨ans, s', hrun⟩ := mem_support_runWith_popListOracle_of_mem_support (cont a) hca
    cases q with
    | inl m =>
      refine ⟨ans, s', ?_⟩
      have hrunEq : ProbOracleComp.runWith popListOracle
          (PFunctor.FreeM.liftBind (Sum.inl m) cont) ans =
          ((ProbComp.unifOracle m).bind fun a' => PMF.pure (a', ans)).bind fun res =>
            ProbOracleComp.runWith popListOracle (cont res.1) res.2 := rfl
      rw [hrunEq, PMF.bind_bind]
      simp only [PMF.pure_bind, PMF.mem_support_bind_iff]
      exact ⟨a, PMF.mem_support_uniformOfFintype a, hrun⟩
    | inr req =>
      refine ⟨a :: ans, s', ?_⟩
      have hrunEq : ProbOracleComp.runWith popListOracle
          (PFunctor.FreeM.liftBind (Sum.inr req) cont) (a :: ans) =
          (popListOracle req (a :: ans)).bind fun res =>
            ProbOracleComp.runWith popListOracle (cont res.1) res.2 := rfl
      rw [hrunEq]
      simp only [popListOracle, PMF.pure_bind]
      exact hrun

private theorem length_le_encList_claims (claims : List Claim) :
    claims.length ≤ (encList encClaim claims).length := by
  simp only [length_encList]
  induction claims with
  | nil => simp
  | cons c cs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem support_length_le_of_computesOracleInTime {t : ℕ → ℕ → ℕ} {A : OMUFAdversary}
    (ht : ComputesOracleInTime (encList encClaim) t A) (n : ℕ) (pkBits : List Bool)
    {claims : List Claim} (hc : claims ∈ OracleComp.support (A n pkBits)) :
    claims.length ≤ t n pkBits.length := by
  obtain ⟨ans, s', hrun⟩ := mem_support_runWith_popListOracle_of_mem_support (A n pkBits) hc
  have hlen := ht.length_le n pkBits popListOracle ans s' hrun
  exact (length_le_encList_claims claims).trans hlen

/-- Every `(t, q)` halting-time and query-bounded `OMUF` adversary on keys of length at most
`auxLen n` satisfies `WithinOMUFQueries auxLen n (q, t)`. -/
theorem withinOMUFQueries_of_withinOMUFTimeAndQueries {auxLen : ℕ → ℕ} {n t q : ℕ}
    {A : OMUFAdversary} (h : WithinOMUFTimeAndQueries auxLen n (t, q) A) :
    WithinOMUFQueries auxLen n (q, t) A := by
  obtain ⟨⟨T, hTle, hT⟩, hq⟩ := h
  intro pkBits hpk
  refine ⟨hq pkBits hpk, fun claims hc => ?_⟩
  exact (support_length_le_of_computesOracleInTime hT n pkBits hc).trans (hTle pkBits.length hpk)

/-- **Concrete `(t, q, ε)` `OMUF` to `OMRSA` transfer**: an `OMUF` adversary running in `r.1` steps
with `r.2` queries on keys up to `auxLen n` reduces to an `OMRSA` adversary making at most
`r.2 + r.1` queries. -/
theorem succWithin_omufGame_withinTimeAndQueries_of_omrsa {gen : RSAGen} (auxLen : ℕ → ℕ)
    {ε : ℕ → ℕ → ℝ≥0}
    (homrsa : Game.SuccWithin (omrsaGame gen) (WithinOMRSAQueries auxLen) ε) :
    Game.SuccWithin (omufGame gen) (WithinOMUFTimeAndQueries auxLen)
      (fun n r => ε n (r.2 + r.1)) :=
  Game.SuccWithin.of_within
    (succWithin_omufGame_withinQueries_of_omrsa auxLen homrsa)
    (fun _ (r : ℕ × ℕ) => (r.2, r.1))
    (fun _ _ _ h => withinOMUFQueries_of_withinOMUFTimeAndQueries h)

/-- **Concrete-to-asymptotic `OMUFSecure` recovery**: any `Game.SuccWithin` bound against
`WithinOMUFQueries pkLen` whose error surface `ε n (Q n, M n)` is negligible for all polynomially
bounded `(Q, M)` schedules implies asymptotic `OMUFSecure gen` against uniform strict oracle-PPT
adversaries whenever `pkLen` is polynomially bounded. -/
theorem omufSecure_of_succWithin {gen : RSAGen} {pkLen : ℕ → ℕ}
    (hpkPoly : PolynomiallyBounded pkLen)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hconc : Game.SuccWithin (omufGame gen) (WithinOMUFQueries pkLen) ε)
    (hneg : ∀ Q M : ℕ → ℕ, PolynomiallyBounded Q → PolynomiallyBounded M →
      Negligible fun n => ε n (Q n, M n)) :
    OMUFSecure gen := by
  intro A hA
  obtain ⟨T, hTpoly, hT⟩ := isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp hA
  obtain ⟨c, d, hTle⟩ := hTpoly.exists_le
  let B : ℕ → ℕ := fun n => c * (n + pkLen n + 1) ^ d
  have hB : PolynomiallyBounded B :=
    (PolynomiallyBounded.const c).mul (((PolynomiallyBounded.id.add hpkPoly).add (.const 1)).pow d)
  refine negligible_of_le (hneg B B hB hB) fun n => ?_
  refine hconc n (B n, B n) A fun pkBits hpk => ?_
  have hTbound : T n pkBits.length ≤ B n := by
    calc
      T n pkBits.length ≤ c * (n + pkBits.length + 1) ^ d := hTle (n, pkBits.length)
      _ ≤ c * (n + pkLen n + 1) ^ d := by
        gcongr
  exact ⟨(hT.isQueryBounded n pkBits).mono hTbound,
    fun claims hc => (support_length_le_of_computesOracleInTime hT n pkBits hc).trans hTbound⟩

end ConcreteOMUFReduction

/-! ### 3. Information-theoretic `0`-query `φ(N)⁻¹` bound and sharpness (`OMUF`) -/

section ZeroQuerySharpness

private theorem unitResidue_val_injective (desc : RSADesc) :
    Function.Injective fun u : (ZMod desc.modulus)ˣ => (desc.unitResidue u : ℕ) := by
  intro u₁ u₂ h
  have hval : (u₁ : ZMod desc.modulus).val = (u₂ : ZMod desc.modulus).val :=
    Fin.val_eq_of_eq (Fin.ext h)
  exact Units.ext (ZMod.val_injective desc.modulus hval)

private theorem sampleUnitResidue_apply_le (desc : RSADesc) (y : ℕ) :
    sampleUnitResidue desc y ≤ (desc.modulus.totient : ℝ≥0∞)⁻¹ := by
  rw [sampleUnitResidue, PMF.monad_map_eq_map, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, ZMod.card_units_eq_totient]
  by_cases h : ∃ u : (ZMod desc.modulus)ˣ, y = (desc.unitResidue u : ℕ)
  · obtain ⟨u₀, rfl⟩ := h
    rw [Finset.sum_eq_single u₀]
    · simp
    · intro u _ hne
      have hne' : (desc.unitResidue u₀ : ℕ) ≠ (desc.unitResidue u : ℕ) :=
        (unitResidue_val_injective desc).ne hne.symm
      simp [hne']
    · simp
  · push Not at h
    simp [h]

private theorem sampleUnitResidue_apply_one (desc : RSADesc) :
    sampleUnitResidue desc 1 = (desc.modulus.totient : ℝ≥0∞)⁻¹ := by
  rw [sampleUnitResidue, PMF.monad_map_eq_map, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, ZMod.card_units_eq_totient]
  have h1 : (desc.unitResidue 1 : ℕ) = 1 := by
    simp [RSADesc.unitResidue, @ZMod.val_one desc.modulus ⟨desc.modulus_gt_one⟩]
  rw [Finset.sum_eq_single (1 : (ZMod desc.modulus)ˣ)]
  · simp [h1]
  · intro u _ hne
    have hne1 : (desc.unitResidue u : ℕ) ≠ 1 := by
      rw [← h1]
      exact (unitResidue_val_injective desc).ne hne
    simp [hne1.symm]
  · simp

private theorem verify_eq_true_iff_powMod (desc : RSADesc) {y sig : ℕ}
    (hy : y ∈ (sampleUnitResidue desc).support) :
    verify desc.publicKey y sig = true ↔
      sig < desc.modulus ∧ Nat.Coprime sig desc.modulus ∧
        powMod desc.modulus sig desc.e = y := by
  have hyLt := (mem_support_sampleUnitResidue hy).1
  simp [verify]

private theorem omufVerifyClaims_cons_nil_apply_true_le (desc : RSADesc) (c : Claim)
    (cs : List Claim) :
    ((Prod.fst <$> omufVerifyClaims desc (c :: cs) []) : PMF Bool) true ≤
      (desc.modulus.totient : ℝ≥0∞)⁻¹ := by
  dsimp only [omufVerifyClaims, memoize, List.lookup_nil]
  rw [PMF.monad_map_eq_map, PMF.monad_bind_eq_bind, PMF.monad_bind_eq_bind, PMF.map_bind,
    PMF.bind_bind, PMF.bind_apply]
  trans ∑' y : ℕ, sampleUnitResidue desc y *
      if y = powMod desc.modulus c.signature desc.e then (1 : ℝ≥0∞) else 0
  · refine tsum_le_tsum fun y => ?_
    by_cases hy : y ∈ (sampleUnitResidue desc).support
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      by_cases hv : verify desc.publicKey y c.signature = true
      · have hpow : y = powMod desc.modulus c.signature desc.e :=
          ((verify_eq_true_iff_powMod desc hy).mp hv).2.2.symm
        simp only [hpow, ↓reduceIte]
        exact PMF.coe_le_one _ _
      · simp only [PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.monad_bind_eq_bind,
          PMF.map_bind, hv, Bool.false_and, PMF.pure_map]
        rw [PMF.bind_apply]
        simp [PMF.pure_apply]
    · have hz : sampleUnitResidue desc y = 0 := (PMF.apply_eq_zero_iff _ _).mpr hy
      simp [hz]
  · rw [tsum_eq_single (powMod desc.modulus c.signature desc.e)]
    · simpa using sampleUnitResidue_apply_le desc (powMod desc.modulus c.signature desc.e)
    · intro y hy
      simp [hy]

private theorem runWith_constPure_snd_eq {α σ : Type} (s₀ : σ)
    (p : FunctionOracleComp Bool α) :
    ∀ (x : α) (s' : σ),
      (x, s') ∈ (ProbOracleComp.runWith
        (fun (_ : Bool × List Bool) (st : σ) => PMF.pure (([] : List Bool), st)) p s₀).support →
      s' = s₀ := by
  let dummy : Bool × List Bool → StateT σ PMF (List Bool) :=
    fun _ st => PMF.pure ([], st)
  change ∀ (x : α) (s' : σ), (x, s') ∈ (ProbOracleComp.runWith dummy p s₀).support → s' = s₀
  induction p with
  | pure a =>
    intro x s' hx
    have hrun : ProbOracleComp.runWith dummy (pure a) s₀ = PMF.pure (a, s₀) :=
      ProbOracleComp.runWith_pure dummy a s₀
    change (x, s') ∈ (ProbOracleComp.runWith dummy (pure a) s₀).support at hx
    rw [hrun] at hx
    simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
    exact hx.2
  | liftBind q cont ih =>
    intro x s' hx
    cases q with
    | inl m =>
      have hrunEq : ProbOracleComp.runWith dummy
          (PFunctor.FreeM.liftBind (Sum.inl m) cont) s₀ =
          ((ProbComp.unifOracle m).bind fun a => PMF.pure (a, s₀)).bind fun res =>
            ProbOracleComp.runWith dummy (cont res.1) res.2 := rfl
      rw [hrunEq, PMF.bind_bind] at hx
      simp only [PMF.pure_bind, PMF.mem_support_bind_iff] at hx
      rcases hx with ⟨a, -, ha⟩
      exact ih a x s' ha
    | inr req =>
      have hrunEq : ProbOracleComp.runWith dummy
          (PFunctor.FreeM.liftBind (Sum.inr req) cont) s₀ =
          (PMF.pure (([] : List Bool), s₀)).bind fun res =>
            ProbOracleComp.runWith dummy (cont res.1) res.2 := rfl
      rw [hrunEq, PMF.pure_bind] at hx
      exact ih [] x s' hx

private theorem omufExperiment_zeroQueries_apply_true_le (desc : RSADesc) (A : OMUFAdversary)
    (n : ℕ) (hq : (A n (encRSAPublicKey desc.publicKey)).IsQueryBounded 0) :
    (omufExperiment desc A n) true ≤ (desc.modulus.totient : ℝ≥0∞)⁻¹ := by
  let dummyOracle : Bool × List Bool → StateT (List (List Bool × ℕ) × ℕ) PMF (List Bool) :=
    fun _ st => PMF.pure ([], st)
  rw [omufExperiment]
  have hzero :=
    ProbOracleComp.runWith_of_isQueryBounded_zero (omufOracle desc) dummyOracle hq ([], 0)
  rw [hzero]
  simp only [PMF.monad_bind_eq_bind, PMF.bind_apply]
  trans ∑' p : List Claim × List (List Bool × ℕ) × ℕ,
      (ProbOracleComp.runWith dummyOracle (A n (encRSAPublicKey desc.publicKey)) ([], 0)) p *
        (desc.modulus.totient : ℝ≥0∞)⁻¹
  · refine tsum_le_tsum fun ⟨claims, cache, signCount⟩ => ?_
    by_cases hp : (claims, cache, signCount) ∈
        (ProbOracleComp.runWith dummyOracle (A n (encRSAPublicKey desc.publicKey)) ([], 0)).support
    · have hst := runWith_constPure_snd_eq ([], 0) (A n (encRSAPublicKey desc.publicKey))
        claims (cache, signCount) hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      cases claims with
      | nil => simp
      | cons c cs =>
        split_ifs with hcond
        · simpa using omufVerifyClaims_cons_nil_apply_true_le desc c cs
        · simp
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hp]
      simp
  · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Information-theoretic `0`-query `φ(N)⁻¹` upper bound (`OMUF`)**: every adversary making `0`
oracle queries on all inputs (regardless of runtime or description size) succeeds in `omufGame gen`
at most at `(∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹).toNNReal`. -/
theorem succProbability_omufGame_zeroQueries_le (gen : RSAGen) (A : OMUFAdversary) (n : ℕ)
    (hq : ∀ pkBits : List Bool, (A n pkBits).IsQueryBounded 0) :
    Game.succProbability (omufGame gen A n) ≤
      (∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹).toNNReal := by
  refine ENNReal.toNNReal_mono ?_ ?_
  · refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
    calc
      ∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹
          ≤ ∑' desc : RSADesc, gen n desc * 1 :=
        tsum_le_tsum fun desc => mul_le_mul_of_nonneg_left (by
          rw [ENNReal.inv_le_one]
          exact_mod_cast Nat.totient_pos.mpr desc.modulus_pos) zero_le
      _ = 1 := by simp
  · simp only [omufGame, PMF.bind_apply]
    exact tsum_le_tsum fun desc =>
      mul_le_mul_of_nonneg_left (omufExperiment_zeroQueries_apply_true_le desc A n
        (hq (encRSAPublicKey desc.publicKey))) zero_le

/-- Whenever every descriptor in `(gen n).support` has `M ≤ desc.modulus.totient` with `0 < M`,
every `0`-query `OMUF` adversary has success probability at most `(M : ℝ≥0)⁻¹`. -/
theorem succProbability_omufGame_zeroQueries_le_of_totient_ge (gen : RSAGen) (A : OMUFAdversary)
    (n M : ℕ) (hM : 0 < M)
    (htot : ∀ desc ∈ (gen n).support, M ≤ desc.modulus.totient)
    (hq : ∀ pkBits : List Bool, (A n pkBits).IsQueryBounded 0) :
    Game.succProbability (omufGame gen A n) ≤ (M : ℝ≥0)⁻¹ := by
  have hle := succProbability_omufGame_zeroQueries_le gen A n hq
  refine hle.trans (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_)
  calc
    ∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹
        ≤ ∑' desc : RSADesc, gen n desc * ((M : ℝ≥0) : ℝ≥0∞)⁻¹ := by
      refine tsum_le_tsum fun desc => ?_
      by_cases hd : desc ∈ (gen n).support
      · refine mul_le_mul_of_nonneg_left ?_ zero_le
        exact ENNReal.inv_le_inv.mpr (by exact_mod_cast htot desc hd)
      · have hz : gen n desc = 0 := (PMF.apply_eq_zero_iff _ _).mpr hd
        simp [hz]
    _ = ((M : ℝ≥0) : ℝ≥0∞)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ = (((M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr hM.ne')]

/-- Trivial `0`-query uniform strict oracle-PPT `OMUF` guesser outputting `[⟨[], 1⟩]`. -/
@[expose] def trivialZeroQueryOMUF : OMUFAdversary := fun _ _ => pure [⟨[], 1⟩]

/-- `trivialZeroQueryOMUF` makes `0` external queries and emits `1` claim on every input. -/
theorem withinOMUFQueries_trivialZeroQueryOMUF (auxLen : ℕ → ℕ) (n : ℕ) {q m : ℕ}
    (hm : 1 ≤ m) :
    WithinOMUFQueries auxLen n (q, m) trivialZeroQueryOMUF := by
  intro _ _
  refine ⟨.pure _ q, fun claims hc => ?_⟩
  have hEq : claims = [⟨[], 1⟩] := by simpa [trivialZeroQueryOMUF, OracleComp.support] using hc
  subst hEq
  simpa using hm

/-- `trivialZeroQueryOMUF` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_trivialZeroQueryOMUF : IsOraclePPT (encList encClaim) trivialZeroQueryOMUF := by
  have hconst : ComputableInPolyTime
      (fun _ : ℕ × List Bool => ([⟨[], 1⟩] : List Claim))
      (encProd encUnary encBits) (encList encClaim) :=
    ComputableInPolyTime.const ([⟨[], 1⟩] : List Claim)
  exact hconst.isOraclePPTOn

private theorem verify_one_eq_true_iff (desc : RSADesc) {y : ℕ}
    (hy : y ∈ (sampleUnitResidue desc).support) :
    verify desc.publicKey y 1 = true ↔ y = 1 := by
  rw [verify_eq_true_iff_powMod desc hy]
  have hpow : powMod desc.modulus 1 desc.e = 1 := by
    rw [powMod_of_ne_zero desc.modulus_pos.ne', one_pow, Nat.mod_eq_of_lt desc.modulus_gt_one]
  exact ⟨fun ⟨_, _, h⟩ => hpow ▸ h.symm,
    fun hy1 => ⟨desc.modulus_gt_one, Nat.coprime_one_left _, hpow.trans hy1.symm⟩⟩

private theorem omufExperiment_trivialZeroQueryOMUF (desc : RSADesc) (n : ℕ) :
    (omufExperiment desc trivialZeroQueryOMUF n) true = (desc.modulus.totient : ℝ≥0∞)⁻¹ := by
  simp only [omufExperiment, trivialZeroQueryOMUF, ProbOracleComp.runWith_pure,
    PMF.monad_bind_eq_bind, PMF.pure_bind, List.map_cons, List.map_nil,
    List.length_cons, List.length_nil, Nat.zero_add, Nat.zero_lt_one, and_true,
    omufVerifyClaims, memoize, List.lookup_nil, PMF.monad_map_eq_map, PMF.map_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind]
  split_ifs with hcond
  · rw [PMF.bind_apply]
    simp only [PMF.pure_map, PMF.pure_apply, Bool.and_true, mul_ite, mul_one, mul_zero]
    rw [tsum_eq_single (1 : ℕ)]
    · have h1 : verify desc.publicKey 1 1 = true := by
        refine decide_eq_true ⟨desc.modulus_gt_one, Nat.coprime_one_left _, ?_⟩
        rw [RSADesc.publicKey, powMod_of_ne_zero desc.modulus_pos.ne', one_pow,
          Nat.mod_eq_of_lt desc.modulus_gt_one]
      simp [h1, sampleUnitResidue_apply_one desc]
    · intro y hy
      by_cases hsup : y ∈ (sampleUnitResidue desc).support
      · have hne : verify desc.publicKey y 1 = false := by
          rw [Bool.eq_false_iff, ne_eq, verify_one_eq_true_iff desc hsup]
          exact hy
        simp [hne]
      · have hz : sampleUnitResidue desc y = 0 := (PMF.apply_eq_zero_iff _ _).mpr hsup
        simp [hz]
  · exact absurd (by decide) hcond

/-- **Exact `φ(N)⁻¹` sharpness witness**: `trivialZeroQueryOMUF` achieves exact success
probability `(∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹).toNNReal` in
`omufGame gen`. -/
theorem succProbability_omufGame_trivialZeroQueryOMUF (gen : RSAGen) (n : ℕ) :
    Game.succProbability (omufGame gen trivialZeroQueryOMUF n) =
      (∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹).toNNReal := by
  have happly : (omufGame gen trivialZeroQueryOMUF n) true =
      ∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹ := by
    simp only [omufGame, PMF.bind_apply]
    exact tsum_congr fun desc => by rw [omufExperiment_trivialZeroQueryOMUF desc n]
  rw [Game.succProbability, happly]

/-- Concrete `Game.SuccWithin` lower-bound refutation from `trivialZeroQueryOMUF`: whenever every
descriptor in `(gen n₀).support` has totient at most `M` (`0 < M`), no adversary class
`Within` admitting `trivialZeroQueryOMUF` at `(n₀, r)` can achieve `Game.SuccWithin` strictly
below `(M : ℝ≥0)⁻¹`. -/
theorem not_succWithin_omufGame_zeroQuery_of_totient_le {Resource : Type*} (gen : RSAGen)
    {Within : ℕ → Resource → OMUFAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n₀ M : ℕ} {r : Resource} (hM : 0 < M)
    (htot : ∀ desc ∈ (gen n₀).support, desc.modulus.totient ≤ M)
    (hW : Within n₀ r trivialZeroQueryOMUF) (hε : ε n₀ r < (M : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (omufGame gen) Within ε := by
  refine Game.SuccWithin.not_of_lt n₀ r trivialZeroQueryOMUF hW ?_
  rw [succProbability_omufGame_trivialZeroQueryOMUF]
  refine lt_of_lt_of_le hε (ENNReal.coe_le_coe.mp ?_)
  rw [ENNReal.coe_toNNReal (by
    refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
    calc
      ∑' desc : RSADesc, gen n₀ desc * (desc.modulus.totient : ℝ≥0∞)⁻¹
          ≤ ∑' desc : RSADesc, gen n₀ desc * 1 :=
        tsum_le_tsum fun desc => mul_le_mul_of_nonneg_left (by
          rw [ENNReal.inv_le_one]
          exact_mod_cast Nat.totient_pos.mpr desc.modulus_pos) zero_le
      _ = 1 := by simp)]
  rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr hM.ne')]
  calc
    ((M : ℝ≥0∞)⁻¹) = ∑' desc : RSADesc, gen n₀ desc * ((M : ℝ≥0∞)⁻¹) := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ ∑' desc : RSADesc, gen n₀ desc * (desc.modulus.totient : ℝ≥0∞)⁻¹ := by
      refine tsum_le_tsum fun desc => ?_
      by_cases hd : desc ∈ (gen n₀).support
      · refine mul_le_mul_of_nonneg_left ?_ zero_le
        exact ENNReal.inv_le_inv.mpr (by exact_mod_cast htot desc hd)
      · have hz : gen n₀ desc = 0 := (PMF.apply_eq_zero_iff _ _).mpr hd
        simp [hz]

end ZeroQuerySharpness

/-! ### 4. Trapdoor-free `1`-RO-query `e = 1` concrete and asymptotic separation (`OMUF`) -/

section EOneSeparation

/-- Trapdoor-free uniform strict oracle-PPT `OMUF` breaker for `e = 1`: makes `0` blind-signing
queries, queries the random oracle once on `[]` (reading up to `pkBits.length` bits), and returns
the decoded unit digest `[⟨[], y⟩]`. -/
@[expose] def eOneIdentityOMUF : OMUFAdversary := fun _ pkBits => do
  let yWord ← List.take pkBits.length <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, [])
  pure [⟨[], Decoder.nat.decode yWord⟩]

/-- `eOneIdentityOMUF` makes at most `q` queries and returns at most `m` claims whenever `1 ≤ q`
and `1 ≤ m`. -/
theorem withinOMUFQueries_eOneIdentityOMUF (auxLen : ℕ → ℕ) (n : ℕ) {q m : ℕ}
    (hq : 1 ≤ q) (hm : 1 ≤ m) :
    WithinOMUFQueries auxLen n (q, m) eOneIdentityOMUF := by
  intro pkBits _
  refine ⟨?_, fun claims hc => ?_⟩
  · simp only [eOneIdentityOMUF, bind_pure_comp]
    exact (((ProbOracleComp.IsQueryBounded.query (true, [])).bind fun _ => .pure _ 0).mono hq)
  · dsimp only [eOneIdentityOMUF] at hc
    supp_cases hc with ⟨_, -, rfl⟩
    simpa using hm

/-- `eOneIdentityOMUF` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_eOneIdentityOMUF : IsOraclePPT (encList encClaim) eOneIdentityOMUF := by
  let encIn := encProd encUnary encBits
  have hy : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => Decoder.nat.decode q.2)
      (encProd encIn encBits) encNat :=
    Decoder.nat.computableInPolyTime.comp (ComputableInPolyTime.snd encIn encBits)
  realize_ppt [eOneIdentityOMUF]

private theorem succProbability_omufExperiment_eOneIdentityOMUF {desc : RSADesc}
    (he : desc.e = 1) (n : ℕ) :
    (omufExperiment desc eOneIdentityOMUF n) true = 1 := by
  simp only [omufExperiment, eOneIdentityOMUF, omufOracle, memoize, List.lookup_nil,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, PMF.map, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind,
    Prod.map_apply, id_eq, Function.comp_def]
  trans ((sampleUnitResidue desc).bind fun _ => PMF.pure true) true
  · congr 1
    refine Probability.PMF.bind_congr_on_support (sampleUnitResidue desc) _ _ fun y hy => ?_
    have hyB := mem_support_sampleUnitResidue hy
    have htake : (encNat y).take (encRSAPublicKey desc.publicKey).length = encNat y :=
      List.take_of_length_le (length_encNat_le_encRSAPublicKey desc.publicKey hyB.1)
    have hver : verify desc.publicKey y y = true := by
      refine decide_eq_true ⟨hyB.1, hyB.2, ?_⟩
      rw [RSADesc.publicKey, he, powMod_of_ne_zero desc.modulus_pos.ne', pow_one,
        Nat.mod_eq_of_lt hyB.1]
    have hlook : ([([], y)] : List (List Bool × ℕ)).lookup [] = some y := by simp
    rw [PMF.monad_pure_eq_pure, PMF.pure_bind, htake, Decoder.nat.decode_enc]
    simp [omufVerifyClaims, memoize, hlook, hver]
  · simp

/-- **Exact `= 1` trapdoor-free break for any randomized `e = 1` RSA key generator**: whenever
every descriptor in `(gen n).support` has `desc.e = 1`, `eOneIdentityOMUF` makes `1` RO query, `0`
blind-signing queries, and wins `omufGame gen` with probability `1`. -/
theorem succProbability_omufGame_eOneIdentityOMUF_eq_one {gen : RSAGen} {n : ℕ}
    (he : ∀ desc ∈ (gen n).support, desc.e = 1) :
    Game.succProbability (omufGame gen eOneIdentityOMUF n) = 1 := by
  have hprob : (omufGame gen eOneIdentityOMUF n) true = 1 := by
    simp only [omufGame, PMF.bind_apply]
    trans ∑' desc : RSADesc, gen n desc * 1
    · refine tsum_congr fun desc => ?_
      by_cases hd : desc ∈ (gen n).support
      · rw [succProbability_omufExperiment_eOneIdentityOMUF (he desc hd) n]
      · have hz : gen n desc = 0 := (PMF.apply_eq_zero_iff _ _).mpr hd
        simp [hz]
    · simp
  simp [Game.succProbability, hprob]

/-- Concrete `Game.SuccWithin` refutation for randomized `e = 1` key generators: any adversary
class `Within` admitting `eOneIdentityOMUF` at `(n₀, r)` fails `Game.SuccWithin` below `1`. -/
theorem not_succWithin_omufGame_of_eOne {Resource : Type*} {gen : RSAGen}
    {Within : ℕ → Resource → OMUFAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n₀ : ℕ} {r : Resource} (he : ∀ desc ∈ (gen n₀).support, desc.e = 1)
    (hW : Within n₀ r eOneIdentityOMUF) (hε : ε n₀ r < 1) :
    ¬ Game.SuccWithin (omufGame gen) Within ε :=
  Game.SuccWithin.not_of_lt n₀ r eOneIdentityOMUF hW (by
    simpa [succProbability_omufGame_eOneIdentityOMUF_eq_one he] using hε)

/-- **Asymptotic `OMUFSecure` separation for randomized `e = 1` key generators**: whenever `gen`
frequently generates `e = 1` RSA keys, `OMUFSecure gen` fails unconditionally via the
trapdoor-free `1`-query adversary `eOneIdentityOMUF`. -/
theorem not_omufSecure_of_frequently_eOne {gen : RSAGen}
    (hfreq : ∃ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support, desc.e = 1) :
    ¬ OMUFSecure gen := by
  intro hsec
  have hneg := hsec eOneIdentityOMUF isOraclePPT_eOneIdentityOMUF
  exact not_negligible_of_frequently_ge one_ne_zero
    (hfreq.mono fun n hn => by rw [succProbability_omufGame_eOneIdentityOMUF_eq_one hn]) hneg

end EOneSeparation

end Cslib.Crypto.ChaumBlindRSA
