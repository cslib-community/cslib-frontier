/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.Malleability
public import CslibFrontier.Crypto.Computational.Encryption.EncForge
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Concrete security of fresh-message encryption unforgeability (`EncForge`)

Concrete `Game.SuccWithin` transfers, `ciPairOracle` joint-oracle bounds, concrete-to-asymptotic
bridges, and certified `0`-query and `1`-query forgery refutations for
`Cslib.Crypto.SymmetricCipher.encForgeGame` and `Cslib.Crypto.SymmetricCipher.EncForge`:

* **Concrete `CI ⇒ EncForge` and `ciPairOracle` transfers:** `encForge_succWithin_of_ci` transfers
  concrete `(Within, ε)` ciphertext-integrity bounds to `encForgeGame` with zero overhead and zero
  loss; `eval_ciPairOracle_pair_projections` packages the `Prod.fst`/`Prod.snd` projection laws
  linking `encForgeOracle` and `ciEncryptionOracle` to `ciPairOracle`.
* **Concrete Encrypt-then-MAC `EUFCMA ⇒ EncForge` transfers:**
  `encryptThenMAC_encForge_succWithin_withinQueries_of_eufCma` preserves exact query counts `q`
  under `Game.WithinQueries` via `isQueryBounded_etmToMACForger`, and
  `encryptThenMAC_encForge_succWithin_of_eufCma` states the general resource-mapped step transfer
  (#5285, #11120) for arbitrary `{SourceWithin}` / `{TargetWithin}`.
* **Concrete-to-asymptotic bridges:** `EncForge.of_succWithin_withinQueries` and
  `EncForge.of_succWithin_withinTimeAndQueries` lift concrete `(q, ε)` and `(t, q, ε)` bounds to
  `E.EncForge`.
* **Certified `0`-query and `1`-query separations:** `echoForgeCipher` is broken in `0` queries by
  `zeroQueryConstForger` with probability `1` (`not_echoForgeCipher_encForge_succWithin_lt`);
  `keyTagXorCipher` (authenticated-tag one-time XOR without ciphertext freshness protection) is
  `2⁻ⁿ`-secure against every `0`-query adversary
  (`succProbability_encForgeGame_keyTagXorCipher_zeroQueries_le`,
  `keyTagXorCipher_zeroQuery_succWithin`) yet is broken with probability `1` in `1` query for every
  `n ≥ 1` by
  `maulCIAdversary (fun n ct => ct.take n ++ flipHead (ct.drop n)) false (fun n => 2 * n)`
  (`not_keyTagXorCipher_encForge_succWithin_lt`, `not_keyTagXorCipher_encForge`), alongside the
  general concrete `ciGame` maul refutation `not_ciGame_succWithin_lt_of_maul`.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

namespace SymmetricCipher

/-! ### Concrete `CI ⇒ EncForge` transfer, `ciPairOracle`, and asymptotic bridges -/

/-- Zero-loss, zero-overhead concrete `CI ⇒ EncForge` transfer over any resource predicate `Within`.
-/
theorem encForge_succWithin_of_ci {Resource : Type*} (E : SymmetricCipher)
    {Within : ℕ → Resource → CIAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hci : Game.SuccWithin (fun A n => ProbComp.eval (E.ciGame A n)) Within ε) :
    Game.SuccWithin (fun A n => ProbComp.eval (E.encForgeGame A n)) Within ε :=
  fun n r A hw => (E.succProbability_encForgeGame_le_ciGame A n).trans (hci n r A hw)

/-- Resource-refining variant of `encForge_succWithin_of_ci` with explicit resource map `mapRes`. -/
theorem encForge_succWithin_of_ci_within {SourceResource TargetResource : Type*}
    (E : SymmetricCipher)
    {SourceWithin : ℕ → SourceResource → CIAdversary → Prop}
    {TargetWithin : ℕ → TargetResource → CIAdversary → Prop}
    {ε : ℕ → SourceResource → ℝ≥0} (mapRes : ℕ → TargetResource → SourceResource)
    (hci : Game.SuccWithin (fun A n => ProbComp.eval (E.ciGame A n)) SourceWithin ε)
    (hsub : ∀ n r A, TargetWithin n r A → SourceWithin n (mapRes n r) A) :
    Game.SuccWithin (fun A n => ProbComp.eval (E.encForgeGame A n)) TargetWithin
      (fun n r => ε n (mapRes n r)) :=
  (encForge_succWithin_of_ci E hci).of_within mapRes hsub

/-- Simultaneous projection property of `ciPairOracle`: projecting `Prod.fst` from its log recovers
the `encForgeOracle` distribution and projecting `Prod.snd` recovers `ciEncryptionOracle`. -/
theorem eval_ciPairOracle_pair_projections (E : SymmetricCipher) (n : ℕ) (k : List Bool)
    (prog : WordOracleComp Unit (List Bool)) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (E.encForgeOracle n k)) prog).run []) =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (E.ciPairOracle n k)) prog).run [])).map (fun (a, s') => (a, s'.map Prod.fst)) ∧
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (E.ciEncryptionOracle n k)) prog).run []) =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (E.ciPairOracle n k)) prog).run [])).map (fun (a, s') => (a, s'.map Prod.snd)) :=
  ⟨E.eval_run_encForgeOracle_eq_map_fst_ciPairOracle n k prog,
   E.eval_run_ciEncryptionOracle_eq_map_snd_ciPairOracle n k prog⟩

/-- Query-bounded concrete `(q, ε)` `EncForge` security implies asymptotic `E.EncForge`. -/
theorem EncForge.of_succWithin_withinQueries {E : SymmetricCipher} {ε : ℕ → ℕ → ℝ≥0}
    (h : Game.SuccWithin (fun A n => ProbComp.eval (E.encForgeGame A n))
      Game.WithinQueries ε)
    (hneg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => ε n (Q n))) :
    E.EncForge :=
  Game.Indistinguishable.of_succProbability_queryBounded ε
    (fun n Q A hQ => h n Q A hQ) hneg

/-- Concrete `(t, q, ε)` `EncForge` security implies asymptotic `E.EncForge`. -/
theorem EncForge.of_succWithin_withinTimeAndQueries {E : SymmetricCipher}
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (h : Game.SuccWithin (fun A n => ProbComp.eval (E.encForgeGame A n))
      (Game.WithinTimeAndQueries encBits) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n))) :
    E.EncForge :=
  Game.Indistinguishable.of_timeAndQueryBounded ε (fun n r A hw => by
    simpa only [Game.advantage_pure_false] using h n r A hw) hneg

/-- General concrete `ciGame` refutation from a maul on `bit^n` over arbitrary `{Within}`
admitting `maulCIAdversary maul bit ctBound`. -/
theorem not_ciGame_succWithin_lt_of_maul {Resource : Type*} (E : SymmetricCipher)
    {Within : ℕ → Resource → CIAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource) (maul : ℕ → List Bool → List Bool) (bit : Bool) (ctBound : ℕ → ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hmaul : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k (List.replicate n bit))).support,
        maul n ct ≠ ct ∧ (E.decrypt n k (maul n ct)).isSome = true)
    (hw : Within n r (maulCIAdversary maul bit ctBound))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun A n => ProbComp.eval (E.ciGame A n)) Within ε := by
  intro hsec
  have h1 : Game.succProbability (ProbComp.eval (E.ciGame (maulCIAdversary maul bit ctBound) n)) =
      1 := by
    rw [E.eval_ciGame_maulCIAdversary bit ctBound n hctBound hmaul]
    simp [Game.succProbability]
  exact absurd (h1.symm.le.trans (hsec n r _ hw)) (not_le_of_gt hε)

end SymmetricCipher

/-! ### Concrete Encrypt-then-MAC `EUFCMA ⇒ EncForge` transfers -/

/-- Query-preserving concrete `Game.WithinQueries` transfer for
`(encryptThenMAC E M hctLen).encForgeGame` from `M.eufCmaGame`, using
`isQueryBounded_etmToMACForger`. -/
theorem encryptThenMAC_encForge_succWithin_withinQueries_of_eufCma
    (E : SymmetricCipher) (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (tagBound : ℕ → ℕ)
    (htagBound : ∀ n, ∀ km ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    {ε : ℕ → ℕ → ℝ≥0}
    (hmac : Game.SuccWithin (fun A n => ProbComp.eval (M.eufCmaGame A n))
      Game.WithinQueries ε) :
    Game.SuccWithin
      (fun A n => ProbComp.eval ((encryptThenMAC E M hctLen).encForgeGame A n))
      Game.WithinQueries ε := by
  intro n q A hq
  refine (succProbability_encForgeGame_encryptThenMAC_le E M hctLen tagBound A n
    (htagBound n)).trans ?_
  exact hmac n q (etmToMACForger E M tagBound A)
    (isQueryBounded_etmToMACForger E M tagBound A n [] hq)

/-- Step transfer (#5285, #11120) of [KatzLindell2020], Exercise 5.5 (p. 165): if `etmToMACForger`
maps `TargetWithin n r` adversaries into `SourceWithin n (mapRes n r)`, then concrete
`(SourceWithin, ε)` security of `M.eufCmaGame` transfers to concrete
`(TargetWithin, fun n r => ε n (mapRes n r))` security of
`(encryptThenMAC E M hctLen).encForgeGame`. -/
theorem encryptThenMAC_encForge_succWithin_of_eufCma {Resource : Type*}
    (E : SymmetricCipher) (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (tagBound : ℕ → ℕ)
    (htagBound : ∀ n, ∀ km ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    {SourceWithin : ℕ → Resource → Forger → Prop}
    {TargetWithin : ℕ → Resource → CIAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} (mapRes : ℕ → Resource → Resource)
    (hmac : Game.SuccWithin (fun A n => ProbComp.eval (M.eufCmaGame A n)) SourceWithin ε)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) (etmToMACForger E M tagBound A)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval ((encryptThenMAC E M hctLen).encForgeGame A n))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  intro n r A hw
  exact (succProbability_encForgeGame_encryptThenMAC_le E M hctLen tagBound A n
    (htagBound n)).trans (hmac n (mapRes n r) _ (hwithin n r A hw))

/-! ### Certified `0`-query attack on `echoForgeCipher` -/

/-- Unauthenticated identity symmetric cipher whose `decrypt` accepts every word verbatim. -/
def echoForgeCipher : SymmetricCipher where
  keyGen _ := pure []
  encrypt _ _ msg := pure msg
  decrypt _ _ ct := some ct
  keyGen_ppt := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => rfl
  encrypt_ppt := by
    have hcomp : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2)
        (encProd encUnary (encProd encBits encBits)) encBits := by fun_prop
    exact hcomp.isPPTOn.congr fun ⟨_, _, _⟩ => rfl
  decrypt_polyTime := by polytime
  decrypt_encrypt := by
    intro _ _ _ _ _ ct hct
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hct
    rw [hct]

/-- A `0`-query `CIAdversary` returning the all-`false` `n`-bit word without calling the encryption
oracle. -/
def zeroQueryConstForger : CIAdversary :=
  fun n _ => pure (List.replicate n false)

/-- `zeroQueryConstForger` is uniformly strict oracle PPT. -/
theorem isOraclePPT_zeroQueryConstForger : IsOraclePPT encBits zeroQueryConstForger := by
  have hcomp : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 false)
      (encProd encUnary encBits) encBits := by fun_prop
  refine hcomp.isPPTOn.isOraclePPTOn.congr fun x _ _ _ => ?_
  rw [ProbOracleComp.sample_pure]
  rfl

/-- `zeroQueryConstForger` makes zero oracle queries at every security parameter. -/
theorem withinQueries_zeroQueryConstForger (n : ℕ) :
    Game.WithinQueries n 0 zeroQueryConstForger := by
  simpa only [Game.WithinQueries, zeroQueryConstForger] using
    OracleComp.IsCostBounded.pure (List.replicate n false) 0

/-- `zeroQueryConstForger` wins `echoForgeCipher.encForgeGame` with exact probability `1`. -/
theorem succProbability_encForgeGame_echoForgeCipher (n : ℕ) :
    Game.succProbability (ProbComp.eval (echoForgeCipher.encForgeGame zeroQueryConstForger n)) =
      1 := by
  have hgame : ProbComp.eval (echoForgeCipher.encForgeGame zeroQueryConstForger n) =
      PMF.pure true := by
    simp [SymmetricCipher.encForgeGame, echoForgeCipher, zeroQueryConstForger,
      OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure]
  rw [hgame]
  simp [Game.succProbability]

/-- `zeroQueryConstForger` refutes every `Game.SuccWithin` bound strictly below `1` for
`echoForgeCipher.encForgeGame` over arbitrary `{Within}` admitting it. -/
theorem not_echoForgeCipher_encForge_succWithin_lt {Resource : Type*}
    {Within : ℕ → Resource → CIAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource) (hw : Within n r zeroQueryConstForger) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun A n => ProbComp.eval (echoForgeCipher.encForgeGame A n)) Within ε := by
  intro hsec
  exact absurd ((succProbability_encForgeGame_echoForgeCipher n).symm.le.trans (hsec n r _ hw))
    (not_le_of_gt hε)

/-- `echoForgeCipher` fails `EncForge` unconditionally. -/
theorem not_echoForgeCipher_encForge : ¬ echoForgeCipher.EncForge := by
  intro henc
  have hneg := henc.negligible zeroQueryConstForger isOraclePPT_zeroQueryConstForger
  have h1 : ∀ᶠ n in Filter.atTop, (1 : ℝ≥0) ≤
      Game.succProbability
        (ProbComp.eval (echoForgeCipher.encForgeGame zeroQueryConstForger n)) :=
    Filter.eventually_atTop.mpr ⟨0, fun n _ =>
      (succProbability_encForgeGame_echoForgeCipher n).ge⟩
  exact not_negligible_const one_ne_zero (by negligible eventually h1)

/-! ### Certified `0`-query-`2⁻ⁿ` vs `1`-query-`1` separation (`keyTagXorCipher`) -/

/-- Flip the head bit of a list of booleans (identity on `[]`). -/
def flipHead : List Bool → List Bool
  | [] => []
  | b :: bs => (!b) :: bs

/-- Symmetric cipher storing a uniform `n`-bit secret authentication prefix `k.take n` alongside a
uniform `n`-bit OTP mask `k.drop n`: `0`-query forgery probability is bounded by `(2 ^ n)⁻¹`, while
a single encryption query exposes `k.take n` and lets a `1`-query adversary maul the payload into a
fresh plaintext. -/
noncomputable def keyTagXorCipher : SymmetricCipher where
  keyGen n := do
    let k₁ ← BitString.sampleList n
    let k₂ ← BitString.sampleList n
    return k₁ ++ k₂
  encrypt _ k msg := pure (k.take (msg.length) ++ List.zipWith xor (k.drop msg.length) msg)
  decrypt n k ct :=
    if ct.length == 2 * n && ct.take n == k.take n then
      some (List.zipWith xor (k.drop n) (ct.drop n))
    else
      none
  ctSpace n ct := ct.length == 2 * n
  decrypt_eq_none_of_ctSpace_eq_false n k ct h := by simp_all
  keyGen_ppt := by ppt
  encrypt_ppt := by
    have htake : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => p.2.1.take p.2.2.length)
        (encProd encUnary (encProd encBits encBits)) encBits :=
      ComputableInPolyTime.bitsTakeWithInput (by fun_prop) (by fun_prop)
    have hdrop : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => p.2.1.drop p.2.2.length)
        (encProd encUnary (encProd encBits encBits)) encBits :=
      ComputableInPolyTime.bitsDropWithInput (by fun_prop) (by fun_prop)
    have hxor : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          List.zipWith xor (p.2.1.drop p.2.2.length) p.2.2)
        (encProd encUnary (encProd encBits encBits)) encBits :=
      ComputableInPolyTime.bitsZipWithInput xor hdrop (by fun_prop)
    exact (ComputableInPolyTime.bitsAppend htake hxor).isPPTOn.congr fun ⟨_, _, _⟩ => rfl
  decrypt_polyTime := by
    have htakeCt : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => p.2.2.take p.1)
        (encProd encUnary (encProd encBits encBits)) encBits :=
      ComputableInPolyTime.bitsTakeWithInput (by fun_prop) (by fun_prop)
    have htakeK : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => p.2.1.take p.1)
        (encProd encUnary (encProd encBits encBits)) encBits :=
      ComputableInPolyTime.bitsTakeWithInput (by fun_prop) (by fun_prop)
    have hcond : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          p.2.2.length == 2 * p.1 && p.2.2.take p.1 == p.2.1.take p.1)
        (encProd encUnary (encProd encBits encBits)) encBool := by
      have hlen : ComputableInPolyTime
          (fun p : ℕ × List Bool × List Bool => p.2.2.length == 2 * p.1)
          (encProd encUnary (encProd encBits encBits)) encBool :=
        ComputableInPolyTime.beq (encB := encUnary) (by fun_prop) (by fun_prop)
      have heq : ComputableInPolyTime
          (fun p : ℕ × List Bool × List Bool => p.2.2.take p.1 == p.2.1.take p.1)
          (encProd encUnary (encProd encBits encBits)) encBool :=
        ComputableInPolyTime.beq (encB := encBits) htakeCt htakeK
      exact ComputableInPolyTime.bool_and.comp (hlen.prod heq)
    have hdropK : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => p.2.1.drop p.1)
        (encProd encUnary (encProd encBits encBits)) encBits :=
      ComputableInPolyTime.bitsDropWithInput (by fun_prop) (by fun_prop)
    have hdropCt : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => p.2.2.drop p.1)
        (encProd encUnary (encProd encBits encBits)) encBits :=
      ComputableInPolyTime.bitsDropWithInput (by fun_prop) (by fun_prop)
    have hzip : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          List.zipWith xor (p.2.1.drop p.1) (p.2.2.drop p.1))
        (encProd encUnary (encProd encBits encBits)) encBits :=
      ComputableInPolyTime.bitsZipWithInput xor hdropK hdropCt
    exact ComputableInPolyTime.ite hcond
      ((ComputableInPolyTime.optionSome encBits).comp hzip)
      (ComputableInPolyTime.const none)
  decrypt_encrypt := by
    intro n k hk msg hmsg ct hct
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk hct
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := hk
    have hk₁Len : k₁.length = n := BitString.length_of_mem_support_uniformList hk₁
    have hk₂Len : k₂.length = n := BitString.length_of_mem_support_uniformList hk₂
    subst hct
    have htake : (k₁ ++ k₂).take msg.length = k₁ := by
      rw [hmsg, ← hk₁Len, List.take_left]
    have hdrop : (k₁ ++ k₂).drop msg.length = k₂ := by
      rw [hmsg, ← hk₁Len, List.drop_left]
    have hctLen : (k₁ ++ List.zipWith xor k₂ msg).length = 2 * n := by
      have : (List.zipWith xor k₂ msg).length = n := by simp [hk₂Len, hmsg]
      simp [hk₁Len, this, two_mul]
    rw [htake, hdrop]
    simp only [hctLen, beq_self_eq_true, ← hk₁Len, List.take_left, List.drop_left,
      Bool.and_self, ↓reduceIte]
    congr 1
    exact BitString.zipWith_xor_self_left k₂ msg (by rw [hk₂Len, hmsg])

private theorem eval_interpret_of_zeroQueries {S β : Type}
    (h₁ h₂ : Unit × List Bool → StateT S ProbComp (List Bool))
    {p : WordOracleComp Unit β} {Q : ℕ} (hp : p.IsQueryBounded Q) (hQ : Q = 0) (s : S) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) h₁) p).run s) =
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) h₂) p).run s) := by
  induction hp generalizing s with
  | pure => rfl
  | liftBind q cont n' _ ih =>
    cases q with
    | inl m =>
      simp only [Sum.elim_inl, add_zero] at hQ
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        ProbComp.eval_bind]
      congr 1
      funext a
      exact ih a.1 hQ a.2
    | inr _ =>
      simp only [Sum.elim_inr] at hQ
      omega

/-- Every `0`-query adversary (`Game.WithinQueries n 0`) wins `keyTagXorCipher.encForgeGame` with
probability at most `(2 ^ n)⁻¹`. -/
theorem succProbability_encForgeGame_keyTagXorCipher_zeroQueries_le
    (A : CIAdversary) (n : ℕ) (hq : Game.WithinQueries n 0 A) :
    Game.succProbability (ProbComp.eval (keyTagXorCipher.encForgeGame A n)) ≤
      ((2 : ℝ≥0) ^ n)⁻¹ := by
  let runFixed := ProbComp.eval ((OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (fun (_ : Unit × List Bool) (s : List (List Bool)) => pure ([], s)))
    (A n [])).run ([] : List (List Bool)))
  have hrun (k : List Bool) :
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (keyTagXorCipher.encForgeOracle n k)) (A n [])).run []) = runFixed :=
    eval_interpret_of_zeroQueries _ _ hq rfl []
  have hle : Game.succProbability (ProbComp.eval (keyTagXorCipher.encForgeGame A n)) ≤
      ((2 : ℝ≥0) ^ n)⁻¹ := by
    rw [SymmetricCipher.encForgeGame, Game.succProbability, ← ENNReal.coe_le_coe]
    refine (ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)).le.trans ?_
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    simp_rw [hrun]
    simp only [keyTagXorCipher, BitString.eval_sampleList, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    simp_rw [PMF.bind_comm (BitString.uniformList n) runFixed]
    rw [PMF.bind_apply]
    refine le_trans
      (tsum_le_tsum (g := fun out => runFixed out * (((2 : ℝ≥0) ^ n : ℝ≥0)⁻¹ : ℝ≥0∞))
        fun out => mul_le_mul_of_nonneg_left ?_ zero_le) ?_
    · rw [PMF.bind_apply]
      by_cases hlen : (out.1.length == 2 * n) = true
      · simp only [hlen, Bool.true_and]
        refine le_trans (tsum_le_tsum (g := fun k₁ => (BitString.uniformList n) k₁ *
            if out.1.take n = k₁ then (1 : ℝ≥0∞) else 0) fun k₁ => ?_) ?_
        · by_cases hk₁Len : k₁.length = n
          · rw [PMF.bind_apply]
            have htakeK : ∀ k₂, (k₁ ++ k₂).take n = k₁ := fun _ =>
              hk₁Len ▸ List.take_left
            simp only [htakeK, beq_iff_eq]
            split_ifs with heq
            · refine mul_le_mul_of_nonneg_left ?_ zero_le
              calc ∑' k₂, (BitString.uniformList n) k₂ * PMF.pure _ true
                _ ≤ ∑' k₂, (BitString.uniformList n) k₂ * 1 :=
                    tsum_le_tsum fun k₂ => mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le
                _ = 1 := by simp
            · simp
          · simp only [(PMF.apply_eq_zero_iff (BitString.uniformList n) k₁).mpr (fun hmem =>
                hk₁Len (BitString.length_of_mem_support_uniformList hmem)), zero_mul, zero_le]
        · rw [tsum_eq_single (out.1.take n)]
          · simp only [↓reduceIte, mul_one]
            simpa only [one_div, ENNReal.coe_inv (pow_ne_zero n two_ne_zero),
              ENNReal.coe_pow, ENNReal.coe_ofNat] using
              BitString.uniformList_apply_le n (out.1.take n)
          · intro k₁ hk₁
            simp [hk₁.symm]
      · simp [hlen]
    · exact le_of_eq (by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
          ENNReal.coe_inv (pow_ne_zero n two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat])
  exact hle

/-- Concrete `0`-query bound `(WithinQueries _ 0, (2 ^ n)⁻¹)` for `keyTagXorCipher.encForgeGame`. -/
theorem keyTagXorCipher_zeroQuery_succWithin :
    Game.SuccWithin (fun A n => ProbComp.eval (keyTagXorCipher.encForgeGame A n))
      (fun n (_ : Unit) A => Game.WithinQueries n 0 A)
      (fun n _ => ((2 : ℝ≥0) ^ n)⁻¹) :=
  fun n _ A hw => succProbability_encForgeGame_keyTagXorCipher_zeroQueries_le A n hw

/-- `maulCIAdversary` flipping the first payload bit after the `n`-bit authentication prefix
breaks `keyTagXorCipher.encForgeGame` with exact probability `1` for every `n ≥ 1`. -/
theorem succProbability_encForgeGame_keyTagXorCipher_oneQuery (n : ℕ) (hn : 1 ≤ n) :
    Game.succProbability
        (ProbComp.eval (keyTagXorCipher.encForgeGame
          (SymmetricCipher.maulCIAdversary (fun n ct => ct.take n ++ flipHead (ct.drop n))
            false (fun n => 2 * n)) n)) =
      1 := by
  have hgame : ProbComp.eval (keyTagXorCipher.encForgeGame
      (SymmetricCipher.maulCIAdversary (fun n ct => ct.take n ++ flipHead (ct.drop n))
        false (fun n => 2 * n)) n) = PMF.pure true := by
    simp only [SymmetricCipher.encForgeGame, SymmetricCipher.maulCIAdversary, keyTagXorCipher,
      BitString.eval_sampleList, interp_norm, pmf_norm]
    rw [← PMF.bind_const (BitString.uniformList n) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun k₁ hk₁ => ?_
    rw [← PMF.bind_const (BitString.uniformList n) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun k₂ hk₂ => ?_
    simp only [SymmetricCipher.encForgeOracle, StateT.run, List.length_replicate,
      beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    have hk₁Len : k₁.length = n := BitString.length_of_mem_support_uniformList hk₁
    have hk₂Len : k₂.length = n := BitString.length_of_mem_support_uniformList hk₂
    have hdropK : (k₁ ++ k₂).drop n = k₂ := by rw [← hk₁Len, List.drop_left]
    have htakeK : (k₁ ++ k₂).take n = k₁ := by rw [← hk₁Len, List.take_left]
    have hctLen : (k₁ ++ List.zipWith xor k₂ (List.replicate n false)).length =
        2 * n := by
      have hzip : (List.zipWith xor k₂ (List.replicate n false)).length = n := by
        rw [List.length_zipWith, hk₂Len, List.length_replicate, min_self]
      rw [List.length_append, hk₁Len, hzip, two_mul]
    rw [htakeK, hdropK, List.take_of_length_le hctLen.le]
    have hzipLen : (List.zipWith xor k₂ (List.replicate n false)).length = n := by
      rw [List.length_zipWith, hk₂Len, List.length_replicate, min_self]
    have hflipLen :
        (flipHead (List.zipWith xor k₂ (List.replicate n false))).length = n := by
      cases h : List.zipWith xor k₂ (List.replicate n false) with
      | nil => simp [h] at hzipLen; omega
      | cons b bs =>
        have : (b :: bs).length = n := h ▸ hzipLen
        simpa [flipHead] using this
    have htakeC : (k₁ ++ List.zipWith xor k₂ (List.replicate n false)).take n = k₁ := by
      rw [← hk₁Len, List.take_left]
    have hdropC :
        (k₁ ++ List.zipWith xor k₂ (List.replicate n false)).drop n =
          List.zipWith xor k₂ (List.replicate n false) := by
      rw [← hk₁Len, List.drop_left]
    have hmaulLen :
        (k₁ ++ flipHead (List.zipWith xor k₂ (List.replicate n false))).length = 2 * n := by
      rw [List.length_append, hk₁Len, hflipLen, two_mul]
    rw [htakeC, hdropC, hmaulLen]
    simp only [beq_self_eq_true, ← hk₁Len, List.take_left, List.drop_left,
      Bool.and_self, ↓reduceIte, Option.isSome_some, Option.getD_some, Bool.true_and,
      List.contains_cons, List.contains_nil, Bool.or_false]
    congr 1
    rw [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    intro heq
    have hhead :
        (List.zipWith xor k₂
            (flipHead (List.zipWith xor k₂ (List.replicate k₁.length false))))[0]? =
          (List.replicate k₁.length false)[0]? := congrArg (·[0]?) heq
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
    cases hk₂Nil : k₂ with
    | nil => simp [hk₂Nil] at hk₂Len; omega
    | cons b bs =>
      rw [hk₁Len, hk₂Nil, hm, List.replicate_succ] at hhead
      cases b <;> simp [flipHead] at hhead
  rw [hgame]
  simp [Game.succProbability]

/-- `keyTagXorCipher` fails every `Game.SuccWithin` bound strictly below `1` over arbitrary
`{Within}` admitting the `1`-query `maulCIAdversary` at any `n ≥ 1`. -/
theorem not_keyTagXorCipher_encForge_succWithin_lt {Resource : Type*}
    {Within : ℕ → Resource → CIAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (hn : 1 ≤ n) (r : Resource)
    (hw : Within n r (SymmetricCipher.maulCIAdversary
      (fun n ct => ct.take n ++ flipHead (ct.drop n)) false (fun n => 2 * n)))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun A n => ProbComp.eval (keyTagXorCipher.encForgeGame A n)) Within ε := by
  intro hsec
  exact absurd ((succProbability_encForgeGame_keyTagXorCipher_oneQuery n hn).symm.le.trans
    (hsec n r _ hw)) (not_le_of_gt hε)

/-- The `flipHead` payload-mauling adversary is uniformly strict oracle PPT. -/
theorem isOraclePPT_flipHeadMaul :
    IsOraclePPT encBits
      (SymmetricCipher.maulCIAdversary (fun n ct => ct.take n ++ flipHead (ct.drop n))
        false (fun n => 2 * n)) := by
  have hmaulPoly : ComputableInPolyTime
      (fun p : ℕ × List Bool => p.2.take p.1 ++ flipHead (p.2.drop p.1))
      (encProd encUnary encBits) encBits := by
    have hflip : ComputableInPolyTime flipHead encBits encBits := by
      have hrewrite : flipHead = fun xs =>
          if xs.length == 0 then []
          else [!(xs.getD 0 false)] ++ xs.drop 1 := by
        funext xs
        cases xs with
        | nil => rfl
        | cons b bs => rfl
      rw [hrewrite]
      have hcond : ComputableInPolyTime (fun xs : List Bool => xs.length == 0)
          encBits encBool := by fun_prop
      have hhead : ComputableInPolyTime (fun xs : List Bool => !(xs.getD 0 false))
          encBits encBool :=
        ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.id')
            (ComputableInPolyTime.const 0) false)
      have hsingle : ComputableInPolyTime (fun xs : List Bool => [!(xs.getD 0 false)])
          encBits encBits := by
        rw [show (fun xs : List Bool => [!(xs.getD 0 false)]) =
            fun xs => if !(xs.getD 0 false) then [true] else [false] from
          funext fun xs => by cases xs.getD 0 false <;> rfl]
        exact ComputableInPolyTime.ite hhead (ComputableInPolyTime.const [true])
          (ComputableInPolyTime.const [false])
      have htail : ComputableInPolyTime (fun xs : List Bool => xs.drop 1) encBits encBits :=
        ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.id')
          (ComputableInPolyTime.const 1)
      exact ComputableInPolyTime.ite hcond (ComputableInPolyTime.const [])
        (ComputableInPolyTime.bitsAppend hsingle htail)
    exact ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsTakeWithInput (by fun_prop) (by fun_prop))
      (hflip.comp (ComputableInPolyTime.bitsDropWithInput (by fun_prop) (by fun_prop)))
  exact SymmetricCipher.isOraclePPT_maulCIAdversary
    (maul := fun n ct => ct.take n ++ flipHead (ct.drop n)) hmaulPoly false
    (show ComputableInPolyTime (fun n => 2 * n) encUnary encUnary by polytime)

/-- `keyTagXorCipher` fails `EncForge` unconditionally despite `2⁻ⁿ` `0`-query security. -/
theorem not_keyTagXorCipher_encForge : ¬ keyTagXorCipher.EncForge := by
  intro henc
  have hneg := henc.negligible _ isOraclePPT_flipHeadMaul
  have h1 : ∀ᶠ n in Filter.atTop, (1 : ℝ≥0) ≤
      Game.succProbability (ProbComp.eval (keyTagXorCipher.encForgeGame _ n)) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn =>
      (succProbability_encForgeGame_keyTagXorCipher_oneQuery n hn).ge⟩
  exact not_negligible_const one_ne_zero (by negligible eventually h1)

end Cslib.Crypto
