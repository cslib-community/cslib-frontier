/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GMW.Sequential.Simulator
public import CslibFrontier.Crypto.Computational.ZeroKnowledge.Amplification
public import CslibFrontier.Crypto.Game.Concrete
public import Mathlib.Basic.NNReal.Basic
import CslibFrontier.Tactic.Negligible

/-!
# Concrete security for sequential zero-knowledge amplification

This file provides concrete finite-security bounds (`Game.SuccWithin` and
`Game.IndistinguishableWithin`), concrete-to-asymptotic recovery, and explicit cheating-prover
sharpness attacks for sequentially amplified zero-knowledge protocols
([GoldreichMicaliWigderson1991]; [Goldreich2001], Section 4.3).

## Main definitions

* `Cslib.Crypto.soundnessGame`: the verifier-acceptance `Game` for a prover `P` interacting with
  a verifier family `verifier n (a n)`.
* `Cslib.Crypto.GMW.gmwSeqPRGDistinguisher`: `Distinguisher` packaging `GMW.gmwSeqViewReduction`
  at seed length `n + 7`.
* `Cslib.Crypto.GMW.gmwFixedChallengeCheatProver`: two-round state-resetting cheating prover
  targeting challenge `[false, false, false]` of `GMW.gmwVerifier` and `GMW.gmwSeqVerifier`.

## Main results

* `Cslib.Crypto.soundness_replicate_succWithin_of_initInvariant`,
  `Cslib.Crypto.soundness_replicate_succWithin`,
  `Cslib.Crypto.soundness_replicate_one_sub_succWithin`,
  `Cslib.Crypto.GMW.gmwSeqVerifier_succWithin`,
  `Cslib.Crypto.PseudorandomGenerator.zkProofOfReduction_succWithin`,
  `Cslib.Crypto.PseudorandomGenerator.zkProofThreeSAT_succWithin`,
  `Cslib.Crypto.PseudorandomGenerator.levinZKProof_succWithin`: concrete `Game.SuccWithin`
  sequential soundness amplification (`c ^ k`, `(1 - δ) ^ k`, and `(1 / 3) ^ (k n)`) over
  arbitrary `{Within}`.
* `Cslib.Crypto.succWithin_acceptProb_negligible`,
  `Cslib.Crypto.negligibleSoundness_of_succWithin`: concrete-to-asymptotic soundness recovery.
* `Cslib.Crypto.GMW.gmwSeqView_indistinguishableWithin_of_singlePRG`,
  `Cslib.Crypto.GMW.gmwSeqView_indistinguishableWithin_of_PRG`,
  `Cslib.Crypto.GMW.gmwSeqView_negligible_of_concrete`: concrete auxiliary-input zero-knowledge
  hybrid bounds and concrete-to-asymptotic recovery.
* `Cslib.Crypto.acceptProb_replicate_all_eq_pow_of_reset`,
  `Cslib.Crypto.not_soundness_replicate_succWithin_of_reset_attack`,
  `Cslib.Crypto.GMW.acceptProb_gmwVerifier_gmwFixedChallengeCheatProver_ge`,
  `Cslib.Crypto.GMW.acceptProb_gmwSeqVerifier_gmwFixedChallengeCheatProver_ge`,
  `Cslib.Crypto.GMW.not_gmwVerifier_succWithin`,
  `Cslib.Crypto.GMW.not_gmwSeqVerifier_succWithin`: `1 / 8` single-session and
  `(1 / 8) ^ (k n)` / `p ^ (k n)` sequential cheating-prover sharpness bounds refuting
  `Game.SuccWithin` over arbitrary `{Within}`.
-/

public section

namespace Cslib.Crypto

open Probability Complexity Logic.PL Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete `Game.SuccWithin` soundness amplification -/

/-- The verifier acceptance `Game` for a prover `P` interacting with `verifier n (a n)`. -/
@[expose] noncomputable def soundnessGame {Operation α : Type}
    (verifier : ℕ → α → WordOracleComp Operation Bool) (a : ℕ → α)
    (P : Prover Operation) (n : ℕ) : Game :=
  (P.run (verifier n (a n)) P.init).map Prod.fst

@[simp] theorem succProbability_soundnessGame {Operation α : Type}
    (verifier : ℕ → α → WordOracleComp Operation Bool) (a : ℕ → α) (P : Prover Operation)
    (n : ℕ) :
    Game.succProbability (soundnessGame verifier a P n) =
      (acceptProb (verifier n (a n)) P).toNNReal := by
  simp only [Game.succProbability, soundnessGame, acceptProb]

private theorem acceptProb_replicate_succ_tsum {Operation : Type}
    (verifier : WordOracleComp Operation Bool) (P : Prover Operation) (k : ℕ) :
    acceptProb ((fun bs => bs.all id) <$> OracleComp.replicate (k + 1) verifier) P =
      ∑' x : Bool × P.State, (if x.1 = true then P.run verifier P.init x *
        acceptProb ((fun bs => bs.all id) <$> OracleComp.replicate k verifier)
          { P with init := x.2 } else 0) := by
  rw [OracleComp.replicate_succ, map_bind, acceptProb, Prover.run,
    ProbOracleComp.runWith_bind, PMF.map_bind, PMF.bind_apply]
  refine tsum_congr fun ⟨b, st⟩ => ?_
  cases b
  · simp [ProbOracleComp.runWith_map, PMF.map_apply]
  · rw [Functor.map_map]
    simp [acceptProb, Prover.run]

private theorem tsum_if_run_mul {Operation : Type}
    (verifier : WordOracleComp Operation Bool) (P : Prover Operation) (t : ℝ≥0∞) :
    (∑' x : Bool × P.State, (if x.1 = true then P.run verifier P.init x else 0) * t) =
      acceptProb verifier P * t := by
  rw [ENNReal.tsum_mul_right, acceptProb, Prover.run, PMF.map_apply]
  congr 1
  exact tsum_congr fun x => by cases x.1 <;> simp

private theorem acceptProb_replicate_all_le_within {Operation : Type}
    {verifier : WordOracleComp Operation Bool} {c : ℝ≥0∞}
    (Adm : Prover Operation → Prop)
    (hInit : ∀ P : Prover Operation, ∀ st : P.State, Adm P → Adm { P with init := st })
    (hV : ∀ P : Prover Operation, Adm P → acceptProb verifier P ≤ c) :
    ∀ k (P : Prover Operation), Adm P →
      acceptProb ((fun bs => bs.all id) <$> OracleComp.replicate k verifier) P ≤ c ^ k := by
  intro k P hP
  induction k generalizing P with
  | zero =>
    rw [acceptProb_eq_acceptProbWith]
    simpa [OracleComp.replicate] using
      ProbOracleComp.acceptProbWith_le_one P.respond (pure true) P.init
  | succ k ih =>
    rw [acceptProb_replicate_succ_tsum]
    calc ∑' x : Bool × P.State, (if x.1 = true then P.run verifier P.init x *
          acceptProb ((fun bs => bs.all id) <$> OracleComp.replicate k verifier)
            { P with init := x.2 } else 0)
        ≤ ∑' x : Bool × P.State,
            (if x.1 = true then P.run verifier P.init x else 0) * c ^ k := by
          refine tsum_le_tsum fun ⟨b, st⟩ => ?_
          cases b
          · simp
          · simpa using mul_le_mul_right (ih { P with init := st } (hInit P st hP)) _
      _ = acceptProb verifier P * c ^ k := tsum_if_run_mul verifier P (c ^ k)
      _ ≤ c * c ^ k := mul_le_mul_left (hV P hP) _
      _ = c ^ (k + 1) := by ring

/-- **State-invariant concrete sequential soundness amplification**: if single-session provers in
`WithinSingle` (closed under replacing `init`) succeed on `verifier n (a n)` with probability at
most `c n r`, then `k n`-fold sequential repetition achieves `Game.SuccWithin` bound
`(c n r) ^ (k n)` over any `Within` contained in `WithinSingle` ([Goldreich2001], Section 4.3). -/
theorem soundness_replicate_succWithin_of_initInvariant
    {Resource Operation α : Type}
    {Within : ℕ → Resource → Prover Operation → Prop}
    {WithinSingle : ℕ → Resource → Prover Operation → Prop}
    {verifier : ℕ → α → WordOracleComp Operation Bool} {a : ℕ → α}
    (k : ℕ → ℕ) {c : ℕ → Resource → ℝ≥0}
    (hInit : ∀ n r (P : Prover Operation) st, WithinSingle n r P →
      WithinSingle n r { P with init := st })
    (hSub : ∀ n r P, Within n r P → WithinSingle n r P)
    (hSingle : Game.SuccWithin (soundnessGame verifier a) WithinSingle c) :
    Game.SuccWithin
      (soundnessGame (fun n x =>
        (fun bs => bs.all id) <$> OracleComp.replicate (k n) (verifier n x)) a)
      Within (fun n r => (c n r) ^ (k n)) := by
  intro n r P hP
  have hsingle' (Q : Prover Operation) (hQ : WithinSingle n r Q) :
      acceptProb (verifier n (a n)) Q ≤ (c n r : ℝ≥0∞) := by
    have hq := hSingle n r Q hQ
    rw [succProbability_soundnessGame] at hq
    have hne : acceptProb (verifier n (a n)) Q ≠ ⊤ := by
      simp only [acceptProb]; exact PMF.apply_ne_top _ true
    rw [← ENNReal.coe_toNNReal hne, ENNReal.coe_le_coe]
    exact hq
  have hrep := acceptProb_replicate_all_le_within (WithinSingle n r)
    (fun Q st hQ => hInit n r Q st hQ) hsingle' (k n) P (hSub n r P hP)
  rw [succProbability_soundnessGame]
  calc (acceptProb ((fun bs => bs.all id) <$> OracleComp.replicate (k n) (verifier n (a n)))
          P).toNNReal
      ≤ (((c n r : ℝ≥0∞) ^ (k n))).toNNReal :=
        ENNReal.toNNReal_mono (ENNReal.pow_ne_top ENNReal.coe_ne_top) hrep
    _ = (c n r) ^ (k n) := by simp [ENNReal.toNNReal_pow]

/-- **Unconditional-prover concrete sequential soundness amplification**: if every stateful prover
succeeds on `verifier n (a n)` with probability at most `c n`, then `k n`-fold sequential
repetition satisfies `Game.SuccWithin` with bound `(c n) ^ (k n)` over arbitrary resource
classes `{Within}`. -/
theorem soundness_replicate_succWithin
    {Resource : Type*} {Operation α : Type}
    {Within : ℕ → Resource → Prover Operation → Prop}
    {verifier : ℕ → α → WordOracleComp Operation Bool} {a : ℕ → α}
    (k : ℕ → ℕ) {c : ℕ → ℝ≥0}
    (hSingle : ∀ n (P : Prover Operation), acceptProb (verifier n (a n)) P ≤ c n) :
    Game.SuccWithin
      (soundnessGame (fun n x =>
        (fun bs => bs.all id) <$> OracleComp.replicate (k n) (verifier n x)) a)
      Within (fun n _ => (c n) ^ (k n)) := by
  intro n _ P _
  have hrep := GMW.acceptProb_replicate_all_le (hSingle n) (k n) P
  rw [succProbability_soundnessGame]
  calc (acceptProb ((fun bs => bs.all id) <$> OracleComp.replicate (k n) (verifier n (a n)))
          P).toNNReal
      ≤ (((c n : ℝ≥0∞) ^ (k n))).toNNReal :=
        ENNReal.toNNReal_mono (ENNReal.pow_ne_top ENNReal.coe_ne_top) hrep
    _ = (c n) ^ (k n) := by simp [ENNReal.toNNReal_pow]

/-- **`(1 - δ n) ^ (k n)` form of concrete sequential soundness amplification** over arbitrary
`{Within}` when each single session caps cheating provers at `1 - δ n`. -/
theorem soundness_replicate_one_sub_succWithin
    {Resource : Type*} {Operation α : Type}
    {Within : ℕ → Resource → Prover Operation → Prop}
    {verifier : ℕ → α → WordOracleComp Operation Bool} {a : ℕ → α}
    (k : ℕ → ℕ) {δ : ℕ → ℝ≥0}
    (hSingle : ∀ n (P : Prover Operation),
      acceptProb (verifier n (a n)) P ≤ ((1 - δ n : ℝ≥0) : ℝ≥0∞)) :
    Game.SuccWithin
      (soundnessGame (fun n x =>
        (fun bs => bs.all id) <$> OracleComp.replicate (k n) (verifier n x)) a)
      Within (fun n _ => (1 - δ n) ^ (k n)) :=
  soundness_replicate_succWithin k hSingle

/-- **Concrete-to-asymptotic verifier soundness**: concrete `Game.SuccWithin` bounded by `c ^ k n`
with `c < 1` and `n ≤ k n` yields negligible acceptance probability against every prover. -/
theorem succWithin_acceptProb_negligible {Operation α : Type}
    {verifier : ℕ → α → WordOracleComp Operation Bool} {a : α}
    {c : ℝ≥0} {k : ℕ → ℕ} (hc : c < 1) (hk : ∀ n, n ≤ k n)
    (hsucc : Game.SuccWithin (soundnessGame verifier (fun _ => a))
      (fun _ (_ : Unit) _ => True) (fun n _ => c ^ k n))
    (P : Prover Operation) :
    Negligible fun n => (acceptProb (verifier n a) P).toNNReal :=
  negligible_of_le (negligible_pow_of_lt_one hc hk) fun n => by
    simpa only [succProbability_soundnessGame] using hsucc n () P trivial

/-- **Concrete-to-asymptotic `NegligibleSoundness` recovery** for a `ZKProof` whose target bound
satisfies `soundness n ≤ (c : ℝ≥0∞) ^ k n` with `c < 1` and `n ≤ k n` ([Goldreich2001], Lemma
4.3.2). -/
theorem negligibleSoundness_of_succWithin {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {soundness : ℕ → ℝ≥0∞} (zk : ZKProof enc A soundness)
    {c : ℝ≥0} {k : ℕ → ℕ} (hc : c < 1) (hk : ∀ n, n ≤ k n)
    (hsound : ∀ n, soundness n ≤ (c : ℝ≥0∞) ^ k n) :
    zk.NegligibleSoundness := by
  refine ⟨fun n => ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (hsound n),
    negligible_of_le (negligible_pow_of_lt_one hc hk) fun n => ?_⟩
  calc (soundness n).toNNReal
      ≤ (((c : ℝ≥0∞) ^ k n)).toNNReal :=
        ENNReal.toNNReal_mono (ENNReal.pow_ne_top ENNReal.coe_ne_top) (hsound n)
    _ = c ^ k n := by simp [ENNReal.toNNReal_pow]

namespace GMW

/-- **Concrete sequential GMW soundness amplification** over arbitrary `{Within}`: `k n`-fold
sequential execution of `gmwVerifier` bounds soundness error by `(1 / 3 : ℝ≥0) ^ (k n)` on every
`a ∉ ThreeSAT` ([GoldreichMicaliWigderson1991]; [Goldreich2001], Section 4.3). -/
theorem gmwSeqVerifier_succWithin {Resource : Type*} {α : Type}
    {Within : ℕ → Resource → Prover Unit → Prop}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ}
    (hlen : ∀ seed, (generator seed).length = length seed.length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    (f : α → CNF ℕ) (a : ℕ → α) (hnot : ∀ n, f (a n) ∉ ThreeSAT) :
    Game.SuccWithin (soundnessGame (gmwSeqVerifier generator length f k) a)
      Within (fun n _ => (1 / 3 : ℝ≥0) ^ (k n)) := by
  have hsingle (n : ℕ) (P : Prover Unit) :
      acceptProb (gmwVerifier generator length f n (a n)) P ≤ ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_div (by norm_num : (3 : ℝ≥0) ≠ 0), ENNReal.coe_one,
      ENNReal.coe_ofNat] using
      GMW.acceptProb_gmwVerifier_le hlen hstretch f n (a n) (hnot n) P
  exact soundness_replicate_succWithin k hsingle

end GMW

namespace PseudorandomGenerator

/-- **Concrete `Game.SuccWithin` soundness for `zkProofOfReduction`** over arbitrary `{Within}`. -/
theorem zkProofOfReduction_succWithin {Resource : Type*} {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {Within : ℕ → Resource → Prover Unit → Prop}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    {f : α → CNF ℕ} (hf : ComputableInPolyTime f enc encCNF)
    (hred : ∀ a, a ∈ A ↔ f a ∈ ThreeSAT)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (a : ℕ → α) (hnot : ∀ n, a n ∉ A) :
    Game.SuccWithin
      (soundnessGame (hG.zkProofOfReduction hstretch hf hred hk).verifier a)
      Within (fun n _ => (1 / 3 : ℝ≥0) ^ (k n)) :=
  GMW.gmwSeqVerifier_succWithin hG.length_eq hstretch f a fun n hfmem =>
    hnot n ((hred (a n)).mpr hfmem)

/-- **Concrete `Game.SuccWithin` soundness for `zkProofThreeSAT`** over arbitrary `{Within}`. -/
theorem zkProofThreeSAT_succWithin {Resource : Type*}
    {Within : ℕ → Resource → Prover Unit → Prop}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    (φ : ℕ → CNF ℕ) (hnot : ∀ n, φ n ∉ ThreeSAT) :
    Game.SuccWithin (soundnessGame (hG.zkProofThreeSAT hstretch).verifier φ)
      Within (fun n _ => (1 / 3 : ℝ≥0) ^ (n + 1)) :=
  hG.zkProofOfReduction_succWithin hstretch (by fun_prop) (fun _ => Iff.rfl) (by fun_prop) φ hnot

/-- **Concrete `Game.SuccWithin` soundness for `levinZKProof`** over arbitrary `{Within}`. -/
theorem levinZKProof_succWithin {Resource : Type*} {α : Type} {enc : α ↪ List Bool}
    {R : NPRelation enc} {Within : ℕ → Resource → Prover Unit → Prop}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    (r : LevinReduction R ThreeSAT.npRelation)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (a : ℕ → α) (hnot : ∀ n, a n ∉ R.language) :
    Game.SuccWithin (soundnessGame (hG.levinZKProof hstretch r hk).verifier a)
      Within (fun n _ => (1 / 3 : ℝ≥0) ^ (k n)) := by
  intro n _ P _
  rw [succProbability_soundnessGame]
  calc (acceptProb ((hG.levinZKProof hstretch r hk).verifier n (a n)) P).toNNReal
      ≤ (((1 / 3 : ℝ≥0∞) ^ k n)).toNNReal :=
        ENNReal.toNNReal_mono (ENNReal.pow_ne_top (by norm_num))
          ((hG.levinZKProof hstretch r hk).sound n (a n) (hnot n) P)
    _ = (1 / 3 : ℝ≥0) ^ k n := by
      simp only [one_div, ENNReal.toNNReal_pow, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]

end PseudorandomGenerator

/-! ### Concrete `Game.IndistinguishableWithin` auxiliary-input ZK hybrid transfer -/

namespace GMW

/-- Shifted single-challenge PRG `Distinguisher` running `gmwSeqViewReduction` at parameter `n` on
the `(n + 7)`-bit PRG challenge. -/
@[expose] noncomputable def gmwSeqPRGDistinguisher {α : Type} (enc : α ↪ List Bool)
    (generator : List Bool → List Bool) (length k : ℕ → ℕ) (f : α → CNF ℕ)
    (Vstar : ℕ → α → List Bool → WordOracleComp Unit (List Bool))
    (adversary : ZKDistinguisher α) (a : ℕ → α) (w z : ℕ → List Bool) : Distinguisher :=
  fun n challenge =>
    gmwSeqViewReduction enc generator length f k Vstar adversary n (a n) (w n) (z n) challenge

/-- Polynomial-time realizability of `gmwSeqPRGDistinguisher` when `(a, w, z)` are
polynomial-time computable from the unary security parameter. -/
theorem isPPT_gmwSeqPRGDistinguisher {α : Type} {enc : α ↪ List Bool}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ} {f : α → CNF ℕ}
    {Vstar : ℕ → α → List Bool → WordOracleComp Unit (List Bool)}
    {adversary : ZKDistinguisher α} {a : ℕ → α} {w z : ℕ → List Bool}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ s, (generator s).length = length s.length)
    (hf : ComputableInPolyTime f enc encCNF)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, x, aux) => Vstar n x aux))
    (hadv : adversary.IsPPT enc)
    (ha : ComputableInPolyTime a encUnary enc)
    (hw : ComputableInPolyTime w encUnary encBits)
    (hz : ComputableInPolyTime z encUnary encBits) :
    IsPPT encBool (gmwSeqPRGDistinguisher enc generator length k f Vstar adversary a w z) := by
  have hclock := isPPTOn_gmwSeqViewReduction hg hlen hf hk hV hadv
  have hn1 := ComputableInPolyTime.fst encUnary encBits
  exact hclock.preprocess (input := encProd encUnary encBits)
    (prepare := fun p => ((p.1, a p.1, w p.1, z p.1), p.2))
    ((hn1.prod ((ha.comp hn1).prod ((hw.comp hn1).prod (hz.comp hn1)))).prod
      (.snd encUnary encBits))

/-- **Single-challenge concrete ZK hybrid transfer** for sequentially amplified GMW over arbitrary
resource predicates `{WithinZK}` and `{WithinPRG}`, without requiring uniform polynomial-time
computability of the instance/witness/auxiliary-input families `(a, w, z)`.

Any concrete PRG bound `δ n (mapRes n r)` against `gmwSeqViewReduction ... n (a n) (w n) (z n)`
gives concrete sequential ZK view advantage at most
`(k n : ℝ≥0) * (7 / 8 : ℝ≥0) ^ (n + 1) + dyadicSize (k n * ((n + 1) * totalLen (f (a n)))) * δ`
([GoldreichMicaliWigderson1991]; [Goldreich2001], Section 4.3). -/
theorem gmwSeqView_indistinguishableWithin_of_singlePRG
    {Resource TargetResource α : Type} {enc : α ↪ List Bool}
    {WithinZK : ℕ → Resource → ZKDistinguisher α → Prop}
    {WithinPRG : ℕ → TargetResource → (List Bool → ProbComp Bool) → Prop}
    {mapRes : ℕ → Resource → TargetResource}
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (f : α → CNF ℕ) (k : ℕ → ℕ)
    {Vstar : ℕ → α → List Bool → WordOracleComp Unit (List Bool)}
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, x, aux) => Vstar n x aux))
    {a : ℕ → α} {w z : ℕ → List Bool} (hw_sat : ∀ n, ThreeSAT.verifier (f (a n), w n) = true)
    {δ : ℕ → TargetResource → ℝ≥0}
    (hMap : ∀ n r D, WithinZK n r D →
      WithinPRG n (mapRes n r)
        (gmwSeqViewReduction enc generator length f k Vstar D n (a n) (w n) (z n)))
    (hPRG : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (generator <$> BitString.sampleList (n + 7) >>= D))
      (fun D n => ProbComp.eval (BitString.sampleList (length (n + 7)) >>= D)) WithinPRG δ) :
    Game.IndistinguishableWithin
      (fun D n => distinguishingGame
        (zkRealView (gmwSeqProver generator (n + 7) (length (n + 7)) (f (a n)) (w n) (k n))
          (Vstar n (a n) (z n)))
        (D n (a n) (z n)))
      (fun D n => distinguishingGame
        (ProbComp.eval (gmwSeqSimulator enc generator length f k Vstar n (a n) (z n)))
        (D n (a n) (z n)))
      WithinZK
      (fun n r => (k n : ℝ≥0) * (7 / 8 : ℝ≥0) ^ (n + 1) +
        (dyadicSize (k n * ((n + 1) * totalLen (f (a n)))) : ℝ≥0) * δ n (mapRes n r)) := by
  intro n r D hD
  have hadv := gmwSeqView_advantage_le generator length f k hV D n (a n) (w n) (z n) (hw_sat n)
  have hprg : Game.advantage
      (ProbComp.eval (generator <$> BitString.sampleList (n + 7) >>=
        gmwSeqViewReduction enc generator length f k Vstar D n (a n) (w n) (z n)))
      (ProbComp.eval (BitString.sampleList (length (n + 7)) >>=
        gmwSeqViewReduction enc generator length f k Vstar D n (a n) (w n) (z n))) ≤
      δ n (mapRes n r) :=
    hPRG n (mapRes n r) _ (hMap n r D hD)
  dsimp only
  exact hadv.trans (by gcongr)

/-- **`Distinguisher`-indexed concrete ZK hybrid transfer** via `gmwSeqPRGDistinguisher`. -/
theorem gmwSeqView_indistinguishableWithin_of_PRG
    {Resource TargetResource α : Type} {enc : α ↪ List Bool}
    {WithinZK : ℕ → Resource → ZKDistinguisher α → Prop}
    {WithinPRG : ℕ → TargetResource → Distinguisher → Prop}
    {mapRes : ℕ → Resource → TargetResource}
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (f : α → CNF ℕ) (k : ℕ → ℕ)
    {Vstar : ℕ → α → List Bool → WordOracleComp Unit (List Bool)}
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, x, aux) => Vstar n x aux))
    {a : ℕ → α} {w z : ℕ → List Bool} (hw_sat : ∀ n, ThreeSAT.verifier (f (a n), w n) = true)
    {δ : ℕ → TargetResource → ℝ≥0}
    (hMap : ∀ n r D, WithinZK n r D →
      WithinPRG n (mapRes n r)
        (gmwSeqPRGDistinguisher enc generator length k f Vstar D a w z))
    (hPRG : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (generator <$> BitString.sampleList (n + 7) >>= D n))
      (fun D n => ProbComp.eval (BitString.sampleList (length (n + 7)) >>= D n)) WithinPRG δ) :
    Game.IndistinguishableWithin
      (fun D n => distinguishingGame
        (zkRealView (gmwSeqProver generator (n + 7) (length (n + 7)) (f (a n)) (w n) (k n))
          (Vstar n (a n) (z n)))
        (D n (a n) (z n)))
      (fun D n => distinguishingGame
        (ProbComp.eval (gmwSeqSimulator enc generator length f k Vstar n (a n) (z n)))
        (D n (a n) (z n)))
      WithinZK
      (fun n r => (k n : ℝ≥0) * (7 / 8 : ℝ≥0) ^ (n + 1) +
        (dyadicSize (k n * ((n + 1) * totalLen (f (a n)))) : ℝ≥0) * δ n (mapRes n r)) := by
  intro n r D hD
  have hadv := gmwSeqView_advantage_le generator length f k hV D n (a n) (w n) (z n) (hw_sat n)
  have hprg := hPRG n (mapRes n r) _ (hMap n r D hD)
  change Game.advantage
      (ProbComp.eval (generator <$> BitString.sampleList (n + 7) >>=
        gmwSeqViewReduction enc generator length f k Vstar D n (a n) (w n) (z n)))
      (ProbComp.eval (BitString.sampleList (length (n + 7)) >>=
        gmwSeqViewReduction enc generator length f k Vstar D n (a n) (w n) (z n))) ≤
      δ n (mapRes n r) at hprg
  dsimp only
  exact hadv.trans (by gcongr)

/-- **Concrete-to-asymptotic sequential ZK recovery** from any concrete PRG bound `δ` whose
resource schedule `res n` yields `Negligible fun n => δ n (res n)`, for polynomially bounded `k`
and formula size `totalLen (f (a n))`. -/
theorem gmwSeqView_negligible_of_concrete
    {TargetResource α : Type} {enc : α ↪ List Bool}
    {WithinPRG : ℕ → TargetResource → (List Bool → ProbComp Bool) → Prop}
    (res : ℕ → TargetResource)
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (f : α → CNF ℕ) (k : ℕ → ℕ)
    {Vstar : ℕ → α → List Bool → WordOracleComp Unit (List Bool)}
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, x, aux) => Vstar n x aux))
    (adversary : ZKDistinguisher α)
    {a : ℕ → α} {w z : ℕ → List Bool} (hw_sat : ∀ n, ThreeSAT.verifier (f (a n), w n) = true)
    (hk_poly : PolynomiallyBounded k)
    (hf_poly : PolynomiallyBounded fun n => totalLen (f (a n)))
    {δ : ℕ → TargetResource → ℝ≥0}
    (hAdm : ∀ n, WithinPRG n (res n)
      (gmwSeqViewReduction enc generator length f k Vstar adversary n (a n) (w n) (z n)))
    (hPRG : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (generator <$> BitString.sampleList (n + 7) >>= D))
      (fun D n => ProbComp.eval (BitString.sampleList (length (n + 7)) >>= D)) WithinPRG δ)
    (hδ : Negligible fun n => δ n (res n)) :
    Negligible fun n => Game.advantage
      (distinguishingGame
        (zkRealView (gmwSeqProver generator (n + 7) (length (n + 7)) (f (a n)) (w n) (k n))
          (Vstar n (a n) (z n)))
        (adversary n (a n) (z n)))
      (distinguishingGame
        (ProbComp.eval (gmwSeqSimulator enc generator length f k Vstar n (a n) (z n)))
        (adversary n (a n) (z n))) := by
  have hconc := gmwSeqView_indistinguishableWithin_of_singlePRG
    (WithinZK := fun n r D => D = adversary ∧ r = res n)
    (WithinPRG := WithinPRG) (mapRes := fun _ r => r)
    generator length f k hV hw_sat
    (fun n _ _ h => h.2 ▸ h.1 ▸ hAdm n) hPRG
  have hbound (n : ℕ) :
      Game.advantage
        (distinguishingGame
          (zkRealView (gmwSeqProver generator (n + 7) (length (n + 7)) (f (a n)) (w n) (k n))
            (Vstar n (a n) (z n)))
          (adversary n (a n) (z n)))
        (distinguishingGame
          (ProbComp.eval (gmwSeqSimulator enc generator length f k Vstar n (a n) (z n)))
          (adversary n (a n) (z n))) ≤
      (k n : ℝ≥0) * (7 / 8 : ℝ≥0) ^ (n + 1) +
        (dyadicSize (k n * ((n + 1) * totalLen (f (a n)))) : ℝ≥0) * δ n (res n) :=
    hconc n (res n) adversary ⟨rfl, rfl⟩
  have hneg : Negligible fun n =>
      (k n : ℝ≥0) * (7 / 8 : ℝ≥0) ^ (n + 1) +
        (dyadicSize (k n * ((n + 1) * totalLen (f (a n)))) : ℝ≥0) * δ n (res n) := by
    negligible
  exact negligible_of_le hneg hbound

end GMW

/-! ### Cheating-prover sharpness and tightness attacks -/

/-- For any prover `P` that resets cleanly to `P.init` on all supported outcomes of `verifier`,
the acceptance probability of `k`-fold sequential repetition `(fun bs => bs.all id) <$>
OracleComp.replicate k verifier` equals `(acceptProb verifier P) ^ k` identically. -/
theorem acceptProb_replicate_all_eq_pow_of_reset {Operation : Type}
    {verifier : WordOracleComp Operation Bool} (P : Prover Operation)
    (hreset : ∀ b st', (b, st') ∈ (P.run verifier P.init).support → st' = P.init)
    (k : ℕ) :
    acceptProb ((fun bs => bs.all id) <$> OracleComp.replicate k verifier) P =
      (acceptProb verifier P) ^ k := by
  induction k with
  | zero =>
    simp [acceptProb, OracleComp.replicate, PMF.pure_map]
  | succ k ih =>
    rw [acceptProb_replicate_succ_tsum]
    calc ∑' x : Bool × P.State, (if x.1 = true then P.run verifier P.init x *
          acceptProb ((fun bs => bs.all id) <$> OracleComp.replicate k verifier)
            { P with init := x.2 } else 0)
        = ∑' x : Bool × P.State,
            (if x.1 = true then P.run verifier P.init x else 0) * (acceptProb verifier P) ^ k := by
          refine tsum_congr fun ⟨b, st⟩ => ?_
          cases b
          · simp
          · by_cases hmem : (true, st) ∈ (P.run verifier P.init).support
            · have hst := hreset true st hmem
              subst hst
              simpa using congrArg (P.run verifier P.init (true, P.init) * ·) ih
            · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]
      _ = acceptProb verifier P * (acceptProb verifier P) ^ k :=
          tsum_if_run_mul verifier P ((acceptProb verifier P) ^ k)
      _ = (acceptProb verifier P) ^ (k + 1) := by ring

/-- **Generic cheating-prover attack against sequential repetition**: if a resetting prover `P`
accepted in `Within n r P` fools `verifier n (a n)` with probability at least `p`, it fools
`k n`-fold sequential repetition with probability at least `p ^ (k n)`, refuting `Game.SuccWithin`
for every `ε n r < p ^ (k n)` over arbitrary `{Within}`. -/
theorem not_soundness_replicate_succWithin_of_reset_attack
    {Resource : Type*} {Operation α : Type}
    {Within : ℕ → Resource → Prover Operation → Prop}
    {verifier : ℕ → α → WordOracleComp Operation Bool} {a : ℕ → α}
    (k : ℕ → ℕ) {ε : ℕ → Resource → ℝ≥0} {p : ℝ≥0} {n : ℕ} {r : Resource}
    (P : Prover Operation)
    (hreset : ∀ b st', (b, st') ∈ (P.run (verifier n (a n)) P.init).support → st' = P.init)
    (hacc : (p : ℝ≥0∞) ≤ acceptProb (verifier n (a n)) P)
    (hw : Within n r P) (hlt : ε n r < p ^ (k n)) :
    ¬ Game.SuccWithin
        (soundnessGame (fun m x =>
          (fun bs => bs.all id) <$> OracleComp.replicate (k m) (verifier m x)) a)
        Within ε := by
  intro hsucc
  have hle := hsucc n r P hw
  rw [succProbability_soundnessGame, acceptProb_replicate_all_eq_pow_of_reset P hreset (k n)] at hle
  have hge : (p ^ (k n) : ℝ≥0) ≤ ((acceptProb (verifier n (a n)) P) ^ (k n)).toNNReal := by
    have hne : acceptProb (verifier n (a n)) P ≠ ⊤ := by
      simp only [acceptProb]; exact PMF.apply_ne_top _ true
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (ENNReal.pow_ne_top hne)]
    simpa only [ENNReal.coe_pow] using pow_le_pow_left' hacc (k n)
  exact not_lt_of_ge (hge.trans hle) hlt

namespace GMW

/-- Deterministic state-resetting two-round cheating prover for `gmwVerifier` and `gmwSeqVerifier`,
targeting the fixed 3-bit challenge `[false, false, false]`. On query 1 (`false`) it outputs Naor
commitments to `simBits φ [false, false, false] [] [] []` using zero seeds and transitions to
`true`; on query 2 (`true`) it opens the `[false, false, false]` coordinates and resets its state
back to `false = init`. -/
@[expose] noncomputable def gmwFixedChallengeCheatProver (generator : List Bool → List Bool)
    (s m : ℕ) (φ : CNF ℕ) : Prover Unit where
  State := Bool
  init := false
  respond q st :=
    let ch₀ := [false, false, false]
    let coins : ProverCoins :=
      ⟨simBits φ ch₀ [] [] [], List.replicate (totalLen φ) (List.replicate s false)⟩
    PMF.pure <|
      if st then (honestReply2 s φ coins ch₀, false)
      else (honestReply1 generator m φ coins q.2, true)

private theorem run_gmwVerifier_cheat_eq {α : Type} (generator : List Bool → List Bool)
    (length : ℕ → ℕ) (f : α → CNF ℕ) (n : ℕ) (a : α) :
    let φ := f a
    let s := n + 7
    let m := length s
    let P := gmwFixedChallengeCheatProver generator s m φ
    let coins : ProverCoins :=
      ⟨simBits φ [false, false, false] [] [] [],
        List.replicate (totalLen φ) (List.replicate s false)⟩
    P.run (gmwVerifier generator length f n a) P.init =
      ((BitString.uniformList m).bind fun r =>
        (BitString.uniformList 3).map fun ch =>
          (verifyTranscript generator s m φ r
            ((honestReply1 generator m φ coins r).take (totalLen φ * m)) ch
            ((honestReply2 s φ coins [false, false, false]).take (totalLen φ * (s + 1))),
            P.init)) := by
  intro φ s m P coins
  change _ = ((BitString.uniformList m).bind fun r =>
    (BitString.uniformList 3).map fun ch =>
      (verifyTranscript generator s m φ r
        ((honestReply1 generator m φ coins r).take (totalLen φ * m)) ch
        ((honestReply2 s φ coins [false, false, false]).take (totalLen φ * (s + 1))),
        false))
  simp only [P, Prover.run, gmwVerifier, gmwFixedChallengeCheatProver,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, BitString.eval_sampleList,
    PMF.bind_map, PMF.pure_map, PMF.pure_bind, Function.comp_def]
  rfl

/-- `gmwFixedChallengeCheatProver` resets its `Bool` state to `init = false` after every execution
of `gmwVerifier`. -/
theorem run_gmwVerifier_gmwFixedChallengeCheatProver_reset {α : Type}
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (f : α → CNF ℕ) (n : ℕ) (a : α) :
    let P := gmwFixedChallengeCheatProver generator (n + 7) (length (n + 7)) (f a)
    ∀ b st', (b, st') ∈ (P.run (gmwVerifier generator length f n a) P.init).support →
      st' = P.init := by
  intro P b st' hmem
  dsimp only [P] at hmem
  rw [run_gmwVerifier_cheat_eq] at hmem
  rw [PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨r, _, hch⟩
  rw [PMF.mem_support_map_iff] at hch
  rcases hch with ⟨ch, _, heq⟩
  exact (Prod.ext_iff.mp heq).2.symm

private theorem length_flatten_eq_mul {α : Type*} {l : List (List α)} {m : ℕ}
    (hm : ∀ w ∈ l, w.length = m) : l.flatten.length = l.length * m := by
  rw [List.length_flatten, List.map_eq_replicate_iff.mpr hm, List.sum_replicate, smul_eq_mul]

private theorem verifyTranscript_cheat_true {generator : List Bool → List Bool}
    {s m : ℕ} {φ : CNF ℕ} {r : List Bool}
    (hwidth : (φ.all fun c => decide (c.length ≤ 3)) = true)
    (hgen : (generator (List.replicate s false)).length = m) :
    let ch₀ := [false, false, false]
    let coins : ProverCoins :=
      ⟨simBits φ ch₀ [] [] [], List.replicate (totalLen φ) (List.replicate s false)⟩
    verifyTranscript generator s m φ r
      ((honestReply1 generator m φ coins r).take (totalLen φ * m)) ch₀
      ((honestReply2 s φ coins ch₀).take (totalLen φ * (s + 1))) = true := by
  intro ch₀ coins
  have hbits : coins.bits.length = totalLen φ := length_simBits φ ch₀ [] [] []
  have hmem_commit : ∀ w ∈ naorCommitSplit generator (BitString.listRow m 0 r)
      (List.replicate (totalLen φ) true) coins.bits coins.seeds [], w.length = m := by
    intro w hw
    rw [naorCommitSplit_eq_map, List.mem_map] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    have hlt : i < totalLen φ := hbits ▸ List.mem_range.mp hi
    simp only [coins, List.getD_eq_getElem?_getD, List.getElem?_replicate, hlt, ↓reduceIte,
      Option.getD_some, naorCommitAt_true, naorCommit]
    split_ifs <;> simp [hgen]
  have hflat : (naorCommitSplit generator (BitString.listRow m 0 r)
      (List.replicate (totalLen φ) true) coins.bits coins.seeds []).flatten.length =
      totalLen φ * m := by
    rw [length_flatten_eq_mul hmem_commit, length_naorCommitSplit, hbits]
  have hr1 : honestReply1 generator m φ coins r =
      (naorCommitSplit generator (BitString.listRow m 0 r) (List.replicate (totalLen φ) true)
        coins.bits coins.seeds []).flatten := by
    simp only [honestReply1, proverReply1, hbits]
    exact List.take_of_length_le hflat.le
  have hr1_len : (honestReply1 generator m φ coins r).length = totalLen φ * m := hr1 ▸ hflat
  have hr2_len : (honestReply2 s φ coins ch₀).length = totalLen φ * (s + 1) := by
    simpa [honestReply2, hbits] using length_proverReply2_any s φ ch₀ coins.bits coins.seeds
  rw [List.take_of_length_le hr1_len.le, List.take_of_length_le hr2_len.le]
  have htake : (honestReply2 s φ coins ch₀).take (totalLen φ) = coins.bits := by
    rw [honestReply2, proverReply2, List.take_left' (by simp [hbits]), naorMaskBits_simBits]
  have hdrop : (honestReply2 s φ coins ch₀).drop (totalLen φ) =
      (naorSelectSeeds s (allOpenFlags φ ch₀ coins.bits) coins.bits coins.seeds).flatten := by
    rw [honestReply2, proverReply2, List.drop_left' (by simp [hbits])]
  dsimp only [verifyTranscript] at htake hdrop ⊢
  rw [htake, hdrop]
  refine (Bool.and_eq_true _ _).mpr ⟨by simp [coins, hwidth], ?_⟩
  simp only [verifyCommitments, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq]
  intro i hi
  by_cases hfi : (allOpenFlags φ ch₀ coins.bits).getD i false = true
  · right
    have hi_bits : i < coins.bits.length := hbits ▸ hi
    have hseed_i : BitString.listRow s i
        (naorSelectSeeds s (allOpenFlags φ ch₀ coins.bits) coins.bits coins.seeds).flatten =
        List.replicate s false := by
      rw [BitString.listRow_flatten (fun _ hw => length_mem_naorSelectSeeds hw) (by simp [hi_bits]),
        getD_naorSelectSeeds _ _ _ _ i hi_bits, hfi]
      simp [coins, hi, BitString.listRow]
    have hcommit_i : BitString.listRow m i (honestReply1 generator m φ coins r) =
        naorCommit generator (BitString.listRow m 0 r) (coins.bits.getD i false)
          (List.replicate s false) := by
      rw [hr1, BitString.listRow_flatten hmem_commit (by simp [hbits, hi]),
        getD_naorCommitSplit _ _ _ _ _ _ i hi_bits]
      simp [coins, hi]
    rw [hseed_i, hcommit_i]
  · left; exact Bool.eq_false_iff.mpr hfi

/-- **Single-session `1 / 8` cheating-prover attack** against `gmwVerifier`: for EVERY well-formed
3CNF formula `f a` (including unsatisfiable ones!) and ANY length-preserving `generator`,
`gmwFixedChallengeCheatProver` makes `gmwVerifier` accept with probability at least `1 / 8`
(matching the `naorBindingProb + 1 / 8` upper bound in
`CslibFrontier/Crypto/Computational/GMW/Soundness.lean`). -/
theorem acceptProb_gmwVerifier_gmwFixedChallengeCheatProver_ge {α : Type}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ seed, (generator seed).length = length seed.length)
    (f : α → CNF ℕ) (n : ℕ) (a : α)
    (hwidth : ((f a).all fun c => decide (c.length ≤ 3)) = true) :
    (1 / 8 : ℝ≥0∞) ≤
      acceptProb (gmwVerifier generator length f n a)
        (gmwFixedChallengeCheatProver generator (n + 7) (length (n + 7)) (f a)) := by
  let φ := f a
  let s := n + 7
  let m := length s
  let coins : ProverCoins :=
    ⟨simBits φ [false, false, false] [] [] [], List.replicate (totalLen φ) (List.replicate s false)⟩
  have hch_prob : BitString.uniformList 3 [false, false, false] = (1 / 8 : ℝ≥0∞) := by
    have h := BitString.uniformList_map_apply id 3 [false, false, false]
    simp only [PMF.map_id, id_eq] at h
    rw [show (Finset.univ.filter fun r : Fin 3 → Bool =>
        List.ofFn r = [false, false, false]).card = 1 from by decide] at h
    norm_num at h
    rw [one_div]
    exact h
  let P := gmwFixedChallengeCheatProver generator s m φ
  rw [acceptProb, run_gmwVerifier_cheat_eq, PMF.map_bind, PMF.bind_apply]
  calc (1 / 8 : ℝ≥0∞)
      = ∑' r, BitString.uniformList m r * (1 / 8 : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ ∑' r, BitString.uniformList m r *
          (((BitString.uniformList 3).map fun ch =>
            (verifyTranscript generator s m φ r
              ((honestReply1 generator m φ coins r).take (totalLen φ * m)) ch
              ((honestReply2 s φ coins [false, false, false]).take (totalLen φ * (s + 1))),
              P.init)).map Prod.fst) true := by
        refine tsum_le_tsum fun r => mul_le_mul_right ?_ _
        rw [PMF.map_comp, PMF.map_apply]
        have hvt := verifyTranscript_cheat_true (generator := generator) (s := s) (m := m)
          (φ := φ) (r := r) hwidth
          (by simpa only [List.length_replicate] using hlen (List.replicate s false))
        refine le_trans ?_ (le_tsum _ [false, false, false])
        dsimp only [Function.comp_def, coins]
        simp [hvt, hch_prob]

/-- **Sequential `(1 / 8) ^ (k n)` cheating-prover attack** against `gmwSeqVerifier` for every
well-formed 3CNF formula `f a` (including unsatisfiable ones!). -/
theorem acceptProb_gmwSeqVerifier_gmwFixedChallengeCheatProver_ge {α : Type}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ}
    (hlen : ∀ seed, (generator seed).length = length seed.length)
    (f : α → CNF ℕ) (n : ℕ) (a : α)
    (hwidth : ((f a).all fun c => decide (c.length ≤ 3)) = true) :
    (1 / 8 : ℝ≥0∞) ^ (k n) ≤
      acceptProb (gmwSeqVerifier generator length f k n a)
        (gmwFixedChallengeCheatProver generator (n + 7) (length (n + 7)) (f a)) := by
  let P := gmwFixedChallengeCheatProver generator (n + 7) (length (n + 7)) (f a)
  rw [gmwSeqVerifier, acceptProb_replicate_all_eq_pow_of_reset P
    (run_gmwVerifier_gmwFixedChallengeCheatProver_reset generator length f n a) (k n)]
  exact pow_le_pow_left' (acceptProb_gmwVerifier_gmwFixedChallengeCheatProver_ge hlen f n a hwidth)
    (k n)

/-- **Unamplified `1 / 8` soundness sharpness**: over any `{Within}` containing
`gmwFixedChallengeCheatProver`, unamplified `gmwVerifier` cannot satisfy `Game.SuccWithin` with
error strictly below `1 / 8` ([GoldreichMicaliWigderson1991]; [Goldreich2001], Section 4.3). -/
theorem not_gmwVerifier_succWithin {Resource : Type*} {α : Type}
    {Within : ℕ → Resource → Prover Unit → Prop}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ seed, (generator seed).length = length seed.length)
    (f : α → CNF ℕ) (a : ℕ → α) {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hwidth : ((f (a n)).all fun c => decide (c.length ≤ 3)) = true)
    (hw : Within n r (gmwFixedChallengeCheatProver generator (n + 7) (length (n + 7)) (f (a n))))
    (hlt : ε n r < (1 / 8 : ℝ≥0)) :
    ¬ Game.SuccWithin (soundnessGame (gmwVerifier generator length f) a) Within ε := by
  intro hsucc
  have hle := hsucc n r _ hw
  rw [succProbability_soundnessGame] at hle
  have hge : (1 / 8 : ℝ≥0) ≤ (acceptProb (gmwVerifier generator length f n (a n))
      (gmwFixedChallengeCheatProver generator (n + 7) (length (n + 7)) (f (a n)))).toNNReal := by
    have hne : acceptProb (gmwVerifier generator length f n (a n))
        (gmwFixedChallengeCheatProver generator (n + 7) (length (n + 7)) (f (a n))) ≠ ⊤ := by
      simp only [acceptProb]; exact PMF.apply_ne_top _ true
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hne]
    simpa only [ENNReal.coe_div (by norm_num : (8 : ℝ≥0) ≠ 0), ENNReal.coe_one,
      ENNReal.coe_ofNat] using
      acceptProb_gmwVerifier_gmwFixedChallengeCheatProver_ge hlen f n (a n) hwidth
  exact not_lt_of_ge (hge.trans hle) hlt

/-- **Sequential `(1 / 8) ^ (k n)` soundness sharpness**: over any `{Within}` containing
`gmwFixedChallengeCheatProver`, `gmwSeqVerifier` cannot satisfy `Game.SuccWithin` with error
strictly below `(1 / 8 : ℝ≥0) ^ (k n)`. -/
theorem not_gmwSeqVerifier_succWithin {Resource : Type*} {α : Type}
    {Within : ℕ → Resource → Prover Unit → Prop}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ}
    (hlen : ∀ seed, (generator seed).length = length seed.length)
    (f : α → CNF ℕ) (a : ℕ → α) {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hwidth : ((f (a n)).all fun c => decide (c.length ≤ 3)) = true)
    (hw : Within n r (gmwFixedChallengeCheatProver generator (n + 7) (length (n + 7)) (f (a n))))
    (hlt : ε n r < (1 / 8 : ℝ≥0) ^ (k n)) :
    ¬ Game.SuccWithin (soundnessGame (gmwSeqVerifier generator length f k) a) Within ε :=
  not_soundness_replicate_succWithin_of_reset_attack k
    (gmwFixedChallengeCheatProver generator (n + 7) (length (n + 7)) (f (a n)))
    (run_gmwVerifier_gmwFixedChallengeCheatProver_reset generator length f n (a n))
    (by simpa only [ENNReal.coe_div (by norm_num : (8 : ℝ≥0) ≠ 0), ENNReal.coe_one,
          ENNReal.coe_ofNat] using
        acceptProb_gmwVerifier_gmwFixedChallengeCheatProver_ge hlen f n (a n) hwidth)
    hw hlt

end GMW

end Cslib.Crypto
