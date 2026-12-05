/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.FlipHeadBit
public import CslibFrontier.Crypto.Computational.TargetCollisionResistant.Concrete
public import CslibFrontier.Crypto.Computational.TCRSignature.ManyTime
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete security of target collision-resistant hash-and-sign signatures

Provides resource-indexed (`Game.SuccWithin`) security transfers and sharp forgery attacks over
`CslibFrontier.Crypto.Computational.TCRSignature` and
`CslibFrontier.Crypto.Computational.TCRSignature.ManyTime`:

1. **Concrete EUF-CMA transfers (`..._of_reduction`)**:
   * `Cslib.Crypto.TCRSignature.succWithin_indexedEufCmaGame_tcrSignature_of_reduction`: concrete
     additive bound `εS (otsParam H n) (mapSig n r) + εH n (mapTcr n r)` for `TCRSignature.scheme`.
   * `Cslib.Crypto.TCRSignature.succWithin_wordScheme_eufCmaGame_of_reduction`: concrete Boneh–Shoup
     Theorem 13.2 bound `εS (otsParam H n) (mapSig n r) + dyadicSize (fuelUpper ...) * εH n
     (mapTcr n r)` for `TCRSignature.wordScheme`.
   * Consistent with #5285/#11120 scoping, these transfer helpers take explicit machine realizations
     and reduction-admission premises mapping constructed reductions into `(SigWithin, TcrWithin)`
     rather than proving explicit machine runtime bounds; strict PPT certificates are proved
     separately in the base modules.
2. **Concrete collision-reuse sharpness attacks (`pairReuseIndexedForger`, `pairReuseWordForger`)**:
   * Explicit 1-query strict oracle-PPT forgers querying `m₀` and replaying the signature on `m₁`.
   * For **every** `S : SignatureScheme` and `H : KeyedHashFamily`, both games' success probability
     is at least the fresh-key collision probability `Pr[H.eval n k m₀ = H.eval n k m₁]`, refuting
     refuting `Game.SuccWithin` over arbitrary `Within` whenever `ε n r` lies strictly below it
     (`not_succWithin_indexedEufCmaGame_pairReuse`,
     `not_succWithin_wordScheme_eufCmaGame_pairReuse`).
3. **Why the hash key must be fresh per signature (`fixedKeyHashSign`)**:
   * `Cslib.Crypto.TCRSignature.fixedKeyHashSign` places `k` in `pk` instead of sampling it inside
     `sign`.
   * On `targetedPairHashFamily` (which is unconditionally TCR at `≤ 2 / 2 ^ n` on `n`-bit words),
     the 1-query strict oracle-PPT forger `fixedKeyTargetedForger` reads `k` from `pk`, queries `k`,
     and forges on `flipHeadBit k` with probability `1` at every `n ≥ 1`
     (`not_succWithin_fixedKeyHashSign_targetedPairHash`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 13.2.1 (construction `(13.2)` on p. 533 and Theorem 13.2 on p. 534).
-/

public section

namespace Cslib.Crypto

open Probability ProbComp _root_.Turing _root_.Turing.MultiTapeMachine _root_.Turing.MultiTapePTM
  _root_.Turing.MultiTapeTM
open scoped NNReal ENNReal

namespace TCRSignature

/-! ### Concrete `Game.SuccWithin` transfers (`..._of_reduction`) -/

/-- **Concrete EUF-CMA transfer helper for `TCRSignature.scheme`**: transfers concrete
`Game.SuccWithin` bounds `(SigWithin, εS)` on `S.eufOneTimeGame` and `(TcrWithin, εH)` on `H`'s
`targetCollisionGame` to `(TCRSignature.scheme S H).indexedEufCmaGame`, giving the explicit
additive loss `εS (otsParam H n) (mapSig n r) + εH n (mapTcr n r)`. This is a reduction-transfer
helper taking machine realizations and `hTarget` admission premises on the constructed reductions.
-/
theorem succWithin_indexedEufCmaGame_tcrSignature_of_reduction
    {SigResource TcrResource TargetResource : Type*}
    (S : SignatureScheme) (H : KeyedHashFamily) (sigBound : ℕ → ℕ)
    (hsigBound : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen (otsParam H n))).support,
      ∀ msg, msg.length = otsParam H n →
      ∀ ots ∈ (ProbComp.eval (S.sign keys.2 msg)).support, ots.length ≤ sigBound n)
    {SigWithin : ℕ → SigResource → Forger → Prop}
    {TcrWithin : ℕ → TcrResource → TargetCollisionFinder → Prop}
    {TargetWithin : ℕ → TargetResource → IndexedForger → Prop}
    {εS : ℕ → SigResource → ℝ≥0} {εH : ℕ → TcrResource → ℝ≥0}
    (hS : Game.SuccWithin (fun F m => ProbComp.eval (S.eufOneTimeGame F m)) SigWithin εS)
    (hH : Game.SuccWithin
      (fun T n => ProbComp.eval (targetCollisionGame H.keyLen H.eval (fun _ _ => true) T n))
      TcrWithin εH)
    (mapSig : ℕ → TargetResource → SigResource) (mapTcr : ℕ → TargetResource → TcrResource)
    (hTarget : ∀ n r A, TargetWithin n r A →
      ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
        (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ),
        (∀ (input : ℕ × List Bool) (State : Type)
          (oracle : Unit × List Bool → StateT State PMF (List Bool)) s,
          (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) oracle)
              (encIndexedSignedMessage <$> A input.1 input.2)).run s =
          (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) oracle)
              (machine.runOracle
                (c * ((encProd encUnary encBits input).length + 1) ^ d)
                (encProd encUnary encBits input))).run s) ∧
        SigWithin (otsParam H n) (mapSig n r) (oneTimeForger H sigBound machine c d) ∧
        TcrWithin n (mapTcr n r) (tcrAdversary S H machine c d)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval ((TCRSignature.scheme S H).indexedEufCmaGame A n))
      TargetWithin
      (fun n r => εS (otsParam H n) (mapSig n r) + εH n (mapTcr n r)) := by
  intro n r A hw
  obtain ⟨k, Control, _, machine, c, d, hmachine, hsigW, htcrW⟩ := hTarget n r A hw
  have hle := succProbability_indexedEufCmaGame_le_of_machine S H sigBound hsigBound A
    machine c d hmachine n
  exact hle.trans (add_le_add
    (hS (otsParam H n) (mapSig n r) (oneTimeForger H sigBound machine c d) hsigW)
    (hH n (mapTcr n r) (tcrAdversary S H machine c d) htcrW))

/-- Concrete step helper matching [BonehShoup2023], Theorem 13.2 for `TCRSignature.wordScheme`:
transfers concrete `Game.SuccWithin` bounds `(SigWithin, εS)` on `S.eufCmaGame` and
`(TcrWithin, εH)` on `H`'s `targetCollisionGame` to `(TCRSignature.wordScheme S H).eufCmaGame`,
yielding `εS (otsParam H n) (mapSig n r) + dyadicSize (fuelUpper H ckg dkg c d n) * εH ...`
matching [BonehShoup2023], Theorem 13.2. -/
theorem succWithin_wordScheme_eufCmaGame_of_reduction
    {SigResource TcrResource TargetResource : Type*}
    (S : SignatureScheme) (H : KeyedHashFamily)
    (ckg dkg : ℕ)
    (hpkBound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen (otsParam H n))).support →
      pk.length ≤ ckg * (otsParam H n + 1) ^ dkg)
    (sigBound : ℕ → ℕ)
    (hsigBound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen (otsParam H n))).support →
      ∀ msg, msg.length = otsParam H n →
      ∀ ots ∈ (ProbComp.eval (S.sign sk msg)).support, ots.length ≤ sigBound n)
    {SigWithin : ℕ → SigResource → Forger → Prop}
    {TcrWithin : ℕ → TcrResource → TargetCollisionFinder → Prop}
    {TargetWithin : ℕ → TargetResource → Forger → Prop}
    {εS : ℕ → SigResource → ℝ≥0} {εH : ℕ → TcrResource → ℝ≥0}
    (hS : Game.SuccWithin (fun F m => ProbComp.eval (S.eufCmaGame F m)) SigWithin εS)
    (hH : Game.SuccWithin
      (fun T n => ProbComp.eval (targetCollisionGame H.keyLen H.eval (fun _ _ => true) T n))
      TcrWithin εH)
    (mapSig : ℕ → TargetResource → SigResource) (mapTcr : ℕ → TargetResource → TcrResource)
    (mapClock : ℕ → TargetResource → ℕ × ℕ)
    (hTarget : ∀ n r A, TargetWithin n r A →
      ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
        (machine : MultiTapePTM k Bool Control Unit),
        (∀ (input : ℕ × List Bool) (State : Type)
          (oracle : Unit × List Bool → StateT State PMF (List Bool)) s,
          (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) oracle)
              ((encProd encBits encBits) <$> A input.1 input.2)).run s =
          (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) oracle)
              (machine.runOracle
                ((mapClock n r).1 * ((encProd encUnary encBits input).length + 1) ^
                  (mapClock n r).2)
                (encProd encUnary encBits input))).run s) ∧
        SigWithin (otsParam H n) (mapSig n r) (manyTimeForger H sigBound A) ∧
        TcrWithin n (mapTcr n r)
          (tcrMultiAdversary S H machine ckg dkg (mapClock n r).1 (mapClock n r).2)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval ((TCRSignature.wordScheme S H).eufCmaGame A n))
      TargetWithin
      (fun n r => εS (otsParam H n) (mapSig n r) +
        (dyadicSize (fuelUpper H ckg dkg (mapClock n r).1 (mapClock n r).2 n) : ℝ≥0) *
          εH n (mapTcr n r)) := by
  intro n r A hw
  obtain ⟨k, Control, _, machine, hmachine, hsigW, htcrW⟩ := hTarget n r A hw
  let c := (mapClock n r).1
  let d := (mapClock n r).2
  have hle := succProbability_wordScheme_eufCmaGame_le_of_machine S H ckg dkg hpkBound sigBound
    hsigBound A machine c d hmachine n
  exact hle.trans (add_le_add
    (hS (otsParam H n) (mapSig n r) (manyTimeForger H sigBound A) hsigW)
    (mul_le_mul_of_nonneg_left
      (hH n (mapTcr n r) (tcrMultiAdversary S H machine ckg dkg c d) htcrW) zero_le))

/-! ### Quantitative collision-reuse sharpness attacks (`pairReuse*Forger`) -/

/-- Explicit 1-query indexed forger against `TCRSignature.scheme`: queries `(0, m₀)` and outputs
the signature replayed on `m₁`. -/
@[expose]
def pairReuseIndexedForger (m₀ m₁ : List Bool) (replyBound : ℕ → ℕ) : IndexedForger :=
  fun n _ => do
    let sig ← List.take (replyBound n) <$>
      ProbOracleComp.query ((), encProd encUnary encBits (0, m₀))
    return (0, m₁, sig)

/-- `pairReuseIndexedForger` makes at most `1` signing-oracle query on every input `(n, pk)`. -/
theorem isQueryBounded_pairReuseIndexedForger (m₀ m₁ : List Bool) (replyBound : ℕ → ℕ)
    (n : ℕ) (pk : List Bool) :
    (pairReuseIndexedForger m₀ m₁ replyBound n pk).IsQueryBounded 1 := by
  unfold pairReuseIndexedForger
  rw [bind_map_left]
  exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `pairReuseIndexedForger` is uniformly strict oracle PPT whenever `replyBound` is computable in
plain polynomial time on unary `n`. -/
theorem isOraclePPT_pairReuseIndexedForger (m₀ m₁ : List Bool) {replyBound : ℕ → ℕ}
    (hbound : ComputableInPolyTime replyBound encUnary encUnary) :
    IsOraclePPT encIndexedSignedMessage (pairReuseIndexedForger m₀ m₁ replyBound) := by
  apply IsOraclePPTOn.isOraclePPT
  let In := ℕ × List Bool
  let encIn : In ↪ List Bool := encProd encUnary encBits
  have hn : ComputableInPolyTime (fun p : In => p.1) encIn encUnary := .fst _ _
  have hquery : IsOraclePPTOn (Operation := Unit) encIn encBits
      (fun p : In => List.take (replyBound p.1) <$>
        ProbOracleComp.query ((), encProd encUnary encBits (0, m₀))) :=
    IsOraclePPTOn.query_take () (.const (encProd encUnary encBits (0, m₀))) (hn.trans hbound)
  have hpost : ComputableInPolyTime (fun q : In × List Bool => (0, m₁, q.2))
      (encProd encIn encBits) encIndexedSignedMessage := by
    let p0 : ComputableInPolyTime (fun _ : In × List Bool => (0 : ℕ))
        (encProd encIn encBits) encUnary := .const 0
    let pm : ComputableInPolyTime (fun _ : In × List Bool => m₁)
        (encProd encIn encBits) encBits := .const m₁
    exact (p0.prod (pm.prod (.snd encIn encBits))).of_enc_eq fun _ => rfl
  exact (hquery.bind_with (second := fun _ sig => pure (0, m₁, sig))
    (hpost.isOraclePPTOn (Operation := Unit))).congr fun _ _ _ _ => rfl

/-- Quantitative collision probability of `H.eval n` on distinct pair `(m₀, m₁)` under uniform
`H.keyLen n`-bit keys. -/
@[expose]
noncomputable def keyedHashCollisionProb (H : KeyedHashFamily) (n : ℕ) (m₀ m₁ : List Bool) :
    ℝ≥0 :=
  (((BitString.uniformList (H.keyLen n)).bind fun k =>
    PMF.pure (decide (H.eval n k m₀ = H.eval n k m₁))) true).toNNReal

private theorem pairReuse_hash_bind_le (S : SignatureScheme) (H : KeyedHashFamily)
    (m₀ m₁ : List Bool) (replyBound sigBound : ℕ → ℕ) {n : ℕ}
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (S.keyGen (otsParam H n))).support)
    (hsigBound : ∀ msg, msg.length = otsParam H n →
      ∀ ots ∈ (ProbComp.eval (S.sign keys.2 msg)).support, ots.length ≤ sigBound n)
    (hreply : 2 * H.keyLen n + 1 + sigBound n ≤ replyBound n) :
    ((BitString.uniformList (H.keyLen n)).bind fun k =>
        PMF.pure (decide (H.eval n k m₀ = H.eval n k m₁))) true ≤
      ((BitString.uniformList (H.keyLen n)).bind fun k =>
        (ProbComp.eval (S.sign keys.2 (otsMsg H n k (H.eval n k m₀)))).bind fun ots =>
          PMF.pure
            (verify S H (encProd encUnary encBits (n, keys.1)) 0 m₁
              (List.take (replyBound n) (encProd encBits encBits (k, ots))))) true := by
  refine PMF.bind_apply_mono_on_support _ _ fun k hk => ?_
  have hkLen : k.length = H.keyLen n := BitString.length_of_mem_support_uniformList hk
  have hmsgLen : (otsMsg H n k (H.eval n k m₀)).length = otsParam H n := length_otsMsg H n k _
  by_cases hcol : H.eval n k m₀ = H.eval n k m₁
  · have hconst : (PMF.pure (decide (H.eval n k m₀ = H.eval n k m₁))) true =
        ((ProbComp.eval (S.sign keys.2 (otsMsg H n k (H.eval n k m₀)))).bind
          fun _ => PMF.pure true) true := by
      simp only [PMF.bind_const, hcol, decide_true]
    rw [hconst]
    refine PMF.bind_apply_mono_on_support _ _ fun ots hots => ?_
    have hotsLen := hsigBound _ hmsgLen ots hots
    have hsigLen : (encProd encBits encBits (k, ots)).length ≤ replyBound n := by
      simp only [length_encProd, encBits_apply, hkLen]; omega
    have htake : (encProd encBits encBits (k, ots)).take (replyBound n) =
        encProd encBits encBits (k, ots) := List.take_of_length_le hsigLen
    have hv := S.verify_sign (otsParam H n) keys hkeys _ hmsgLen ots hots
    simp only [htake, verify, keyDecoder.decode_enc, sigDecoder.decode_enc,
      beq_self_eq_true, hkLen, ← hcol, hv, Bool.and_self, le_rfl]
  · simp [hcol]

/-- **Sharpness of TCR in `TCRSignature.scheme`**: for **every** signature scheme `S` and keyed
hash `H`, whenever `m₀ ≠ m₁` and `replyBound n` covers `(k, ots)` lengths at `n`,
`pairReuseIndexedForger m₀ m₁ replyBound` wins `(TCRSignature.scheme S H).indexedEufCmaGame` with
probability at least `keyedHashCollisionProb H n m₀ m₁` (in particular `= 1` for always-colliding
pairs and `≥ 1 / 2` for half-key collisions). -/
theorem succProbability_indexedEufCmaGame_pairReuse_ge
    (S : SignatureScheme) (H : KeyedHashFamily) {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁)
    (replyBound sigBound : ℕ → ℕ) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen (otsParam H n))).support,
      ∀ msg, msg.length = otsParam H n →
      ∀ ots ∈ (ProbComp.eval (S.sign keys.2 msg)).support, ots.length ≤ sigBound n)
    (hreply : 2 * H.keyLen n + 1 + sigBound n ≤ replyBound n) :
    keyedHashCollisionProb H n m₀ m₁ ≤
      Game.succProbability
        (ProbComp.eval
          ((TCRSignature.scheme S H).indexedEufCmaGame
            (pairReuseIndexedForger m₀ m₁ replyBound) n)) := by
  have hmem_not : ([(0, m₀)] : List (ℕ × List Bool)).contains (0, m₁) = false := by
    simp [hne.symm]
  have heval_ge :
      ((BitString.uniformList (H.keyLen n)).bind fun k =>
          PMF.pure (decide (H.eval n k m₀ = H.eval n k m₁))) true ≤
        (ProbComp.eval
          ((TCRSignature.scheme S H).indexedEufCmaGame
            (pairReuseIndexedForger m₀ m₁ replyBound) n)) true := by
    simp only [IndexedSignatureScheme.indexedEufCmaGame, scheme_keyGen, scheme_verify, keyGen,
      pairReuseIndexedForger, bind_map_left, ProbComp.eval_bind, ProbComp.eval_pure,
      OracleComp.interpret_bind, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
      ProbOracleComp.interpret_query, PMF.bind_bind, PMF.pure_bind]
    have hinner : ∀ keys ∈ (ProbComp.eval (S.keyGen (otsParam H n))).support,
        ((BitString.uniformList (H.keyLen n)).bind fun k =>
            PMF.pure (decide (H.eval n k m₀ = H.eval n k m₁))) true ≤
          (ProbComp.eval
            (((scheme S H).indexedSigningOracle n (encProd encUnary encBits (n, keys.2))
              ((), encProd encUnary encBits (0, m₀))).run []) |>.bind fun p =>
              PMF.pure (decide (0 < (scheme S H).capacity n) &&
                !p.2.contains (0, m₁) &&
                verify S H (encProd encUnary encBits (n, keys.1)) 0 m₁
                  (List.take (replyBound n) p.1))) true := by
      intro keys hkeys
      simp only [StateT.run, IndexedSignatureScheme.indexedSigningOracle,
        IndexedSignatureScheme.requestDecoder.decode_enc, scheme_capacity, scheme_sign,
        Nat.zero_lt_one, decide_true, Bool.true_and, List.map_nil, List.not_mem_nil,
        not_false_eq_true, and_self, ↓reduceIte, sign, keyDecoder.decode_enc, hmem_not,
        Bool.not_false, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
        PMF.bind_bind, PMF.pure_bind]
      exact pairReuse_hash_bind_le S H m₀ m₁ replyBound sigBound hkeys (hsigBound keys hkeys) hreply
    calc ((BitString.uniformList (H.keyLen n)).bind fun k =>
            PMF.pure (decide (H.eval n k m₀ = H.eval n k m₁))) true
        = ((ProbComp.eval (S.keyGen (otsParam H n))).bind fun _ =>
            (BitString.uniformList (H.keyLen n)).bind fun k =>
              PMF.pure (decide (H.eval n k m₀ = H.eval n k m₁))) true := by
          rw [PMF.bind_const]
      _ ≤ _ := PMF.bind_apply_mono_on_support _ _ hinner
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) heval_ge

/-- **Concrete refutation of `TCRSignature.scheme` over arbitrary `Within`**: any `Within`
admitting `pairReuseIndexedForger m₀ m₁ replyBound` at `(n, r)` cannot satisfy `Game.SuccWithin`
against `(TCRSignature.scheme S H).indexedEufCmaGame` whenever
`ε n r < keyedHashCollisionProb H n m₀ m₁`. -/
theorem not_succWithin_indexedEufCmaGame_pairReuse
    (S : SignatureScheme) (H : KeyedHashFamily) {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁)
    (replyBound sigBound : ℕ → ℕ)
    {Resource : Type*} {Within : ℕ → Resource → IndexedForger → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} (r : Resource)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen (otsParam H n))).support,
      ∀ msg, msg.length = otsParam H n →
      ∀ ots ∈ (ProbComp.eval (S.sign keys.2 msg)).support, ots.length ≤ sigBound n)
    (hreply : 2 * H.keyLen n + 1 + sigBound n ≤ replyBound n)
    (hA : Within n r (pairReuseIndexedForger m₀ m₁ replyBound))
    (hε : ε n r < keyedHashCollisionProb H n m₀ m₁) :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval ((TCRSignature.scheme S H).indexedEufCmaGame A m))
        Within ε := by
  intro hsec
  have hle := hsec n r (pairReuseIndexedForger m₀ m₁ replyBound) hA
  exact not_lt_of_ge
    ((succProbability_indexedEufCmaGame_pairReuse_ge S H hne replyBound sigBound n hsigBound
      hreply).trans hle) hε

/-- Explicit 1-query stateless forger against `TCRSignature.wordScheme`: queries `m₀` and outputs
the signature replayed on `m₁`. -/
@[expose]
def pairReuseWordForger (m₀ m₁ : List Bool) (replyBound : ℕ → ℕ) : Forger :=
  fun n _ => do
    let sig ← List.take (replyBound n) <$> ProbOracleComp.query ((), m₀)
    return (m₁, sig)

/-- `pairReuseWordForger` makes at most `1` signing-oracle query on every input `(n, pk)`. -/
theorem isQueryBounded_pairReuseWordForger (m₀ m₁ : List Bool) (replyBound : ℕ → ℕ)
    (n : ℕ) (pk : List Bool) :
    (pairReuseWordForger m₀ m₁ replyBound n pk).IsQueryBounded 1 := by
  unfold pairReuseWordForger
  rw [bind_map_left]
  exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `pairReuseWordForger` is uniformly strict oracle PPT whenever `replyBound` is computable in
plain polynomial time on unary `n`. -/
theorem isOraclePPT_pairReuseWordForger (m₀ m₁ : List Bool) {replyBound : ℕ → ℕ}
    (hbound : ComputableInPolyTime replyBound encUnary encUnary) :
    IsOraclePPT (encProd encBits encBits) (pairReuseWordForger m₀ m₁ replyBound) := by
  apply IsOraclePPTOn.isOraclePPT
  let In := ℕ × List Bool
  let encIn : In ↪ List Bool := encProd encUnary encBits
  have hn : ComputableInPolyTime (fun p : In => p.1) encIn encUnary := .fst _ _
  have hquery : IsOraclePPTOn (Operation := Unit) encIn encBits
      (fun p : In => List.take (replyBound p.1) <$> ProbOracleComp.query ((), m₀)) :=
    IsOraclePPTOn.query_take () (.const m₀) (hn.trans hbound)
  have hpost : ComputableInPolyTime (fun q : In × List Bool => (m₁, q.2))
      (encProd encIn encBits) (encProd encBits encBits) := by
    let pm : ComputableInPolyTime (fun _ : In × List Bool => m₁)
        (encProd encIn encBits) encBits := .const m₁
    exact (pm.prod (.snd encIn encBits)).of_enc_eq fun _ => rfl
  exact (hquery.bind_with (second := fun _ sig => pure (m₁, sig))
    (hpost.isOraclePPTOn (Operation := Unit))).congr fun _ _ _ _ => rfl

/-- **Sharpness of TCR in `TCRSignature.wordScheme`**: for **every** signature scheme `S` and
keyed hash `H`, whenever `m₀ ≠ m₁` and `replyBound n` covers `(k, ots)` lengths at `n`,
`pairReuseWordForger m₀ m₁ replyBound` wins `(TCRSignature.wordScheme S H).eufCmaGame` with
probability at least `keyedHashCollisionProb H n m₀ m₁`. -/
theorem succProbability_wordScheme_eufCmaGame_pairReuse_ge
    (S : SignatureScheme) (H : KeyedHashFamily) {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁)
    (replyBound sigBound : ℕ → ℕ) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen (otsParam H n))).support,
      ∀ msg, msg.length = otsParam H n →
      ∀ ots ∈ (ProbComp.eval (S.sign keys.2 msg)).support, ots.length ≤ sigBound n)
    (hreply : 2 * H.keyLen n + 1 + sigBound n ≤ replyBound n) :
    keyedHashCollisionProb H n m₀ m₁ ≤
      Game.succProbability
        (ProbComp.eval
          ((TCRSignature.wordScheme S H).eufCmaGame
            (pairReuseWordForger m₀ m₁ replyBound) n)) := by
  have hmem_not : ([m₀] : List (List Bool)).contains m₁ = false := by
    simp [hne.symm]
  have heval_ge :
      ((BitString.uniformList (H.keyLen n)).bind fun k =>
          PMF.pure (decide (H.eval n k m₀ = H.eval n k m₁))) true ≤
        (ProbComp.eval
          ((TCRSignature.wordScheme S H).eufCmaGame
            (pairReuseWordForger m₀ m₁ replyBound) n)) true := by
    simp only [WordSignatureScheme.eufCmaGame, wordScheme_keyGen, wordScheme_verify, keyGen,
      pairReuseWordForger, bind_map_left, ProbComp.eval_bind, ProbComp.eval_pure,
      OracleComp.interpret_bind, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
      ProbOracleComp.interpret_query, PMF.bind_bind, PMF.pure_bind]
    have hinner : ∀ keys ∈ (ProbComp.eval (S.keyGen (otsParam H n))).support,
        ((BitString.uniformList (H.keyLen n)).bind fun k =>
            PMF.pure (decide (H.eval n k m₀ = H.eval n k m₁))) true ≤
          (ProbComp.eval
            (((wordScheme S H).signingOracle (encProd encUnary encBits (n, keys.2))
              ((), m₀)).run []) |>.bind fun p =>
              PMF.pure (!p.2.contains m₁ &&
                verify S H (encProd encUnary encBits (n, keys.1)) 0 m₁
                  (List.take (replyBound n) p.1))) true := by
      intro keys hkeys
      simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
        SignatureScheme.signingOracleOn, wordScheme_sign, sign, keyDecoder.decode_enc, ↓reduceIte,
        hmem_not, Bool.not_false, Bool.true_and, ProbComp.eval_bind, ProbComp.eval_pure,
        BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind]
      exact pairReuse_hash_bind_le S H m₀ m₁ replyBound sigBound hkeys (hsigBound keys hkeys) hreply
    calc ((BitString.uniformList (H.keyLen n)).bind fun k =>
            PMF.pure (decide (H.eval n k m₀ = H.eval n k m₁))) true
        = ((ProbComp.eval (S.keyGen (otsParam H n))).bind fun _ =>
            (BitString.uniformList (H.keyLen n)).bind fun k =>
              PMF.pure (decide (H.eval n k m₀ = H.eval n k m₁))) true := by
          rw [PMF.bind_const]
      _ ≤ _ := PMF.bind_apply_mono_on_support _ _ hinner
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) heval_ge

/-- **Concrete refutation of `TCRSignature.wordScheme` over arbitrary `Within`**: any `Within`
admitting `pairReuseWordForger m₀ m₁ replyBound` at `(n, r)` cannot satisfy `Game.SuccWithin`
against `(TCRSignature.wordScheme S H).eufCmaGame` whenever
`ε n r < keyedHashCollisionProb H n m₀ m₁`. -/
theorem not_succWithin_wordScheme_eufCmaGame_pairReuse
    (S : SignatureScheme) (H : KeyedHashFamily) {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁)
    (replyBound sigBound : ℕ → ℕ)
    {Resource : Type*} {Within : ℕ → Resource → Forger → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} (r : Resource)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen (otsParam H n))).support,
      ∀ msg, msg.length = otsParam H n →
      ∀ ots ∈ (ProbComp.eval (S.sign keys.2 msg)).support, ots.length ≤ sigBound n)
    (hreply : 2 * H.keyLen n + 1 + sigBound n ≤ replyBound n)
    (hA : Within n r (pairReuseWordForger m₀ m₁ replyBound))
    (hε : ε n r < keyedHashCollisionProb H n m₀ m₁) :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval ((TCRSignature.wordScheme S H).eufCmaGame A m))
        Within ε := by
  intro hsec
  have hle := hsec n r (pairReuseWordForger m₀ m₁ replyBound) hA
  exact not_lt_of_ge
    ((succProbability_wordScheme_eufCmaGame_pairReuse_ge S H hne replyBound sigBound n hsigBound
      hreply).trans hle) hε

/-! ### Fresh per-signature hash key vs fixed hash key in `pk` (`fixedKeyHashSign`) -/

/-- Bundle `targetedPairHash` from `TargetCollisionResistant.Concrete` as a `KeyedHashFamily` with
`keyLen := id` and `digestLen := id`. On `n`-bit inputs `m.length = n`, it is unconditionally TCR
(`≤ 2 / 2 ^ n`) yet CR-broken (`= 1`) via `(k, flipHeadBit k)`. -/
@[expose]
def targetedPairHashFamily : KeyedHashFamily where
  keyLen := id
  digestLen := id
  eval _ k m := targetedPairHash k m
  keyLen_polyTime := ComputableInPolyTime.id'
  digestLen_polyTime := ComputableInPolyTime.id'
  polyTime := by
    let E := encKeyedInput encBits
    have hk := (ComputableInPolyTime.snd encUnary (encProd encBits encBits)).fst'
    have hm := (ComputableInPolyTime.snd encUnary (encProd encBits encBits)).snd'
    have hkLen := hk.trans ComputableInPolyTime.length_bits
    have hmn := ComputableInPolyTime.bitsRowWithInput hkLen (.const 0) hm
    have hflip := computableInPolyTime_flipHeadBit.comp hk
    exact (ComputableInPolyTime.ite' (ComputableInPolyTime.beq hmn hflip) hk hmn).of_enc_eq
      fun _ => rfl
  le_digestLen _ := le_rfl
  length_eq _ k m hk := (length_targetedPairHash k m).trans hk

@[simp]
theorem targetedPairHashFamily_eval (n : ℕ) (k m : List Bool) :
    targetedPairHashFamily.eval n k m = targetedPairHash k m := rfl

/-- Decoder for `(n, (baseKey, hashKey))` keys of `fixedKeyHashSign`. -/
@[expose]
def fixedKeyDecoder : Decoder (encProd encUnary (encProd encBits encBits)) :=
  Decoder.unary.pair (Decoder.bits.pair Decoder.bits)

/-- Key generation for `fixedKeyHashSign S H`, placing the sampled hash key `k` in `pk`. -/
@[expose]
noncomputable def fixedKeyGen (S : SignatureScheme) (H : KeyedHashFamily) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let keys ← S.keyGen (otsParam H n)
  let k ← BitString.sampleList (H.keyLen n)
  return (encProd encUnary (encProd encBits encBits) (n, keys.1, k),
    encProd encUnary (encProd encBits encBits) (n, keys.2, k))

/-- Signing for `fixedKeyHashSign S H`, hashing `msg` with the fixed key `k` from `sk`. -/
@[expose]
noncomputable def fixedKeySign (S : SignatureScheme) (H : KeyedHashFamily)
    (sk msg : List Bool) : ProbComp (List Bool) :=
  let (n, otSk, hashKey) := fixedKeyDecoder.decode sk
  S.sign otSk (otsMsg H n hashKey (H.eval n hashKey msg))

/-- Verification for `fixedKeyHashSign S H`, hashing `msg` with the fixed key `k` from `pk`. -/
@[expose]
def fixedKeyVerify (S : SignatureScheme) (H : KeyedHashFamily)
    (pk msg sig : List Bool) : Bool :=
  let (n, otPk, hashKey) := fixedKeyDecoder.decode pk
  S.verify otPk (otsMsg H n hashKey (H.eval n hashKey msg)) sig

attribute [local fun_prop] computableInPolyTime_otsBudget computableInPolyTime_otsParam
  computableInPolyTime_otsParamInv computableInPolyTime_otsMsg_eval_comp

/-- Naive fixed-hash-key hash-and-sign `WordSignatureScheme` ([BonehShoup2023], Section 13.2.1):
puts a single hash key `k` inside `pk` (rather than sampling a fresh `k` inside `sign`). Even for
`targetedPairHashFamily` (which is TCR on `n`-bit inputs), exposing `k` in `pk` breaks EUF-CMA with
probability `1`. -/
@[expose]
noncomputable def fixedKeyHashSign (S : SignatureScheme) (H : KeyedHashFamily) :
    WordSignatureScheme where
  keyGen := fixedKeyGen S H
  sign := fixedKeySign S H
  verify := fixedKeyVerify S H
  keyGen_ppt := by ppt [fixedKeyGen]
  sign_ppt := by ppt [fixedKeySign]
  verify_polyTime := by polytime [fixedKeyVerify]
  verify_sign n pk sk hkeys msg sig hsig := by
    supp_cases hkeys [fixedKeyGen, BitString.eval_sampleList] with
      ⟨otKeys, hotKeys, k, -, rfl, rfl⟩
    simp only [fixedKeySign, fixedKeyVerify, fixedKeyDecoder.decode_enc] at hsig ⊢
    exact S.verify_sign (otsParam H n) otKeys hotKeys _ (length_otsMsg H n k _) sig hsig

@[simp]
theorem fixedKeyHashSign_keyGen (S : SignatureScheme) (H : KeyedHashFamily) :
    (fixedKeyHashSign S H).keyGen = fixedKeyGen S H := rfl

@[simp]
theorem fixedKeyHashSign_sign (S : SignatureScheme) (H : KeyedHashFamily) (sk msg : List Bool) :
    (fixedKeyHashSign S H).sign sk msg = fixedKeySign S H sk msg := rfl

@[simp]
theorem fixedKeyHashSign_verify (S : SignatureScheme) (H : KeyedHashFamily)
    (pk msg sig : List Bool) :
    (fixedKeyHashSign S H).verify pk msg sig = fixedKeyVerify S H pk msg sig := rfl

/-- Explicit 1-query strict oracle-PPT forger breaking `fixedKeyHashSign S targetedPairHashFamily`:
reads `k` from `pk`, queries `k` (`n` bits), and replays the signature on `flipHeadBit k` (`n`
bits). -/
@[expose]
def fixedKeyTargetedForger (replyBound : ℕ → ℕ) : Forger :=
  fun n pk => do
    let (_, _, hashKey) := fixedKeyDecoder.decode pk
    let kFixed := BitString.listRow n 0 hashKey
    let sig ← List.take (replyBound n) <$> ProbOracleComp.query ((), kFixed)
    return (flipHeadBit kFixed, sig)

/-- `fixedKeyTargetedForger` makes at most `1` signing-oracle query on every `(n, pk)`. -/
theorem isQueryBounded_fixedKeyTargetedForger (replyBound : ℕ → ℕ) (n : ℕ) (pk : List Bool) :
    (fixedKeyTargetedForger replyBound n pk).IsQueryBounded 1 := by
  unfold fixedKeyTargetedForger
  rcases fixedKeyDecoder.decode pk with ⟨_, _, hashKey⟩
  dsimp only
  rw [bind_map_left]
  exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `fixedKeyTargetedForger` is uniformly strict oracle PPT whenever `replyBound` is computable in
plain polynomial time on unary `n`. -/
theorem isOraclePPT_fixedKeyTargetedForger {replyBound : ℕ → ℕ}
    (hbound : ComputableInPolyTime replyBound encUnary encUnary) :
    IsOraclePPT (encProd encBits encBits) (fixedKeyTargetedForger replyBound) := by
  apply IsOraclePPTOn.isOraclePPT
  let In := ℕ × List Bool
  let encIn : In ↪ List Bool := encProd encUnary encBits
  have hn : ComputableInPolyTime (fun p : In => p.1) encIn encUnary := .fst _ _
  have hpk : ComputableInPolyTime (fun p : In => p.2) encIn encBits := .snd _ _
  have hkFixed : ComputableInPolyTime
      (fun p : In => BitString.listRow p.1 0 (fixedKeyDecoder.decode p.2).2.2) encIn encBits :=
    ComputableInPolyTime.bitsRowWithInput hn (.const 0)
      (hpk.trans fixedKeyDecoder.computableInPolyTime).snd'.snd'
  have hquery : IsOraclePPTOn (Operation := Unit) encIn encBits
      (fun p : In => List.take (replyBound p.1) <$>
        ProbOracleComp.query ((), BitString.listRow p.1 0 (fixedKeyDecoder.decode p.2).2.2)) :=
    IsOraclePPTOn.query_take () hkFixed (hn.trans hbound)
  have hpost : ComputableInPolyTime
      (fun q : In × List Bool =>
        (flipHeadBit (BitString.listRow q.1.1 0 (fixedKeyDecoder.decode q.1.2).2.2), q.2))
      (encProd encIn encBits) (encProd encBits encBits) :=
    ((computableInPolyTime_flipHeadBit.comp (hkFixed.comp (.fst _ _))).prod
      (.snd _ _)).of_enc_eq fun _ => rfl
  exact (hquery.bind_with (second := fun p sig =>
      pure (flipHeadBit (BitString.listRow p.1 0 (fixedKeyDecoder.decode p.2).2.2), sig))
    (hpost.isOraclePPTOn (Operation := Unit))).congr fun _ _ _ _ => rfl

/-- `fixedKeyTargetedForger` wins `(fixedKeyHashSign S targetedPairHashFamily).eufCmaGame` with
exact probability `1` at every `n ≥ 1` whenever `replyBound n` covers `S`'s signature lengths. -/
theorem succProbability_fixedKeyHashSign_targetedPairHash_eq_one
    (S : SignatureScheme) (replyBound : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hreply : ∀ keys ∈ (ProbComp.eval (S.keyGen (otsParam targetedPairHashFamily n))).support,
      ∀ msg, msg.length = otsParam targetedPairHashFamily n →
      ∀ ots ∈ (ProbComp.eval (S.sign keys.2 msg)).support, ots.length ≤ replyBound n) :
    Game.succProbability
      (ProbComp.eval
        ((fixedKeyHashSign S targetedPairHashFamily).eufCmaGame
          (fixedKeyTargetedForger replyBound) n)) = 1 := by
  have heval :
      ProbComp.eval
        ((fixedKeyHashSign S targetedPairHashFamily).eufCmaGame
          (fixedKeyTargetedForger replyBound) n) = PMF.pure true := by
    simp only [WordSignatureScheme.eufCmaGame, fixedKeyHashSign_keyGen, fixedKeyHashSign_verify,
      fixedKeyTargetedForger, bind_map_left, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, OracleComp.interpret_bind, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_pure, ProbOracleComp.interpret_query, PMF.bind_bind,
      PMF.pure_bind, fixedKeyGen, fixedKeyVerify]
    trans (ProbComp.eval (S.keyGen (otsParam targetedPairHashFamily n))).bind fun _ => PMF.pure true
    · refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
      trans (BitString.uniformList n).bind fun _ => PMF.pure true
      · refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
        have hkLen : k.length = n := BitString.length_of_mem_support_uniformList hk
        have hkNe : k ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hrow_k : BitString.listRow n 0 k = k := by
          rw [BitString.listRow_zero, BitString.ofFn_ofList hkLen]
        have hkFlipLen : (flipHeadBit k).length = n := by
          cases k with
          | nil => exact absurd rfl hkNe
          | cons _ _ => simpa [flipHeadBit] using hkLen
        have hrow_flip : BitString.listRow n 0 (flipHeadBit k) = flipHeadBit k := by
          rw [BitString.listRow_zero, BitString.ofFn_ofList hkFlipLen]
        have hne_flip : k ≠ flipHeadBit k := (flipHeadBit_ne_self k).symm
        have hhash : targetedPairHash k k = targetedPairHash k (flipHeadBit k) := by
          rw [targetedPairHash, targetedPairHash, hkLen, hrow_k, hrow_flip]
          simp only [beq_false_of_ne hne_flip, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        have hmsgLen :
            (otsMsg targetedPairHashFamily n k (targetedPairHash k k)).length =
              otsParam targetedPairHashFamily n :=
          length_otsMsg targetedPairHashFamily n k _
        simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
          SignatureScheme.signingOracleOn, ↓reduceIte, fixedKeyHashSign_sign, fixedKeySign,
          fixedKeyDecoder.decode_enc, hrow_k, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
          PMF.pure_bind]
        trans (ProbComp.eval (S.sign keys.2
            (otsMsg targetedPairHashFamily n k (targetedPairHash k k)))).bind
            fun _ => PMF.pure true
        · refine PMF.bind_congr_on_support _ _ _ fun ots hots => ?_
          have htake : ots.take (replyBound n) = ots :=
            List.take_of_length_le (hreply keys hkeys _ hmsgLen ots hots)
          have hnot : ([k] : List (List Bool)).contains (flipHeadBit k) = false := by
            simp [hne_flip.symm]
          have hv := S.verify_sign (otsParam targetedPairHashFamily n) keys hkeys _ hmsgLen
            ots hots
          simp only [htake, hnot, Bool.not_false, Bool.true_and, targetedPairHashFamily_eval]
          rw [← hhash, hv]
        · exact PMF.bind_const _ _
      · exact PMF.bind_const _ _
    · exact PMF.bind_const _ _
  simp [Game.succProbability, heval]

/-- **Concrete fixed-key vs fresh-key separation over arbitrary `Within`**: any `Within` admitting
`fixedKeyTargetedForger replyBound` at `(n, r)` (`n ≥ 1`) cannot achieve `ε n r < 1` against
`fixedKeyHashSign S targetedPairHashFamily`. -/
theorem not_succWithin_fixedKeyHashSign_targetedPairHash
    (S : SignatureScheme) (replyBound : ℕ → ℕ)
    {Resource : Type*} {Within : ℕ → Resource → Forger → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} (hn : 1 ≤ n) (r : Resource)
    (hreply : ∀ keys ∈ (ProbComp.eval (S.keyGen (otsParam targetedPairHashFamily n))).support,
      ∀ msg, msg.length = otsParam targetedPairHashFamily n →
      ∀ ots ∈ (ProbComp.eval (S.sign keys.2 msg)).support, ots.length ≤ replyBound n)
    (hA : Within n r (fixedKeyTargetedForger replyBound)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval ((fixedKeyHashSign S targetedPairHashFamily).eufCmaGame A m))
        Within ε := by
  intro hsec
  have hle := hsec n r (fixedKeyTargetedForger replyBound) hA
  rw [succProbability_fixedKeyHashSign_targetedPairHash_eq_one S replyBound hn hreply] at hle
  exact not_lt_of_ge hle hε

end TCRSignature

end Cslib.Crypto
