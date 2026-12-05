/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrLeakedNonce
public import CslibFrontier.Crypto.Game.Concrete
-- Reads unexposed `schnorrLeakedNonceWordAdversary` and `schnorrLeakedNonceWordGame` bodies.
import all CslibFrontier.Crypto.Computational.SchnorrLeakedNonce
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete key-recovery bounds and refutations for Schnorr leaked and related nonces

This module complements `CslibFrontier/Crypto/Computational/SchnorrRelatedNonce.lean` and
`CslibFrontier/Crypto/Computational/SchnorrLeakedNonce.lean` with:

* **Word-level affine related-nonce key-recovery game** (`schnorrRelatedNonceWordGame` and the
  nonce-reuse special case `schnorrNonceReuseWordGame`): two Schnorr signatures are produced under
  the same key from `schnorrSigKeyGen` with related nonces `r₀` and `a * r₀ + b` against a
  stateful `m`-bit random oracle `ROMSignature.oracle (BitString m)`.
* **2-query uniform strict oracle-PPT extractor** (`schnorrRelatedNonceWordAdversary`): queries the
  random oracle on `(msg₀, t₀)` and `(msg₁, t₁)` and runs `schnorrRelatedNonceExtractWord`,
  certified `IsOraclePPTOn` (`isOraclePPTOn_schnorrRelatedNonceWordAdversary`) and `2`-query
  bounded (`isQueryBounded_schnorrRelatedNonceWordAdversary`).
* **Concrete `1 - 2⁻ᵐ` success lower bound**
  (`one_sub_inv_two_pow_le_succProbability_schnorrRelatedNonceWordGame`): whenever
  `2 ^ m ≤ F.order d` and `msg₀ ≠ msg₁`, the two oracle inputs are distinct and the failure event
  `a * c₀ = c₁` has at most one `m`-bit challenge solution `c₁`, giving success probability at
  least `1 - (2 ^ m : ℝ≥0)⁻¹`.
* **Concrete `Game.SuccWithin` refutations** for both leaked-nonce (`1` query) and affine
  related-nonce / nonce-reuse (`2` queries) Schnorr games
  (`not_succWithin_schnorrLeakedNonceWordGame_lt`,
  `not_succWithin_schnorrLeakedNonceWordGame_ppt_lt`,
  `not_succWithin_schnorrRelatedNonceWordGame_lt`,
  `not_succWithin_schnorrRelatedNonceWordGame_ppt_lt`,
  `not_succWithin_schnorrNonceReuseWordGame_lt`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.SchnorrRelatedNonceInput`: word-level input record
  `(desc, chalLen, coeffA, offsetB, msg₀, sig₀, msg₁, sig₁)` with encoding
  `encSchnorrRelatedNonceInput`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrRelatedNonceWordAdversary`: 2-query uniform strict
  oracle-PPT key-recovery adversary.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrRelatedNonceWordGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNonceReuseWordGame`: native word-level related-nonce
  and nonce-reuse ROM key-recovery games.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isQueryBounded_schnorrLeakedNonceWordAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_succWithin_schnorrLeakedNonceWordGame_lt`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_succWithin_schnorrLeakedNonceWordGame_ppt_lt`: 1-query
  bound and concrete key-recovery refutations for `schnorrLeakedNonceWordGame`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isQueryBounded_schnorrRelatedNonceWordAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isOraclePPTOn_schnorrRelatedNonceWordAdversary`,
  `one_sub_inv_two_pow_le_succProbability_schnorrRelatedNonceWordGame`,
  `one_sub_inv_two_pow_le_succProbability_schnorrNonceReuseWordGame`: 2-query PPT certificates and
  `1 - 2⁻ᵐ` lower bounds for general affine related nonces and nonce reuse.
* `Cslib.Crypto.PrimeOrderGroupFamily.not_succWithin_schnorrRelatedNonceWordGame_lt`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_succWithin_schnorrRelatedNonceWordGame_ppt_lt`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_succWithin_schnorrNonceReuseWordGame_lt`: concrete
  `Game.SuccWithin` impossibility refutations for related-nonce and nonce-reuse Schnorr.
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib.Probability Cslib.Crypto.Protocols ROMSignature Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Leaked-nonce query bound and concrete `SuccWithin` refutations -/

section LeakedNonceRefutations

/-- The leaked-nonce adversary `schnorrLeakedNonceWordAdversary` makes at most one external oracle
query on every input. -/
theorem isQueryBounded_schnorrLeakedNonceWordAdversary (F : PrimeOrderGroupFamily)
    (input : F.Desc × ℕ × List Bool × List Bool × List Bool) :
    (F.schnorrLeakedNonceWordAdversary input).IsQueryBounded 1 := by
  unfold schnorrLeakedNonceWordAdversary
  simp only [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

/-- Concrete `Game.SuccWithin` key-recovery refutation for `schnorrLeakedNonceWordGame`: if
`Within n₀ r₀ F.schnorrLeakedNonceWordAdversary`, `2 ^ m n₀ ≤ F.order (d n₀)`, and
`ε n₀ r₀ < 1 - (2 ^ m n₀ : ℝ≥0)⁻¹`, then `Game.SuccWithin` fails. -/
theorem not_succWithin_schnorrLeakedNonceWordGame_lt (F : PrimeOrderGroupFamily)
    {Resource : Type*} (d : ℕ → F.Desc) (m : ℕ → ℕ) (msg : ℕ → List Bool)
    {n₀ : ℕ} {r₀ : Resource}
    {Within : ℕ → Resource → (F.Desc × ℕ × List Bool × List Bool × List Bool →
      WordOracleComp Unit (List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hw : Within n₀ r₀ F.schnorrLeakedNonceWordAdversary)
    (hm : 2 ^ m n₀ ≤ F.order (d n₀))
    (hlt : ε n₀ r₀ < 1 - (2 ^ m n₀ : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (fun A n => F.schnorrLeakedNonceWordGame n (d n) (m n) (msg n) A)
      Within ε := by
  intro hsucc
  exact hlt.not_ge
    ((F.one_sub_inv_two_pow_le_succProbability_schnorrLeakedNonceWordGame
      n₀ (d n₀) hm (msg n₀)).trans
      (hsucc n₀ r₀ F.schnorrLeakedNonceWordAdversary hw))

/-- Instantiation of `not_succWithin_schnorrLeakedNonceWordGame_lt` against uniform strict
oracle-PPT `1`-query adversaries: no error bound strictly below `1 - (2 ^ m n₀ : ℝ≥0)⁻¹` can hold
even for `1`-query PPT key-recovery adversaries when `2 ^ m n₀ ≤ F.order (d n₀)`. -/
theorem not_succWithin_schnorrLeakedNonceWordGame_ppt_lt (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (m : ℕ → ℕ) (msg : ℕ → List Bool) {n₀ q₀ : ℕ}
    (hq : 1 ≤ q₀) (hm : 2 ^ m n₀ ≤ F.order (d n₀))
    {ε : ℕ → ℕ → ℝ≥0} (hlt : ε n₀ q₀ < 1 - (2 ^ m n₀ : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (fun A n => F.schnorrLeakedNonceWordGame n (d n) (m n) (msg n) A)
      (fun _ q A =>
        IsOraclePPTOn
          (encProd F.encDesc (encProd encUnary (encProd encBits (encProd encBits encBits))))
          encBits A ∧ ∀ x, (A x).IsQueryBounded q)
      ε := by
  refine F.not_succWithin_schnorrLeakedNonceWordGame_lt d m msg ?_ hm hlt
  exact ⟨F.isOraclePPTOn_schnorrLeakedNonceWordAdversary,
    fun x => (F.isQueryBounded_schnorrLeakedNonceWordAdversary x).mono hq⟩

end LeakedNonceRefutations

/-! ### General affine related-nonce input record, adversary, and word-level ROM game -/

section RelatedNonceGame

/-- Input passed to `schnorrRelatedNonceWordAdversary`: public group parameters `desc`, random
oracle bit-width `chalLen`, affine nonce relation scalars `(coeffA, offsetB)`, and two
message-signature pairs `(msg₀, sig₀)` and `(msg₁, sig₁)`. -/
structure SchnorrRelatedNonceInput (F : PrimeOrderGroupFamily) where
  /-- Public group description. -/
  desc : F.Desc
  /-- Challenge length `m` in bits. -/
  chalLen : ℕ
  /-- Binary-encoded linear coefficient `a` in `r₁ = a * r₀ + b`. -/
  coeffA : List Bool
  /-- Binary-encoded affine offset `b` in `r₁ = a * r₀ + b`. -/
  offsetB : List Bool
  /-- First signed message word. -/
  msg₀ : List Bool
  /-- First encoded `(commitment, response)` signature word. -/
  sig₀ : List Bool
  /-- Second signed message word. -/
  msg₁ : List Bool
  /-- Second encoded `(commitment, response)` signature word. -/
  sig₁ : List Bool

/-- Canonical framed bit-string encoding for `SchnorrRelatedNonceInput`. -/
enc_structure encSchnorrRelatedNonceInput (F : PrimeOrderGroupFamily) :
    SchnorrRelatedNonceInput F where
  desc : F.encDesc, chalLen : encUnary, coeffA : encBits, offsetB : encBits,
  msg₀ : encBits, sig₀ : encBits, msg₁ : encBits, sig₁ : encBits

/-- 2-query word-level Schnorr affine related-nonce key-recovery adversary: recovers both oracle
challenges via `ProbOracleComp.query` on `(msg₀, t₀)` and `(msg₁, t₁)`, then applies
`schnorrRelatedNonceExtractWord`. -/
noncomputable def schnorrRelatedNonceWordAdversary (F : PrimeOrderGroupFamily)
    (input : SchnorrRelatedNonceInput F) : WordOracleComp Unit (List Bool) := do
  let sigPair₀ := (Decoder.bits.pair Decoder.bits).decode input.sig₀
  let sigPair₁ := (Decoder.bits.pair Decoder.bits).decode input.sig₁
  let ro₀ ← List.take input.chalLen <$>
    ProbOracleComp.query ((), encProd encBits encBits (input.msg₀, sigPair₀.1))
  let ro₁ ← List.take input.chalLen <$>
    ProbOracleComp.query ((), encProd encBits encBits (input.msg₁, sigPair₁.1))
  return F.schnorrRelatedNonceExtractWord
    (input.desc, input.coeffA, input.offsetB, ro₀, sigPair₀.2, ro₁, sigPair₁.2)

/-- `schnorrRelatedNonceWordAdversary` makes at most two external oracle queries on every input. -/
theorem isQueryBounded_schnorrRelatedNonceWordAdversary (F : PrimeOrderGroupFamily)
    (input : SchnorrRelatedNonceInput F) :
    (F.schnorrRelatedNonceWordAdversary input).IsQueryBounded 2 := by
  have hdef : F.schnorrRelatedNonceWordAdversary input =
      (List.take input.chalLen <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((),
          encProd encBits encBits
            (input.msg₀, ((Decoder.bits.pair Decoder.bits).decode input.sig₀).1))) >>=
      fun ro₀ =>
        (fun ro₁ => F.schnorrRelatedNonceExtractWord
          (input.desc, input.coeffA, input.offsetB, ro₀,
            ((Decoder.bits.pair Decoder.bits).decode input.sig₀).2, ro₁,
            ((Decoder.bits.pair Decoder.bits).decode input.sig₁).2)) <$>
          (List.take input.chalLen <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((),
              encProd encBits encBits
                (input.msg₁, ((Decoder.bits.pair Decoder.bits).decode input.sig₁).1))) := rfl
  rw [hdef]
  unfold ProbOracleComp.IsQueryBounded
  refine OracleComp.IsCostBounded.bind (n := 1) (m := 1)
    ((OracleComp.isCostBounded_map_iff _ _ 1).mpr (ProbOracleComp.IsQueryBounded.query _))
    fun _ => ?_
  rw [OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

/-- Efficiency certificate: `schnorrRelatedNonceWordAdversary` is uniform strict oracle PPT with
`chalLen` encoded in unary. -/
theorem isOraclePPTOn_schnorrRelatedNonceWordAdversary (F : PrimeOrderGroupFamily) :
    IsOraclePPTOn (F.encSchnorrRelatedNonceInput) encBits F.schnorrRelatedNonceWordAdversary := by
  let E := F.encSchnorrRelatedNonceInput
  let q₀ (x : SchnorrRelatedNonceInput F) : List Bool :=
    encProd encBits encBits (x.msg₀, ((Decoder.bits.pair Decoder.bits).decode x.sig₀).1)
  let q₁ (x : SchnorrRelatedNonceInput F) : List Bool :=
    encProd encBits encBits (x.msg₁, ((Decoder.bits.pair Decoder.bits).decode x.sig₁).1)
  let qry (k : SchnorrRelatedNonceInput F → List Bool) (x : SchnorrRelatedNonceInput F) :
      WordOracleComp Unit (List Bool) :=
    List.take x.chalLen <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), k x)
  let step (x : SchnorrRelatedNonceInput F) (ro₀ : List Bool) : WordOracleComp Unit (List Bool) :=
    (fun ro₁ => F.schnorrRelatedNonceExtractWord
      (x.desc, x.coeffA, x.offsetB, ro₀, ((Decoder.bits.pair Decoder.bits).decode x.sig₀).2,
        ro₁, ((Decoder.bits.pair Decoder.bits).decode x.sig₁).2)) <$> qry q₁ x
  have hq0 : ComputableInPolyTime q₀ E encBits :=
    ((by fun_prop : ComputableInPolyTime _ E (encProd encBits encBits))).encoding_comp
  have hq1 : ComputableInPolyTime (fun p : SchnorrRelatedNonceInput F × List Bool => q₁ p.1)
      (encProd E encBits) encBits :=
    ((by fun_prop :
      ComputableInPolyTime _ (encProd E encBits) (encProd encBits encBits))).encoding_comp
  have hk0 : IsOraclePPTOn E encBits (qry q₀) := IsOraclePPTOn.query_take () hq0 (by fun_prop)
  have hk1 : IsOraclePPTOn (encProd E encBits) encBits (fun p => qry q₁ p.1) :=
    IsOraclePPTOn.query_take () hq1 (by fun_prop)
  have hstep : IsOraclePPTOn (encProd E encBits) encBits (fun p => step p.1 p.2) :=
    hk1.map_with (F.computableInPolyTime_schnorrRelatedNonceExtractWord.comp (by fun_prop))
  change IsOraclePPTOn E encBits (fun x => qry q₀ x >>= step x)
  exact IsOraclePPTOn.bind_with (second := step) hk0 hstep

/-- Native `WordOracleComp` affine related-nonce key-recovery game: `schnorrSigKeyGen` draws
`(pk, sk)`, `sampleExp` draws `r₀`, `r₁ := a * r₀ + b`, two signatures on `msg₀` and `msg₁` are
computed via `schnorrSignCoins` against an `m`-bit stateful random oracle, and `adversary` queries
the same oracle to recover `sk`. -/
noncomputable def schnorrRelatedNonceWordGame (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (m : ℕ) (a b : ZMod (F.order d)) (msg₀ msg₁ : List Bool)
    (adversary : SchnorrRelatedNonceInput F → WordOracleComp Unit (List Bool)) : Game := do
  let keys ← ProbComp.eval (F.schnorrSigKeyGen n d)
  let r₀ ← ProbComp.eval (F.sampleExp n d)
  let r₀Z : ZMod (F.order d) := r₀
  let r₁Z : ZMod (F.order d) := a * r₀Z + b
  let r₀Bits := F.encScalar d r₀Z
  let r₁Bits := F.encScalar d r₁Z
  let aBits := F.encScalar d a
  let bBits := F.encScalar d b
  let res ← ProbOracleComp.runWith
    (fun (q : Unit × List Bool) (cache : List (List Bool × BitString m)) =>
      (ROMSignature.oracle (BitString m) q.2 cache).map (Prod.map List.ofFn id))
    (do
      let t₀ := F.schnorrCommitBits (d, r₀Bits)
      let ans₀ ← ProbOracleComp.query ((), encProd encBits encBits (msg₀, t₀))
      let sig₀ := encProd encBits encBits
        (F.schnorrSignCoins (d, keys.2, msg₀, r₀Bits, ans₀.take m))
      let t₁ := F.schnorrCommitBits (d, r₁Bits)
      let ans₁ ← ProbOracleComp.query ((), encProd encBits encBits (msg₁, t₁))
      let sig₁ := encProd encBits encBits
        (F.schnorrSignCoins (d, keys.2, msg₁, r₁Bits, ans₁.take m))
      let sk' ← adversary ⟨d, m, aBits, bBits, msg₀, sig₀, msg₁, sig₁⟩
      return decide (sk' = keys.2))
    []
  return res.1

/-- Nonce-reuse special case (`a = 1`, `b = 0`) of `schnorrRelatedNonceWordGame`. -/
noncomputable abbrev schnorrNonceReuseWordGame (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (m : ℕ) (msg₀ msg₁ : List Bool)
    (adversary : SchnorrRelatedNonceInput F → WordOracleComp Unit (List Bool)) : Game :=
  F.schnorrRelatedNonceWordGame n d m 1 0 msg₀ msg₁ adversary

private lemma run_relatedNonceAdversary_eq (F : PrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    (α r₀Z a b : ZMod (F.order d)) {msg₀ msg₁ : List Bool} (hm : msg₀ ≠ msg₁) :
    (ProbOracleComp.runWith
      (fun (q : Unit × List Bool) (cache : List (List Bool × BitString m)) =>
        (ROMSignature.oracle (BitString m) q.2 cache).map (Prod.map List.ofFn id))
      (PFunctor.FreeM.bind
        (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encProd encBits encBits (msg₀, F.schnorrCommitBits (d, F.encScalar d r₀Z))))
        fun ans₀ =>
          PFunctor.FreeM.bind
            (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
              ((), encProd encBits encBits
                (msg₁, F.schnorrCommitBits (d, F.encScalar d (a * r₀Z + b)))))
            fun ans₁ =>
              PFunctor.FreeM.bind
                (F.schnorrRelatedNonceWordAdversary
                  ⟨d, m, F.encScalar d a, F.encScalar d b, msg₀,
                    encProd encBits encBits
                      (F.schnorrSignCoins
                        (d, F.encScalar d α, msg₀, F.encScalar d r₀Z, ans₀.take m)),
                    msg₁,
                    encProd encBits encBits
                      (F.schnorrSignCoins
                        (d, F.encScalar d α, msg₁, F.encScalar d (a * r₀Z + b),
                          ans₁.take m))⟩)
                fun sk' => PFunctor.FreeM.pure (decide (sk' = F.encScalar d α)))
      []).bind (fun res => PMF.pure res.1) =
      (PMF.uniformOfFintype (BitString m)).bind fun c₀ =>
        (PMF.uniformOfFintype (BitString m)).bind fun c₁ =>
          PMF.pure (decide (F.schnorrRelatedNonceExtractWord
            (d, F.encScalar d a, F.encScalar d b, List.ofFn c₀,
              (F.schnorrSignCoins (d, F.encScalar d α, msg₀, F.encScalar d r₀Z,
                List.ofFn c₀)).2, List.ofFn c₁,
              (F.schnorrSignCoins (d, F.encScalar d α, msg₁,
                F.encScalar d (a * r₀Z + b), List.ofFn c₁)).2) =
            F.encScalar d α)) := by
  let q₀ := encProd encBits encBits (msg₀, F.encode d (r₀Z • F.generator d))
  let q₁ := encProd encBits encBits (msg₁, F.encode d ((a * r₀Z + b) • F.generator d))
  have hne_q01 : q₁ ≠ q₀ := fun heq =>
    hm (congrArg Prod.fst (((encProd encBits encBits).apply_eq_iff_eq _ _).mp heq)).symm
  have hor0 : oracle (BitString m) q₀ [] =
      (PMF.uniformOfFintype (BitString m)).bind fun c => PMF.pure (c, [(q₀, c)]) :=
    ROMSignature.run_oracle_of_lookup_eq_none rfl
  have hor1 (c₀ : BitString m) : oracle (BitString m) q₁ [(q₀, c₀)] =
      (PMF.uniformOfFintype (BitString m)).bind fun c =>
        PMF.pure (c, [(q₁, c), (q₀, c₀)]) :=
    ROMSignature.run_oracle_of_lookup_eq_none (by
      change (match decide (q₁ = q₀) with | true => some c₀ | false => none) = none
      simp [hne_q01])
  have horHit0 (c₀ c₁ : BitString m) : oracle (BitString m) q₀ [(q₁, c₁), (q₀, c₀)] =
      PMF.pure (c₀, [(q₁, c₁), (q₀, c₀)]) :=
    ROMSignature.run_oracle_of_lookup_eq_some (by
      change (match decide (q₀ = q₁) with
        | true => some c₁
        | false => match decide (q₀ = q₀) with | true => some c₀ | false => none) = some c₀
      simp [hne_q01.symm])
  have horHit1 (c₀ c₁ : BitString m) : oracle (BitString m) q₁ [(q₁, c₁), (q₀, c₀)] =
      PMF.pure (c₁, [(q₁, c₁), (q₀, c₀)]) :=
    ROMSignature.run_oracle_of_lookup_eq_some (by simp [List.lookup])
  have hq0_eq : encProd encBits encBits (msg₀, F.encode d (r₀Z • F.generator d)) = q₀ := rfl
  have hq1_eq :
      encProd encBits encBits (msg₁, F.encode d ((a * r₀Z + b) • F.generator d)) = q₁ := rfl
  have hpure (x : Bool) (st : List (List Bool × BitString m)) :
      ProbOracleComp.runWith
        (fun (q : Unit × List Bool) (cache : List (List Bool × BitString m)) =>
          (ROMSignature.oracle (BitString m) q.2 cache).map (Prod.map List.ofFn id))
        (PFunctor.FreeM.pure x) st = PMF.pure (x, st) :=
    ProbOracleComp.runWith_pure _ x st
  simp only [schnorrRelatedNonceWordAdversary, ProbOracleComp.runWith_freeMBind,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, hpure, F.schnorrCommitBits_encScalar]
  rw [hq0_eq, hor0]
  simp only [PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun c₀ => ?_)
  simp only [Prod.map, id_eq, List.take_of_length_le (List.length_ofFn (f := c₀)).le,
    F.schnorrSignCoins_encScalar]
  rw [hq1_eq, hor1 c₀]
  simp only [PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun c₁ => ?_)
  simp only [Prod.map, id_eq, List.take_of_length_le (List.length_ofFn (f := c₁)).le,
    Decoder.decode_enc]
  rw [hq0_eq, horHit0 c₀ c₁]
  simp only [PMF.pure_map, PMF.pure_bind, Prod.map, id_eq,
    List.take_of_length_le (List.length_ofFn (f := c₀)).le]
  rw [hq1_eq, horHit1 c₀ c₁]
  simp only [PMF.pure_map, PMF.pure_bind, Prod.map, id_eq,
    List.take_of_length_le (List.length_ofFn (f := c₁)).le]

private lemma ofBits_eq_of_relatedNonce_fail (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (α r₀Z a b : ZMod (F.order d)) (c₀ c₁ : BitString m)
    (hc : F.schnorrRelatedNonceExtractWord
      (d, F.encScalar d a, F.encScalar d b, List.ofFn c₀,
        F.encScalar d (r₀Z + (ofBits (List.ofFn c₀) : ZMod (F.order d)) * α), List.ofFn c₁,
        F.encScalar d (a * r₀Z + b + (ofBits (List.ofFn c₁) : ZMod (F.order d)) * α)) ≠
      F.encScalar d α) :
    (ofBits (List.ofFn c₁) : ZMod (F.order d)) =
      a * (ofBits (List.ofFn c₀) : ZMod (F.order d)) := by
  by_contra hne
  have hneq : a * (ofBits (List.ofFn c₀) : ZMod (F.order d)) ≠
      (ofBits (List.ofFn c₁) : ZMod (F.order d)) := Ne.symm hne
  have hneq' : (ofBits (F.encScalar d a) : ZMod (F.order d)) *
      (ofBits (List.ofFn c₀) : ZMod (F.order d)) ≠
      (ofBits (List.ofFn c₁) : ZMod (F.order d)) := by
    simpa only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits,
      ZMod.natCast_zmod_val] using hneq
  apply hc
  rw [F.schnorrRelatedNonceExtractWord_eq_encScalar d _ _ _ _ _ _ hneq']
  congr 1
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  simp only [SigmaProtocol.relatedNonceExtract, encScalar, Function.Embedding.coeFn_mk,
    encNat_apply, ofBits_bits, ZMod.natCast_zmod_val]
  rw [inv_mul_eq_iff_eq_mul₀ (sub_ne_zero.mpr hneq)]
  ring

private lemma one_sub_inv_two_pow_le_relatedNonceInner (F : PrimeOrderGroupFamily) (d : F.Desc)
    {m : ℕ} (hm : 2 ^ m ≤ F.order d) (α r₀Z a b : ZMod (F.order d)) (c₀ : BitString m) :
    (1 - (2 ^ m : ℝ≥0∞)⁻¹ : ℝ≥0∞) ≤
      ((PMF.uniformOfFintype (BitString m)).bind fun c₁ =>
        PMF.pure (decide (F.schnorrRelatedNonceExtractWord
          (d, F.encScalar d a, F.encScalar d b, List.ofFn c₀,
            F.encScalar d (r₀Z + (ofBits (List.ofFn c₀) : ZMod (F.order d)) * α), List.ofFn c₁,
            F.encScalar d (a * r₀Z + b + (ofBits (List.ofFn c₁) : ZMod (F.order d)) * α)) =
          F.encScalar d α))) true := by
  let fail : BitString m → Bool := fun c₁ =>
    !(decide (F.schnorrRelatedNonceExtractWord
      (d, F.encScalar d a, F.encScalar d b, List.ofFn c₀,
        F.encScalar d (r₀Z + (ofBits (List.ofFn c₀) : ZMod (F.order d)) * α), List.ofFn c₁,
        F.encScalar d (a * r₀Z + b + (ofBits (List.ofFn c₁) : ZMod (F.order d)) * α)) =
      F.encScalar d α))
  have hsub : {c₁ : BitString m | fail c₁ = true}.Subsingleton := by
    intro c₁ hc₁ c₂ hc₂
    have heqZ : (ofBits (List.ofFn c₁) : ZMod (F.order d)) = ofBits (List.ofFn c₂) :=
      (F.ofBits_eq_of_relatedNonce_fail d α r₀Z a b c₀ c₁ (by simpa [fail] using hc₁)).trans
        (F.ofBits_eq_of_relatedNonce_fail d α r₀Z a b c₀ c₂ (by simpa [fail] using hc₂)).symm
    have hlt1 : ofBits (List.ofFn c₁) < F.order d :=
      lt_of_lt_of_le (by simpa only [List.length_ofFn] using ofBits_lt_two_pow (List.ofFn c₁)) hm
    have hlt2 : ofBits (List.ofFn c₂) < F.order d :=
      lt_of_lt_of_le (by simpa only [List.length_ofFn] using ofBits_lt_two_pow (List.ofFn c₂)) hm
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2,
      ofBits_ofFn, ofBits_ofFn] at heqZ
    exact (BitString.equivFin m).injective (Fin.ext heqZ)
  have hfail := PMF.uniformOfFintype_bind_pure_apply_true_le hsub
  simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] at hfail
  let g : Game := (PMF.uniformOfFintype (BitString m)).bind fun c₁ =>
    PMF.pure (decide (F.schnorrRelatedNonceExtractWord
      (d, F.encScalar d a, F.encScalar d b, List.ofFn c₀,
        F.encScalar d (r₀Z + (ofBits (List.ofFn c₀) : ZMod (F.order d)) * α), List.ofFn c₁,
        F.encScalar d (a * r₀Z + b + (ofBits (List.ofFn c₁) : ZMod (F.order d)) * α)) =
      F.encScalar d α))
  have hfalse : g false = ((PMF.uniformOfFintype (BitString m)).bind fun c₁ =>
      PMF.pure (fail c₁)) true := by
    simp only [g, fail, PMF.bind_apply, PMF.pure_apply]
    refine tsum_congr fun c₁ => ?_
    cases decide (F.schnorrRelatedNonceExtractWord
      (d, F.encScalar d a, F.encScalar d b, List.ofFn c₀,
        F.encScalar d (r₀Z + (ofBits (List.ofFn c₀) : ZMod (F.order d)) * α), List.ofFn c₁,
        F.encScalar d (a * r₀Z + b + (ofBits (List.ofFn c₁) : ZMod (F.order d)) * α)) =
      F.encScalar d α) <;> simp
  have hsum : g true + g false = 1 := by
    simpa [tsum_bool, add_comm] using PMF.tsum_coe g
  rw [← hfalse] at hfail
  calc
    (1 - (2 ^ m : ℝ≥0∞)⁻¹ : ℝ≥0∞) ≤ 1 - g false := tsub_le_tsub_left hfail 1
    _ = g true := by rw [← hsum, ENNReal.add_sub_cancel_right (PMF.apply_ne_top _ _)]

/-- Concrete success probability lower bound for `schnorrRelatedNonceWordAdversary` against an
`m`-bit stateful random oracle when `2 ^ m ≤ F.order d` and `msg₀ ≠ msg₁`: because the two
oracle inputs differ, `c₁` is independent of `c₀` and at most one `m`-bit challenge `c₁` satisfies
`a * c₀ = c₁` modulo `F.order d`, yielding success probability at least `1 - (2 ^ m : ℝ≥0)⁻¹`. -/
theorem one_sub_inv_two_pow_le_succProbability_schnorrRelatedNonceWordGame
    (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (a b : ZMod (F.order d)) {msg₀ msg₁ : List Bool} (hmsg : msg₀ ≠ msg₁) :
    1 - (2 ^ m : ℝ≥0)⁻¹ ≤
      Game.succProbability
        (F.schnorrRelatedNonceWordGame n d m a b msg₀ msg₁ F.schnorrRelatedNonceWordAdversary) := by
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
  push_cast
  dsimp only [schnorrRelatedNonceWordGame]
  refine PMF.le_bind_apply_on_support _ fun keys hkeys =>
    PMF.le_bind_apply_on_support _ fun r₀ _ => ?_
  rw [F.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hkeys
  obtain ⟨α, _, rfl⟩ := hkeys
  dsimp only [Bind.bind, Pure.pure]
  rw [F.run_relatedNonceAdversary_eq d m α (r₀ : ZMod (F.order d)) a b hmsg]
  refine PMF.le_bind_apply_on_support _ fun c₀ _ => ?_
  simpa only [F.schnorrSignCoins_encScalar] using
    F.one_sub_inv_two_pow_le_relatedNonceInner d hm α (r₀ : ZMod (F.order d)) a b c₀

/-- Concrete success probability lower bound for `schnorrRelatedNonceWordAdversary` in the
nonce-reuse special case `schnorrNonceReuseWordGame` (`a = 1`, `b = 0`) whenever `2 ^ m ≤ F.order d`
and `msg₀ ≠ msg₁`. -/
theorem one_sub_inv_two_pow_le_succProbability_schnorrNonceReuseWordGame
    (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    {msg₀ msg₁ : List Bool} (hmsg : msg₀ ≠ msg₁) :
    1 - (2 ^ m : ℝ≥0)⁻¹ ≤
      Game.succProbability
        (F.schnorrNonceReuseWordGame n d m msg₀ msg₁ F.schnorrRelatedNonceWordAdversary) :=
  F.one_sub_inv_two_pow_le_succProbability_schnorrRelatedNonceWordGame n d hm 1 0 hmsg

/-- Concrete `Game.SuccWithin` key-recovery refutation for `schnorrRelatedNonceWordGame`: if
`Within n₀ r₀ F.schnorrRelatedNonceWordAdversary`, `2 ^ m n₀ ≤ F.order (d n₀)`,
`msg₀ n₀ ≠ msg₁ n₀`, and `ε n₀ r₀ < 1 - (2 ^ m n₀ : ℝ≥0)⁻¹`, then `Game.SuccWithin` fails. -/
theorem not_succWithin_schnorrRelatedNonceWordGame_lt (F : PrimeOrderGroupFamily)
    {Resource : Type*} (d : ℕ → F.Desc) (m : ℕ → ℕ)
    (a : ∀ n, ZMod (F.order (d n))) (b : ∀ n, ZMod (F.order (d n)))
    (msg₀ msg₁ : ℕ → List Bool) {n₀ : ℕ} {r₀ : Resource}
    {Within : ℕ → Resource → (SchnorrRelatedNonceInput F → WordOracleComp Unit (List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hw : Within n₀ r₀ F.schnorrRelatedNonceWordAdversary)
    (hm : 2 ^ m n₀ ≤ F.order (d n₀)) (hmsg : msg₀ n₀ ≠ msg₁ n₀)
    (hlt : ε n₀ r₀ < 1 - (2 ^ m n₀ : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
      (fun A n => F.schnorrRelatedNonceWordGame n (d n) (m n) (a n) (b n) (msg₀ n) (msg₁ n) A)
      Within ε := by
  intro hsucc
  exact hlt.not_ge
    ((F.one_sub_inv_two_pow_le_succProbability_schnorrRelatedNonceWordGame
      n₀ (d n₀) hm (a n₀) (b n₀) hmsg).trans
      (hsucc n₀ r₀ F.schnorrRelatedNonceWordAdversary hw))

/-- Instantiation of `not_succWithin_schnorrRelatedNonceWordGame_lt` against uniform strict
oracle-PPT `2`-query adversaries: no error bound strictly below `1 - (2 ^ m n₀ : ℝ≥0)⁻¹` can hold
even for `2`-query PPT key-recovery adversaries when `2 ^ m n₀ ≤ F.order (d n₀)` and
`msg₀ n₀ ≠ msg₁ n₀`. -/
theorem not_succWithin_schnorrRelatedNonceWordGame_ppt_lt (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (m : ℕ → ℕ)
    (a : ∀ n, ZMod (F.order (d n))) (b : ∀ n, ZMod (F.order (d n)))
    (msg₀ msg₁ : ℕ → List Bool) {n₀ q₀ : ℕ}
    (hq : 2 ≤ q₀) (hm : 2 ^ m n₀ ≤ F.order (d n₀)) (hmsg : msg₀ n₀ ≠ msg₁ n₀)
    {ε : ℕ → ℕ → ℝ≥0} (hlt : ε n₀ q₀ < 1 - (2 ^ m n₀ : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
      (fun A n => F.schnorrRelatedNonceWordGame n (d n) (m n) (a n) (b n) (msg₀ n) (msg₁ n) A)
      (fun _ q A =>
        IsOraclePPTOn F.encSchnorrRelatedNonceInput encBits A ∧ ∀ x, (A x).IsQueryBounded q)
      ε := by
  refine F.not_succWithin_schnorrRelatedNonceWordGame_lt d m a b msg₀ msg₁ ?_ hm hmsg hlt
  exact ⟨F.isOraclePPTOn_schnorrRelatedNonceWordAdversary,
    fun x => (F.isQueryBounded_schnorrRelatedNonceWordAdversary x).mono hq⟩

/-- Concrete `Game.SuccWithin` key-recovery refutation specialized to nonce reuse
(`schnorrNonceReuseWordGame`): no `Within` predicate satisfied by
`schnorrRelatedNonceWordAdversary` can hold below `1 - (2 ^ m n₀ : ℝ≥0)⁻¹` when
`2 ^ m n₀ ≤ F.order (d n₀)` and `msg₀ n₀ ≠ msg₁ n₀`. -/
theorem not_succWithin_schnorrNonceReuseWordGame_lt (F : PrimeOrderGroupFamily)
    {Resource : Type*} (d : ℕ → F.Desc) (m : ℕ → ℕ) (msg₀ msg₁ : ℕ → List Bool)
    {n₀ : ℕ} {r₀ : Resource}
    {Within : ℕ → Resource → (SchnorrRelatedNonceInput F → WordOracleComp Unit (List Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hw : Within n₀ r₀ F.schnorrRelatedNonceWordAdversary)
    (hm : 2 ^ m n₀ ≤ F.order (d n₀)) (hmsg : msg₀ n₀ ≠ msg₁ n₀)
    (hlt : ε n₀ r₀ < 1 - (2 ^ m n₀ : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
      (fun A n => F.schnorrNonceReuseWordGame n (d n) (m n) (msg₀ n) (msg₁ n) A)
      Within ε :=
  F.not_succWithin_schnorrRelatedNonceWordGame_lt d m (fun _ => 1) (fun _ => 0) msg₀ msg₁ hw hm
    hmsg hlt

end RelatedNonceGame

end Cslib.Crypto.PrimeOrderGroupFamily
