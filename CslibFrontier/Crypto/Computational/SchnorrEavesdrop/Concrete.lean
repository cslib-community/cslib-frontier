/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrEavesdrop
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete eavesdropping bounds and nonce-reuse breaks for Schnorr

Provides concrete-security lifts, asymptotic discrete-logarithm recovery, and native-sampling
nonce-reuse breaks complementing `CslibFrontier.Crypto.Computational.SchnorrEavesdrop`
([BonehShoup2023], Theorems 19.1, 19.3, and 19.5):

* `schnorrDirect_succWithin_of_discreteLog_transfer` and
  `schnorrEavesdrop_succWithin_of_discreteLog_transfer` are conditional algebraic helper steps
  taking caller-supplied `mapRes` and `hwithin` rather than self-contained concrete security
  reductions (`#4088`, `#5285`). Subject to `#5285`, resource predicates `Within` omitting
  finite-control state count, work-tape count, transition-table size, or description-size bounds
  permit per-parameter table-lookup witnesses, so computational instantiations must restrict
  machine/circuit descriptions alongside step budgets.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrTranscriptDistGame`: concrete multi-transcript
  HVZK distinguishability experiment using `schnorrSigKeyGen`, `schnorrRealTranscript`, and
  `schnorrSimulatedTranscript`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNonceReuseKeyRecover`: computable transcript
  extractor recovering `α` modulo `F.order d` via `extractNat`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNonceReuseKeyGame`: native key-generation
  (`schnorrSigKeyGen`) and nonce-generation (`sampleExp`) key-recovery game with shared commitment
  nonce.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNonceReuseEavesdropAdversary`: computable
  eavesdropping adversary exploiting a reused prover commitment nonce.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNonceReuseEavesdropGame`: native `schnorrSigKeyGen` /
  `sampleExp` eavesdropping impersonation game reusing a prover commitment nonce across two fixed
  challenge words `c₁ n` and `c₂ n`, finishing with `schnorrVerifyGame`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNonceReuseUniformEavesdropGame`: native
  `schnorrSigKeyGen` / `sampleExp` nonce-reuse eavesdropping game with uniform random `k n`-bit
  challenges `c₁, c₂`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrTranscriptDist_indistinguishableWithin`: concrete
  `2 * Q n / 2 ^ n` HVZK transcript indistinguishability over arbitrary `Within`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrEavesdrop_direct_indistinguishableWithin`:
  concrete `(2 * Q n + 1) / 2 ^ n` simulation/key-generation hop from native eavesdropping
  `schnorrEavesdropProbGame` to ideal direct impersonation `schnorrDirectGame` via `A.toDirect k Q`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrDirect_succWithin_of_discreteLog_transfer` and
  `Cslib.Crypto.PrimeOrderGroupFamily.schnorrEavesdrop_succWithin_of_discreteLog_transfer`:
  conditional algebraic helper steps lifting `Game.SuccWithin (F.discreteLogGame setup)` to
  native direct and eavesdropping games under caller-supplied `mapRes` and `hwithin`
  (`#4088`, `#5285`).
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorr_isProbEavesdropSecure_of_concreteDL`: asymptotic
  `IsProbEavesdropSecure` recovery corollary of `schnorr_isProbEavesdropSecure_of_discreteLogHard`
  via `Game.SuccWithin.indistinguishable_pure_false` whenever `PolyDL` schedules with negligible
  `εDL` cover all uniform strict-PPT discrete-logarithm adversaries.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_schnorrNonceReuseKeyRecover`,
  `Cslib.Crypto.PrimeOrderGroupFamily.schnorrExtract_eq_secret_of_same_nonce`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_schnorrNonceReuseKeyGame_eq_one`, and
  `Cslib.Crypto.PrimeOrderGroupFamily.not_schnorrNonceReuseKeyGame_succWithin`: uniform
  strict-PPT certificate (`IsPPTOn`), exact probability-`1` recovery with distinct modulo-`q`
  challenges, and below-`1` `Game.SuccWithin` refutations requiring `Within` admission.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_schnorrNonceReuseEavesdropAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_schnorrNonceReuseEavesdropGame_eq_one`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_schnorrNonceReuseEavesdropGame_succWithin`, and
  `PrimeOrderGroupFamily.one_sub_le_succProbability_schnorrNonceReuseUniformEavesdropGame`:
  uniform strict-PPT certificate (`SchnorrEavesdropAdversary.IsPPT`), exact `= 1` eavesdropping
  impersonation, below-`1` `Game.SuccWithin` refutation, and `1 - 1 / 2 ^ k n` uniform-challenge
  lower bound under native `schnorrSigKeyGen` and `sampleExp`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 18.5, 19.1, and 19.5, Theorems 19.1, 19.3, and 19.5.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

variable {F : PrimeOrderGroupFamily}

/-! ### Concrete HVZK transcript simulation and game-hopping bounds -/

variable (F) in
/-- Transcript distinguishability experiment at security parameter `n`: generate `(d, pk, sk)`
using `schnorrSigKeyGen`, sample `Q n` transcripts either from the strict-PPT honest prover
`schnorrRealTranscript` (`sim = false`) or from the strict-PPT HVZK simulator
`schnorrSimulatedTranscript` (`sim = true`), and feed `(d, pk, views)` to distinguisher `D`. -/
@[expose] noncomputable def schnorrTranscriptDistGame (setup : ℕ → PMF F.Desc) (k Q : ℕ → ℕ)
    (sim : Bool)
    (D : ℕ → F.Desc × List Bool × List (List Bool × List Bool × List Bool) → ProbComp Bool)
    (n : ℕ) : Game := do
  let d ← setup n
  let (pk, sk) ← ProbComp.eval (F.schnorrSigKeyGen n d)
  let views ← ProbComp.eval (OracleComp.replicate (Q n) (if sim then
    F.schnorrSimulatedTranscript n d pk (k n)
  else
    F.schnorrRealTranscript n d (ofBits sk : ZMod (F.order d)) (k n)))
  ProbComp.eval (D n (d, pk, views))

/-- **Concrete HVZK multi-transcript indistinguishability:** over arbitrary `Within`, no
distinguisher separates `Q n` strict-PPT honest Schnorr conversations from `Q n` strict-PPT
simulated conversations with advantage exceeding `2 * Q n / 2 ^ n`. -/
theorem schnorrTranscriptDist_indistinguishableWithin {Res : Type*}
    (setup : ℕ → PMF F.Desc) (k Q : ℕ → ℕ)
    (Within : ℕ → Res →
      (ℕ → F.Desc × List Bool × List (List Bool × List Bool × List Bool) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => F.schnorrTranscriptDistGame setup k Q false D n)
      (fun D n => F.schnorrTranscriptDistGame setup k Q true D n)
      Within (fun n _ => 2 * (Q n : ℝ≥0) / 2 ^ n) := by
  intro n _ D _
  simp only [schnorrTranscriptDistGame, Bool.false_eq_true, ↓reduceIte, schnorrSigKeyGen,
    pmf_norm, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  refine Game.advantage_bind_le_nnreal (ProbComp.eval (F.sampleExp n d)) _ _ fun α => ?_
  have hpk : F.smul (d, α, F.encode d (F.generator d)) =
      F.encode d ((α : ZMod (F.order d)) • F.generator d) := F.smul_encode d α _
  have hsk : (ofBits ((α % F.order d).bits) : ZMod (F.order d)) = (α : ZMod (F.order d)) := by
    simp [ofBits_bits]
  rw [hpk, hsk]
  exact Game.advantage_bind_le_of_closeTo
    (F.closeTo_replicate_schnorrRealTranscript_simulated n d (α : ZMod (F.order d)) (k n) (Q n))
    fun views => ProbComp.eval (D n (d, F.encode d ((α : ZMod (F.order d)) • F.generator d), views))

/-- **Concrete eavesdropping-to-direct simulation bound:** in the native key-generation game
`schnorrEavesdropProbGame`, simulating all `Q n` overheard transcripts with `A.toDirect k Q` and
idealizing key generation shifts advantage by at most `(2 * Q n + 1) / 2 ^ n` over arbitrary
`Within`. -/
theorem schnorrEavesdrop_direct_indistinguishableWithin {Res : Type*}
    (setup : ℕ → PMF F.Desc) (k Q : ℕ → ℕ)
    (Within : ℕ → Res → F.SchnorrEavesdropAdversary → Prop) :
    Game.IndistinguishableWithin
      (fun A n => F.schnorrEavesdropProbGame setup k Q A n)
      (fun A n => F.schnorrDirectGame setup k (A.toDirect k Q) n)
      Within (fun n _ => (2 * (Q n : ℝ≥0) + 1) / 2 ^ n) :=
  fun n _ A _ => F.advantage_schnorrEavesdropProbGame_schnorrDirectGame_le setup k Q A n

/-! ### Conditional DL transfers and asymptotic recovery -/

private theorem coe_sqrt_succProbability_le {g : Game} {ε : ℝ≥0}
    (h : Game.succProbability g ≤ ε) :
    √(Game.succProbability g : ℝ) ≤ NNReal.sqrt ε := by
  rw [← Real.coe_sqrt]
  exact NNReal.coe_le_coe.mpr (NNReal.sqrt_le_sqrt.mpr h)

/-- Conditional algebraic helper step lifting `Game.SuccWithin (F.discreteLogGame setup)` to
`F.schnorrDirectProbGame` along a caller-supplied resource map `mapRes` and admissibility
assumption `hwithin` — not a self-contained concrete security reduction and not
[BonehShoup2023], Theorem 19.1 (`#4088`, `#5285`). Under
`hwithin : ∀ n r A, WithinImp n r A → WithinDL n (mapRes n r) (A.rewind k)` and
`2 ^ k n ≤ F.order d`, every `WithinImp`-admissible direct impersonator succeeds in
`schnorrDirectProbGame` with probability at most
`1 / 2 ^ n + 1 / 2 ^ k n + NNReal.sqrt (εDL n (mapRes n r))`. Subject to `#5285`, predicates
`WithinImp` / `WithinDL` that omit finite-control state count, work-tape count, transition-table
size, or description-size bounds permit per-parameter table-lookup witnesses, so computational
instantiations must bound machine/circuit description sizes alongside step budgets. -/
theorem schnorrDirect_succWithin_of_discreteLog_transfer {ImpRes DLRes : Type*}
    (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    {WithinImp : ℕ → ImpRes → F.SchnorrImpersonator → Prop}
    {WithinDL : ℕ → DLRes → (ℕ → F.Desc × List Bool → ProbComp (List Bool)) → Prop}
    {εDL : ℕ → DLRes → ℝ≥0} (mapRes : ℕ → ImpRes → DLRes)
    (hDL : Game.SuccWithin (F.discreteLogGame setup) WithinDL εDL)
    (hwithin : ∀ n r A, WithinImp n r A → WithinDL n (mapRes n r) (A.rewind k))
    (hkq : ∀ n, ∀ d ∈ (setup n).support, 2 ^ k n ≤ F.order d) :
    Game.SuccWithin (fun A n => F.schnorrDirectProbGame setup k A n) WithinImp
      (fun n r => (1 : ℝ≥0) / 2 ^ n + 1 / 2 ^ k n + NNReal.sqrt (εDL n (mapRes n r))) := by
  intro n r A hw
  have hle := F.succProbability_schnorrDirectProbGame_le setup k A n (hkq n)
  have hsqrt := coe_sqrt_succProbability_le (hDL n (mapRes n r) _ (hwithin n r A hw))
  have h1 : (Game.succProbability (F.schnorrDirectProbGame setup k A n) : ℝ) ≤
      1 / 2 ^ n + 1 / 2 ^ k n + NNReal.sqrt (εDL n (mapRes n r)) := by
    linarith
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat]
  exact h1

/-- Conditional algebraic helper step lifting `Game.SuccWithin (F.discreteLogGame setup)` to
`F.schnorrEavesdropProbGame` along a caller-supplied resource map `mapRes` and admissibility
assumption `hwithin` — not a self-contained concrete security reduction and not
[BonehShoup2023], Theorems 19.3 or 19.5 (`#4088`, `#5285`). Under
`hwithin : ∀ n r A, WithinEav n r A → WithinDL n (mapRes n r) ((A.toDirect k Q).rewind k)` and
`2 ^ k n ≤ F.order d`, every `WithinEav`-admissible eavesdropper observing `Q n` transcripts
succeeds in `schnorrEavesdropProbGame` with probability at most
`(2 * Q n + 1) / 2 ^ n + 1 / 2 ^ k n + NNReal.sqrt (εDL n (mapRes n r))` (routing through
`succProbability_schnorrDirectGame_le_ideal` without a second native key-generation hop). Subject
to `#5285`, predicates `WithinEav` / `WithinDL` that omit finite-control state count, work-tape
count, transition-table size, or description-size bounds permit per-parameter table-lookup
witnesses, so computational instantiations must bound machine/circuit description sizes alongside
step budgets. -/
theorem schnorrEavesdrop_succWithin_of_discreteLog_transfer {EavRes DLRes : Type*}
    (setup : ℕ → PMF F.Desc) (k Q : ℕ → ℕ)
    {WithinEav : ℕ → EavRes → F.SchnorrEavesdropAdversary → Prop}
    {WithinDL : ℕ → DLRes → (ℕ → F.Desc × List Bool → ProbComp (List Bool)) → Prop}
    {εDL : ℕ → DLRes → ℝ≥0} (mapRes : ℕ → EavRes → DLRes)
    (hDL : Game.SuccWithin (F.discreteLogGame setup) WithinDL εDL)
    (hwithin : ∀ n r A, WithinEav n r A → WithinDL n (mapRes n r) ((A.toDirect k Q).rewind k))
    (hkq : ∀ n, ∀ d ∈ (setup n).support, 2 ^ k n ≤ F.order d) :
    Game.SuccWithin (fun A n => F.schnorrEavesdropProbGame setup k Q A n) WithinEav
      (fun n r =>
        (2 * (Q n : ℝ≥0) + 1) / 2 ^ n + 1 / 2 ^ k n + NNReal.sqrt (εDL n (mapRes n r))) := by
  intro n r A hw
  have hle := F.succProbability_schnorrEavesdropProbGame_le setup k Q A n (hkq n)
  have hsqrt := coe_sqrt_succProbability_le (hDL n (mapRes n r) _ (hwithin n r A hw))
  have h1 : (Game.succProbability (F.schnorrEavesdropProbGame setup k Q A n) : ℝ) ≤
      (2 * Q n + 1) / 2 ^ n + 1 / 2 ^ k n + NNReal.sqrt (εDL n (mapRes n r)) := by
    linarith
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast,
    NNReal.coe_one, NNReal.coe_pow]
  exact h1

/-- **Concrete-to-asymptotic Schnorr eavesdropping recovery:** corollary of
`schnorr_isProbEavesdropSecure_of_discreteLogHard` (using `isPPT_toDirect` and `isPPTOn_rewind`)
via `Game.SuccWithin.indistinguishable_pure_false`, recovering asymptotic `IsProbEavesdropSecure`
when every `IsPPTOn` DL adversary is covered by a `PolyDL` resource schedule with negligible
`εDL`. -/
theorem schnorr_isProbEavesdropSecure_of_concreteDL {DLRes : Type*}
    {setup : ℕ → PMF F.Desc} (PolyDL : (ℕ → DLRes) → Prop)
    {WithinDL : ℕ → DLRes → (ℕ → F.Desc × List Bool → ProbComp (List Bool)) → Prop}
    {εDL : ℕ → DLRes → ℝ≥0}
    (hDL : Game.SuccWithin (F.discreteLogGame setup) WithinDL εDL)
    (hsched : ∀ B : ℕ → F.Desc × List Bool → ProbComp (List Bool),
      IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
        (fun input => B input.1 input.2) →
      ∃ r : ℕ → DLRes, PolyDL r ∧ ∀ n, WithinDL n (r n) B)
    (hneg : ∀ r : ℕ → DLRes, PolyDL r → Negligible (fun n => εDL n (r n)))
    {k : ℕ → ℕ} (hk : ComputableInPolyTime k encUnary encUnary)
    (hkq : ∀ n, ∀ d ∈ (setup n).support, 2 ^ k n ≤ F.order d)
    (hchallenge : Negligible fun n => 1 / 2 ^ k n) :
    F.IsProbEavesdropSecure setup k := by
  have hDL_asymp : F.DiscreteLog setup := by
    simpa only [DiscreteLog, Game.Indistinguishable, Game.advantage_pure_false] using
      Game.SuccWithin.indistinguishable_pure_false PolyDL hDL hsched hneg
  exact F.schnorr_isProbEavesdropSecure_of_discreteLogHard hDL_asymp hk hkq hchallenge

/-! ### Exact `= 1` nonce-reuse key-recovery and eavesdropping attacks -/

/-- Exact transcript extractor for two conversations sharing commitment nonce `r`: outputs the
binary discrete logarithm extracted via `extractNat`. -/
@[expose] def schnorrNonceReuseKeyRecover :
    ℕ → F.Desc × List Bool × (List Bool × List Bool × List Bool) ×
      (List Bool × List Bool × List Bool) → ProbComp (List Bool)
  | _, (d, _, (_, c₁, z₁), (_, c₂, z₂)) =>
    pure (extractNat (F.order d) (ofBits c₁) (ofBits z₁) (ofBits c₂) (ofBits z₂)).bits

/-- `schnorrNonceReuseKeyRecover` is uniform strict PPT. -/
theorem isPPTOn_schnorrNonceReuseKeyRecover :
    IsPPTOn
      (encProd encUnary (encProd F.encDesc (encProd encBits (encProd encTranscript encTranscript))))
      encBits (fun input => schnorrNonceReuseKeyRecover (F := F) input.1 input.2) := by
  have _ := F.computableInPolyTime_order
  let encIn := encProd encUnary
    (encProd F.encDesc (encProd encBits (encProd encTranscript encTranscript)))
  have hc₁ : ComputableInPolyTime
      (fun p : ℕ × F.Desc × List Bool ×
        (List Bool × List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
          p.2.2.2.1.2.1)
      encIn encBits := by fun_prop
  have hz₁ : ComputableInPolyTime
      (fun p : ℕ × F.Desc × List Bool ×
        (List Bool × List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
          p.2.2.2.1.2.2)
      encIn encBits := by fun_prop
  have hc₂ : ComputableInPolyTime
      (fun p : ℕ × F.Desc × List Bool ×
        (List Bool × List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
          p.2.2.2.2.2.1)
      encIn encBits := by fun_prop
  have hz₂ : ComputableInPolyTime
      (fun p : ℕ × F.Desc × List Bool ×
        (List Bool × List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
          p.2.2.2.2.2.2)
      encIn encBits := by fun_prop
  have hret : ComputableInPolyTime
      (fun p : ℕ × F.Desc × List Bool ×
        (List Bool × List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
          (extractNat (F.order p.2.1) (ofBits p.2.2.2.1.2.1) (ofBits p.2.2.2.1.2.2)
            (ofBits p.2.2.2.2.2.1) (ofBits p.2.2.2.2.2.2)).bits)
      encIn encBits :=
    ComputableInPolyTime.natBits.comp (F.computableInPolyTime_extractNat (by fun_prop)
      (ComputableInPolyTime.bitsToNat.comp hc₁) (ComputableInPolyTime.bitsToNat.comp hz₁)
      (ComputableInPolyTime.bitsToNat.comp hc₂) (ComputableInPolyTime.bitsToNat.comp hz₂))
  exact hret.isPPTOn

/-- Deterministic algebraic extraction identity: from two Schnorr transcripts sharing commitment
exponent `r` and distinct modulo-`q` challenges `c₁ ≠ c₂`, `extractNat` recovers `α` exactly. -/
theorem schnorrExtract_eq_secret_of_same_nonce (d : F.Desc) (α r : ZMod (F.order d))
    {c₁ c₂ : List Bool}
    (hc : (ofBits c₁ : ZMod (F.order d)) ≠ ofBits c₂) :
    let z₁ := (r + (ofBits c₁ : ZMod (F.order d)) * α).val.bits
    let z₂ := (r + (ofBits c₂ : ZMod (F.order d)) * α).val.bits
    ((extractNat (F.order d) (ofBits c₁) (ofBits z₁) (ofBits c₂) (ofBits z₂) : ℕ) :
        ZMod (F.order d)) = α := by
  intro z₁ z₂
  have hc' : ((ofBits c₁ : ℕ) : ZMod (F.order d)) ≠ ((ofBits c₂ : ℕ) : ZMod (F.order d)) := hc
  have := Fact.mk (F.prime_order d)
  rw [extractNat_cast hc']
  simp only [z₁, z₂, ofBits_bits, ZMod.natCast_zmod_val]
  have hsub : (r + (ofBits c₁ : ZMod (F.order d)) * α) -
      (r + (ofBits c₂ : ZMod (F.order d)) * α) =
      ((ofBits c₁ : ZMod (F.order d)) - ofBits c₂) * α := by ring
  rw [hsub]
  exact inv_mul_cancel_left₀ (sub_ne_zero.mpr hc') α

variable (F) in
/-- Key-recovery game using native `F.schnorrSigKeyGen n d` and `F.sampleExp n d` when an
eavesdropper sees two Schnorr conversations generated with the **same** prover nonce `rExp` under
arbitrary fixed challenge words `c₁ n` and `c₂ n`: the adversary wins if its binary guess equals
the secret scalar `ofBits sk` modulo `F.order d`. -/
@[expose] noncomputable def schnorrNonceReuseKeyGame (setup : ℕ → PMF F.Desc)
    (c₁ c₂ : ℕ → List Bool)
    (A : ℕ → F.Desc × List Bool × (List Bool × List Bool × List Bool) ×
      (List Bool × List Bool × List Bool) → ProbComp (List Bool))
    (n : ℕ) : Game := do
  let d ← setup n
  let (pk, sk) ← ProbComp.eval (F.schnorrSigKeyGen n d)
  let rExp ← ProbComp.eval (F.sampleExp n d)
  let α : ZMod (F.order d) := ofBits sk
  let r : ZMod (F.order d) := rExp
  let t := F.smul (d, rExp, F.encode d (F.generator d))
  let tr₁ := (t, c₁ n, (r + (ofBits (c₁ n) : ZMod (F.order d)) * α).val.bits)
  let tr₂ := (t, c₂ n, (r + (ofBits (c₂ n) : ZMod (F.order d)) * α).val.bits)
  let guess ← ProbComp.eval (A n (d, pk, tr₁, tr₂))
  return decide ((ofBits guess : ZMod (F.order d)) = α)

/-- **Exact `= 1` nonce-reuse key recovery:** whenever `c₁ n ≠ c₂ n mod (F.order d)` on the
support of `setup n`, `schnorrNonceReuseKeyRecover` recovers the secret key with probability `1`. -/
theorem succProbability_schnorrNonceReuseKeyGame_eq_one (setup : ℕ → PMF F.Desc)
    {c₁ c₂ : ℕ → List Bool} {n : ℕ}
    (hc : ∀ d ∈ (setup n).support,
      (ofBits (c₁ n) : ZMod (F.order d)) ≠ ofBits (c₂ n)) :
    Game.succProbability (F.schnorrNonceReuseKeyGame setup c₁ c₂ schnorrNonceReuseKeyRecover n) =
      1 := by
  have heval : F.schnorrNonceReuseKeyGame setup c₁ c₂ schnorrNonceReuseKeyRecover n =
      PMF.pure true := by
    simp only [schnorrNonceReuseKeyGame, schnorrNonceReuseKeyRecover, schnorrSigKeyGen, pmf_norm,
      ProbComp.eval_pure, PMF.pure_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun d hd => ?_).trans (PMF.bind_const _ _)
    have hconst : ∀ sk rExp : ℕ,
        decide ((ofBits (extractNat (F.order d) (ofBits (c₁ n))
          (ofBits ((rExp : ZMod (F.order d)) +
            (ofBits (c₁ n) : ZMod (F.order d)) * ofBits ((sk % F.order d).bits)).val.bits)
          (ofBits (c₂ n))
          (ofBits ((rExp : ZMod (F.order d)) +
            (ofBits (c₂ n) : ZMod (F.order d)) * ofBits ((sk % F.order d).bits)).val.bits)).bits :
            ZMod (F.order d)) = ofBits ((sk % F.order d).bits)) = true := fun sk rExp => by
      simpa only [ofBits_bits, decide_eq_true_eq] using
        schnorrExtract_eq_secret_of_same_nonce d (ofBits ((sk % F.order d).bits)) rExp (hc d hd)
    simp only [hconst, PMF.bind_const]
  simp [heval, Game.succProbability]

/-- **Arbitrary-`{Within}` nonce-reuse key-recovery refutation:** concrete security of
`schnorrNonceReuseKeyGame` below `1` fails whenever `Within` admits `schnorrNonceReuseKeyRecover`
and `c₁ n ≠ c₂ n mod (F.order d)` on `setup n`. -/
theorem not_schnorrNonceReuseKeyGame_succWithin {Res : Type*}
    (setup : ℕ → PMF F.Desc) (c₁ c₂ : ℕ → List Bool)
    {Within : ℕ → Res →
      (ℕ → F.Desc × List Bool × (List Bool × List Bool × List Bool) ×
        (List Bool × List Bool × List Bool) → ProbComp (List Bool)) → Prop}
    {ε : ℕ → Res → ℝ≥0} {n : ℕ} {r : Res}
    (hc : ∀ d ∈ (setup n).support,
      (ofBits (c₁ n) : ZMod (F.order d)) ≠ ofBits (c₂ n))
    (hw : Within n r schnorrNonceReuseKeyRecover) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (F.schnorrNonceReuseKeyGame setup c₁ c₂) Within ε := by
  intro hsec
  have hle := hsec n r schnorrNonceReuseKeyRecover hw
  rw [succProbability_schnorrNonceReuseKeyGame_eq_one setup hc] at hle
  exact absurd hle (not_le.mpr hε)

/-- **Eavesdropping adversary exploiting nonce reuse:** extracts `α` from the first two
overheard transcripts `(tr₁, tr₂)` via `extractNat`, encodes `(F.order d, α)` in its state, and
answers every subsequent verifier challenge `c` with `c * α mod (F.order d)` from commitment
`0 • g`. -/
@[expose] def schnorrNonceReuseEavesdropAdversary : F.SchnorrEavesdropAdversary where
  commit _ := fun (d, _, views) =>
    pure <|
      if decide (2 ≤ views.length) then
        let (_, c₁, z₁) := views.getD 0 ([], [], [])
        let (_, c₂, z₂) := views.getD 1 ([], [], [])
        let x := extractNat (F.order d) (ofBits c₁) (ofBits z₁) (ofBits c₂) (ofBits z₂)
        (F.smul (d, 0, F.encode d (F.generator d)),
          encProd encBits encBits ((F.order d).bits, x.bits))
      else
        ([], [])
  respond _ := fun (st, c) =>
    let (qBits, xBits) := (Decoder.bits.pair Decoder.bits).decode st
    pure ((ofBits c * ofBits xBits % ofBits qBits).bits)

private theorem isPPTOn_schnorrNonceReuseEavesdropCommit :
    IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encBits (encList encTranscript))))
      (encProd encBits encBits)
      (fun input => (schnorrNonceReuseEavesdropAdversary (F := F)).commit input.1 input.2) := by
  have _ := F.computableInPolyTime_order
  have _ := F.computableInPolyTime_generator
  have _ := F.computableInPolyTime_smul
  let encCommit := encProd encUnary
    (encProd F.encDesc (encProd encBits (encList encTranscript)))
  have hlen : ComputableInPolyTime
      (fun p : ℕ × F.Desc × List Bool × List (List Bool × List Bool × List Bool) =>
        p.2.2.2.length)
      encCommit encUnary :=
    (ComputableInPolyTime.length_list encTranscript).comp (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun p : ℕ × F.Desc × List Bool × List (List Bool × List Bool × List Bool) =>
        decide (2 ≤ p.2.2.2.length))
      encCommit encBool :=
    ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 2) hlen
  have hcom : ComputableInPolyTime
      (fun p : ℕ × F.Desc × List Bool × List (List Bool × List Bool × List Bool) =>
        F.smul (p.2.1, 0, F.encode p.2.1 (F.generator p.2.1)))
      encCommit encBits := by fun_prop
  have hstPair : ComputableInPolyTime
      (fun p : ℕ × F.Desc × List Bool × List (List Bool × List Bool × List Bool) =>
        ((F.order p.2.1).bits, (extractNat (F.order p.2.1)
          (ofBits (p.2.2.2.getD 0 ([], [], [])).2.1)
          (ofBits (p.2.2.2.getD 0 ([], [], [])).2.2)
          (ofBits (p.2.2.2.getD 1 ([], [], [])).2.1)
          (ofBits (p.2.2.2.getD 1 ([], [], [])).2.2)).bits))
      encCommit (encProd encBits encBits) := by fun_prop
  have hst : ComputableInPolyTime
      (fun p : ℕ × F.Desc × List Bool × List (List Bool × List Bool × List Bool) =>
        encProd encBits encBits ((F.order p.2.1).bits, (extractNat (F.order p.2.1)
          (ofBits (p.2.2.2.getD 0 ([], [], [])).2.1)
          (ofBits (p.2.2.2.getD 0 ([], [], [])).2.2)
          (ofBits (p.2.2.2.getD 1 ([], [], [])).2.1)
          (ofBits (p.2.2.2.getD 1 ([], [], [])).2.2)).bits))
      encCommit encBits :=
    hstPair.encoding_comp
  exact (hcond.ite' (hcom.prod hst) (ComputableInPolyTime.const ([], []))).isPPTOn

private theorem isPPTOn_schnorrNonceReuseEavesdropRespond :
    IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun input =>
        (schnorrNonceReuseEavesdropAdversary (F := F)).respond input.1 input.2) := by
  let encResp := encProd encUnary (encProd encBits encBits)
  have hst : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (Decoder.bits.pair Decoder.bits).decode p.2.1)
      encResp (encProd encBits encBits) := by fun_prop
  have hq : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        ofBits ((Decoder.bits.pair Decoder.bits).decode p.2.1).1)
      encResp encNat :=
    ComputableInPolyTime.bitsToNat.comp hst.fst'
  have hx : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        ofBits ((Decoder.bits.pair Decoder.bits).decode p.2.1).2)
      encResp encNat :=
    ComputableInPolyTime.bitsToNat.comp hst.snd'
  have hc : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => ofBits p.2.2)
      encResp encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hres : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (ofBits p.2.2 * ofBits ((Decoder.bits.pair Decoder.bits).decode p.2.1).2 %
          ofBits ((Decoder.bits.pair Decoder.bits).decode p.2.1).1).bits)
      encResp encBits :=
    ComputableInPolyTime.natBits.comp (.binary_mod' (.binary_mul' hc hx) hq)
  exact hres.isPPTOn

/-- `schnorrNonceReuseEavesdropAdversary` is uniform strict PPT
(`SchnorrEavesdropAdversary.IsPPT`). -/
theorem isPPT_schnorrNonceReuseEavesdropAdversary :
    (schnorrNonceReuseEavesdropAdversary (F := F)).IsPPT :=
  ⟨isPPTOn_schnorrNonceReuseEavesdropCommit, isPPTOn_schnorrNonceReuseEavesdropRespond⟩

private theorem schnorrNonceReuseEavesdropAdversary_accepts (d : F.Desc) (α r : ZMod (F.order d))
    {c₁ c₂ c : List Bool} (hc : (ofBits c₁ : ZMod (F.order d)) ≠ ofBits c₂) :
    let t := F.encode d (r • F.generator d)
    let tr₁ := (t, c₁, (r + (ofBits c₁ : ZMod (F.order d)) * α).val.bits)
    let tr₂ := (t, c₂, (r + (ofBits c₂ : ZMod (F.order d)) * α).val.bits)
    let x := extractNat (F.order d) (ofBits c₁) (ofBits tr₁.2.2) (ofBits c₂) (ofBits tr₂.2.2)
    let z := (ofBits c * x % F.order d).bits
    F.encode d (0 • F.generator d) = F.encode d ((ofBits z : ZMod (F.order d)) • F.generator d -
      (ofBits c : ZMod (F.order d)) • (α • F.generator d)) := by
  intro t tr₁ tr₂ x z
  have hx : (x : ZMod (F.order d)) = α := schnorrExtract_eq_secret_of_same_nonce d α r hc
  have hz : (ofBits z : ZMod (F.order d)) = (ofBits c : ZMod (F.order d)) * α := by
    simp only [z, ofBits_bits]
    rw [← ZMod.val_natCast (F.order d), Nat.cast_mul, hx, ZMod.natCast_zmod_val]
  rw [hz, mul_smul, sub_self, zero_smul]

private theorem schnorrVerifyGame_schnorrNonceReuseEavesdropAdversary
    (d : F.Desc) (α r : ZMod (F.order d)) {c₁ c₂ : List Bool} (m n : ℕ) (pk : List Bool)
    (hc : (ofBits c₁ : ZMod (F.order d)) ≠ ofBits c₂) :
    let t := F.encode d (r • F.generator d)
    let tr₁ := (t, c₁, (r + (ofBits c₁ : ZMod (F.order d)) * α).val.bits)
    let tr₂ := (t, c₂, (r + (ofBits c₂ : ZMod (F.order d)) * α).val.bits)
    F.schnorrVerifyGame d (F.encode d (α • F.generator d)) m
      ((schnorrNonceReuseEavesdropAdversary (F := F)).commit n (d, pk, [tr₁, tr₂]))
      ((schnorrNonceReuseEavesdropAdversary (F := F)).respond n) = PMF.pure true := by
  intro t tr₁ tr₂
  simp only [schnorrVerifyGame, schnorrNonceReuseEavesdropAdversary, List.length_cons,
    List.length_nil, Nat.reduceAdd, Nat.le_refl, decide_true, ↓reduceIte, List.getD_cons_zero,
    List.getD_cons_succ, tr₁, tr₂, Decoder.decode_enc, ofBits_bits, F.smul_encode, Nat.cast_zero,
    encodeSchnorrVerify_encode, pmf_norm, ProbComp.eval_pure, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun c _ =>
    congrArg PMF.pure (decide_eq_true_iff.mpr ?_)).trans (PMF.bind_const _ _)
  simpa only [zero_smul, ofBits_bits] using
    schnorrNonceReuseEavesdropAdversary_accepts d α r (c := c) hc

variable (F) in
/-- Schnorr eavesdropping attack game using native `F.schnorrSigKeyGen n d` and `F.sampleExp n d`
when the honest prover reuses one nonce `rExp` across two overheard transcripts with arbitrary
fixed challenge words `c₁ n` and `c₂ n`, then runs the shared `schnorrVerifyGame` verifier
continuation with a fresh uniform `k n`-bit challenge. -/
@[expose] noncomputable def schnorrNonceReuseEavesdropGame (setup : ℕ → PMF F.Desc)
    (c₁ c₂ : ℕ → List Bool) (k : ℕ → ℕ) (A : F.SchnorrEavesdropAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let (pk, sk) ← ProbComp.eval (F.schnorrSigKeyGen n d)
  let rExp ← ProbComp.eval (F.sampleExp n d)
  let α : ZMod (F.order d) := ofBits sk
  let r : ZMod (F.order d) := rExp
  let t := F.smul (d, rExp, F.encode d (F.generator d))
  let tr₁ := (t, c₁ n, (r + (ofBits (c₁ n) : ZMod (F.order d)) * α).val.bits)
  let tr₂ := (t, c₂ n, (r + (ofBits (c₂ n) : ZMod (F.order d)) * α).val.bits)
  F.schnorrVerifyGame d pk (k n) (A.commit n (d, pk, [tr₁, tr₂])) (A.respond n)

private theorem schnorrNonceReuseEavesdropGame_eq_pure_true (setup : ℕ → PMF F.Desc)
    {c₁ c₂ : ℕ → List Bool} (k : ℕ → ℕ) {n : ℕ}
    (hc : ∀ d ∈ (setup n).support,
      (ofBits (c₁ n) : ZMod (F.order d)) ≠ ofBits (c₂ n)) :
    F.schnorrNonceReuseEavesdropGame setup c₁ c₂ k schnorrNonceReuseEavesdropAdversary n =
      PMF.pure true := by
  simp only [schnorrNonceReuseEavesdropGame, schnorrSigKeyGen, pmf_norm, ProbComp.eval_pure,
    PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun d hd => ?_).trans (PMF.bind_const _ _)
  have hconst : ∀ sk rExp : ℕ,
      F.schnorrVerifyGame d (F.smul (d, sk, F.encode d (F.generator d))) (k n)
        (schnorrNonceReuseEavesdropAdversary.commit n
          (d, F.smul (d, sk, F.encode d (F.generator d)),
            [(F.smul (d, rExp, F.encode d (F.generator d)), c₁ n,
              ((rExp : ZMod (F.order d)) +
                (ofBits (c₁ n) : ZMod (F.order d)) * ofBits ((sk % F.order d).bits)).val.bits),
             (F.smul (d, rExp, F.encode d (F.generator d)), c₂ n,
              ((rExp : ZMod (F.order d)) +
                (ofBits (c₂ n) : ZMod (F.order d)) * ofBits ((sk % F.order d).bits)).val.bits)]))
        (schnorrNonceReuseEavesdropAdversary.respond n) = PMF.pure true := fun sk rExp => by
    rw [F.smul_encode d sk (F.generator d), F.smul_encode d rExp (F.generator d)]
    have hsk : (ofBits ((sk % F.order d).bits) : ZMod (F.order d)) = (sk : ZMod (F.order d)) := by
      simp [ofBits_bits]
    rw [hsk]
    exact schnorrVerifyGame_schnorrNonceReuseEavesdropAdversary d
      (sk : ZMod (F.order d)) (rExp : ZMod (F.order d)) (k n) n _ (hc d hd)
  simp only [hconst, PMF.bind_const]

/-- **Exact `= 1` eavesdropping impersonation from nonce reuse:** whenever `c₁ n ≠ c₂ n mod q` on
`setup n`, `schnorrNonceReuseEavesdropAdversary` passes the verifier with probability `1`. -/
theorem succProbability_schnorrNonceReuseEavesdropGame_eq_one (setup : ℕ → PMF F.Desc)
    {c₁ c₂ : ℕ → List Bool} (k : ℕ → ℕ) {n : ℕ}
    (hc : ∀ d ∈ (setup n).support,
      (ofBits (c₁ n) : ZMod (F.order d)) ≠ ofBits (c₂ n)) :
    Game.succProbability (F.schnorrNonceReuseEavesdropGame setup c₁ c₂ k
      schnorrNonceReuseEavesdropAdversary n) = 1 := by
  simp [schnorrNonceReuseEavesdropGame_eq_pure_true setup k hc, Game.succProbability]

/-- **Arbitrary-`{Within}` nonce-reuse eavesdropping refutation:** concrete security below `1`
fails whenever `Within` admits `schnorrNonceReuseEavesdropAdversary`. -/
theorem not_schnorrNonceReuseEavesdropGame_succWithin {Res : Type*}
    (setup : ℕ → PMF F.Desc) (c₁ c₂ : ℕ → List Bool) (k : ℕ → ℕ)
    {Within : ℕ → Res → F.SchnorrEavesdropAdversary → Prop} {ε : ℕ → Res → ℝ≥0}
    {n : ℕ} {r : Res}
    (hc : ∀ d ∈ (setup n).support,
      (ofBits (c₁ n) : ZMod (F.order d)) ≠ ofBits (c₂ n))
    (hw : Within n r schnorrNonceReuseEavesdropAdversary) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (F.schnorrNonceReuseEavesdropGame setup c₁ c₂ k) Within ε := by
  intro hsec
  have hle := hsec n r schnorrNonceReuseEavesdropAdversary hw
  rw [succProbability_schnorrNonceReuseEavesdropGame_eq_one setup k hc] at hle
  exact absurd hle (not_le.mpr hε)

variable (F) in
/-- Schnorr eavesdropping attack game using native `F.schnorrSigKeyGen n d` and `F.sampleExp n d`
with uniform random `k n`-bit challenges `c₁, c₂` sharing a single prover commitment nonce. -/
@[expose] noncomputable def schnorrNonceReuseUniformEavesdropGame (setup : ℕ → PMF F.Desc)
    (k : ℕ → ℕ) (A : F.SchnorrEavesdropAdversary) (n : ℕ) : Game := do
  let c₁ ← BitString.uniformList (k n)
  let c₂ ← BitString.uniformList (k n)
  F.schnorrNonceReuseEavesdropGame setup (fun _ => c₁) (fun _ => c₂) k A n

/-- In the native uniform-challenge nonce-reuse game with `2 ^ k n ≤ F.order d`,
`schnorrNonceReuseEavesdropAdversary` succeeds with probability at least `1 - 1 / 2 ^ k n`. -/
theorem one_sub_le_succProbability_schnorrNonceReuseUniformEavesdropGame (setup : ℕ → PMF F.Desc)
    (k : ℕ → ℕ) {n : ℕ} (hkq : ∀ d ∈ (setup n).support, 2 ^ k n ≤ F.order d) :
    (1 : ℝ≥0) - 1 / 2 ^ k n ≤
      Game.succProbability (F.schnorrNonceReuseUniformEavesdropGame setup k
        schnorrNonceReuseEavesdropAdversary n) := by
  have hwin (c₁ c₂ : BitString (k n)) (hne : c₁ ≠ c₂) :=
    schnorrNonceReuseEavesdropGame_eq_pure_true setup k
      (c₁ := fun _ => List.ofFn c₁) (c₂ := fun _ => List.ofFn c₂) (n := n)
      fun d hd => (F.challengeEmbedding d (hkq d hd)).injective.ne hne
  let g (c₁ c₂ : BitString (k n)) : Game := F.schnorrNonceReuseEavesdropGame setup
    (fun _ => List.ofFn c₁) (fun _ => List.ofFn c₂) k schnorrNonceReuseEavesdropAdversary n
  have hfail : (F.schnorrNonceReuseUniformEavesdropGame setup k
      schnorrNonceReuseEavesdropAdversary n) false ≤ (2 ^ k n : ℝ≥0∞)⁻¹ := by
    simp only [schnorrNonceReuseUniformEavesdropGame, BitString.uniformList, pmf_norm]
    refine Probability.PMF.bind_apply_le_on_support _ fun c₁ _ => ?_
    calc ((PMF.uniformOfFintype (BitString (k n))).bind fun c₂ => g c₁ c₂) false
      _ ≤ ((PMF.uniformOfFintype (BitString (k n))).bind fun c₂ =>
            PMF.pure (decide (c₁ ≠ c₂))) false := by
          refine Probability.PMF.bind_apply_mono_on_support _ false fun c₂ _ => ?_
          by_cases hc : c₁ = c₂
          · subst hc
            simpa using PMF.coe_le_one (g c₁ c₁) false
          · simp [g, hwin c₁ c₂ hc, hc]
      _ = ((PMF.uniformOfFintype (BitString (k n))).bind fun c₂ =>
            PMF.pure (decide (c₁ = c₂))) true := by
          simp only [PMF.bind_apply]
          refine tsum_congr fun c₂ => ?_
          by_cases hc : c₁ = c₂ <;> simp [hc]
      _ = (2 ^ k n : ℝ≥0∞)⁻¹ := by
          rw [Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hfail_nnreal : Game.failProbability (F.schnorrNonceReuseUniformEavesdropGame setup k
      schnorrNonceReuseEavesdropAdversary n) ≤ (1 : ℝ≥0) / 2 ^ k n := by
    rw [Game.failProbability, ← ENNReal.toNNReal_coe ((1 : ℝ≥0) / 2 ^ k n)]
    refine ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_
    simpa [ENNReal.coe_div] using hfail
  have hsum := Game.succProbability_add_failProbability
    (F.schnorrNonceReuseUniformEavesdropGame setup k schnorrNonceReuseEavesdropAdversary n)
  exact tsub_le_iff_right.mpr (hsum.symm.le.trans (add_le_add le_rfl hfail_nnreal))

end Cslib.Crypto.PrimeOrderGroupFamily
