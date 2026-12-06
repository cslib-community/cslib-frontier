/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrEavesdrop
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete eavesdropping bounds and nonce-reuse breaks for Schnorr

This module provides concrete-security lifts, asymptotic discrete-logarithm recovery, and
ideal-sampling nonce-reuse breaks complementing
`CslibFrontier.Crypto.Computational.SchnorrEavesdrop` ([BonehShoup2023], Theorems 19.1, 19.3, and
19.5):

* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrTranscriptDistGame` and
  `Cslib.Crypto.PrimeOrderGroupFamily.schnorrTranscriptDist_indistinguishableWithin`: concrete
  `2 * Q n / 2 ^ n` HVZK transcript indistinguishability over arbitrary `{Within}`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrEavesdrop_direct_indistinguishableWithin`:
  concrete `(2 * Q n + 1) / 2 ^ n` simulation/key-generation hop from native eavesdropping
  `schnorrEavesdropProbGame` to ideal direct impersonation `schnorrDirectGame` via `A.toDirect k Q`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrDirect_succWithin_of_discreteLog_transfer` and
  `Cslib.Crypto.PrimeOrderGroupFamily.schnorrEavesdrop_succWithin_of_discreteLog_transfer`:
  conditional resource-admission transfers from `Game.SuccWithin (F.discreteLogGame setup)` to
  native direct and eavesdropping games under an explicit premise `hwithin` supplying
  `WithinDL n (mapRes n r)` admission for the constructed rewinding adversary `A.rewind k` or
  `(A.toDirect k Q).rewind k`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorr_isProbEavesdropSecure_of_concreteDL`: asymptotic
  `IsProbEavesdropSecure` recovery corollary of `schnorr_isProbEavesdropSecure_of_discreteLogHard`
  via `Game.SuccWithin.indistinguishable_pure_false` whenever `PolyDL` schedules with negligible
  `εDL` cover all uniform strict-PPT discrete-logarithm adversaries.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNonceReuseKeyGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_schnorrNonceReuseKeyGame_succWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNonceReuseEavesdropGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_schnorrNonceReuseEavesdropGame_succWithin`, and
  `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNonceReuseUniformEavesdropGame`: ideal-sampling
  nonce-reuse key-recovery and eavesdropping attack games (`α, r ← PMF.uniformOfFintype`, sharing
  `schnorrVerifyGame` in the eavesdropping games) giving exact `= 1` success with distinct
  modulo-`q` challenges (`1 - 1 / 2 ^ k n` under uniform `k n`-bit challenges when `2 ^ k n ≤ q`),
  and below-`1` `Game.SuccWithin` refutations requiring `Within` admission of the attack adversary.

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
noncomputable def schnorrTranscriptDistGame (setup : ℕ → PMF F.Desc) (k Q : ℕ → ℕ)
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

/-- **Concrete HVZK multi-transcript indistinguishability:** over arbitrary `{Within}`, no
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
`{Within}`. -/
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

/-- **Conditional resource-admission transfer for direct impersonation from Discrete Log:** given
`Game.SuccWithin (F.discreteLogGame setup) WithinDL εDL` and an explicit premise `hwithin`
supplying `WithinDL n (mapRes n r)` admission for the constructed rewinding adversary `A.rewind k`
under `WithinImp n r A`, every `WithinImp`-admissible direct impersonator succeeds in
`schnorrDirectProbGame` with probability at most
`1 / 2 ^ n + 1 / 2 ^ k n + NNReal.sqrt (εDL n (mapRes n r))` whenever `2 ^ k n ≤ q`. -/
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

/-- **Conditional resource-admission transfer for eavesdropping from Discrete Log:** given
`Game.SuccWithin (F.discreteLogGame setup) WithinDL εDL` and an explicit premise `hwithin`
supplying `WithinDL n (mapRes n r)` admission for the constructed rewinding adversary
`(A.toDirect k Q).rewind k` under `WithinEav n r A`, every `WithinEav`-admissible eavesdropper
observing `Q n` transcripts succeeds in `schnorrEavesdropProbGame` with probability at most
`(2 * Q n + 1) / 2 ^ n + 1 / 2 ^ k n + NNReal.sqrt (εDL n (mapRes n r))` whenever `2 ^ k n ≤ q`
(routing through the ideal direct bound `succProbability_schnorrDirectGame_le_ideal` without a
second native key-generation hop). -/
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
def schnorrNonceReuseKeyRecover :
    ℕ → F.Desc × List Bool × (List Bool × List Bool × List Bool) ×
      (List Bool × List Bool × List Bool) → ProbComp (List Bool)
  | _, (d, _, (_, c₁, z₁), (_, c₂, z₂)) =>
    pure (extractNat (F.order d) (ofBits c₁) (ofBits z₁) (ofBits c₂) (ofBits z₂)).bits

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
/-- Ideal-sampling key-recovery game when an eavesdropper sees two Schnorr conversations generated
with the **same** uniform nonce `r` and ideal uniform secret `α` under arbitrary fixed challenge
words `c₁ n` and `c₂ n`: the adversary wins if its binary guess equals `α` modulo `F.order d`. -/
noncomputable def schnorrNonceReuseKeyGame (setup : ℕ → PMF F.Desc)
    (c₁ c₂ : ℕ → List Bool)
    (A : ℕ → F.Desc × List Bool × (List Bool × List Bool × List Bool) ×
      (List Bool × List Bool × List Bool) → ProbComp (List Bool))
    (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let r ← PMF.uniformOfFintype (ZMod (F.order d))
  let t := F.encode d (r • F.generator d)
  let tr₁ := (t, c₁ n, (r + (ofBits (c₁ n) : ZMod (F.order d)) * α).val.bits)
  let tr₂ := (t, c₂ n, (r + (ofBits (c₂ n) : ZMod (F.order d)) * α).val.bits)
  let guess ← ProbComp.eval (A n (d, F.encode d (α • F.generator d), tr₁, tr₂))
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
    simp only [schnorrNonceReuseKeyGame, schnorrNonceReuseKeyRecover, pmf_norm, ProbComp.eval_pure,
      PMF.pure_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun d hd => ?_).trans (PMF.bind_const _ _)
    have hconst : ∀ α r : ZMod (F.order d),
        decide ((ofBits (extractNat (F.order d) (ofBits (c₁ n))
          (ofBits (r + (ofBits (c₁ n) : ZMod (F.order d)) * α).val.bits)
          (ofBits (c₂ n))
          (ofBits (r + (ofBits (c₂ n) : ZMod (F.order d)) * α).val.bits)).bits :
            ZMod (F.order d)) = α) = true := fun α r => by
      simpa only [ofBits_bits, decide_eq_true_eq] using
        schnorrExtract_eq_secret_of_same_nonce d α r (hc d hd)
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
noncomputable def schnorrNonceReuseEavesdropAdversary : F.SchnorrEavesdropAdversary where
  commit _ := fun (d, _, views) =>
    match views with
    | (_, c₁, z₁) :: (_, c₂, z₂) :: _ =>
      let x := extractNat (F.order d) (ofBits c₁) (ofBits z₁) (ofBits c₂) (ofBits z₂)
      pure (F.encode d (0 • F.generator d), encProd encBits encBits ((F.order d).bits, x.bits))
    | _ => pure ([], [])
  respond _ := fun (st, c) =>
    let q := ofBits (undelimit st)
    let x := ofBits (dropDelimited st)
    pure ((ofBits c * x % q).bits)

private theorem schnorrNonceReuseEavesdropAdversary_accepts (d : F.Desc) (α r : ZMod (F.order d))
    {c₁ c₂ c : List Bool} (hc : (ofBits c₁ : ZMod (F.order d)) ≠ ofBits c₂) :
    let t := F.encode d (r • F.generator d)
    let tr₁ := (t, c₁, (r + (ofBits c₁ : ZMod (F.order d)) * α).val.bits)
    let tr₂ := (t, c₂, (r + (ofBits c₂ : ZMod (F.order d)) * α).val.bits)
    let x := extractNat (F.order d) (ofBits c₁) (ofBits tr₁.2.2) (ofBits c₂) (ofBits tr₂.2.2)
    let st := encProd encBits encBits ((F.order d).bits, x.bits)
    let z := (ofBits c * ofBits (dropDelimited st) % ofBits (undelimit st)).bits
    F.encode d (0 • F.generator d) = F.encode d ((ofBits z : ZMod (F.order d)) • F.generator d -
      (ofBits c : ZMod (F.order d)) • (α • F.generator d)) := by
  intro t tr₁ tr₂ x st z
  have hx : (x : ZMod (F.order d)) = α := schnorrExtract_eq_secret_of_same_nonce d α r hc
  have hz : (ofBits z : ZMod (F.order d)) = (ofBits c : ZMod (F.order d)) * α := by
    simp only [z, st, undelimit_encProd_encBits, dropDelimited_encProd_encBits, ofBits_bits]
    rw [← ZMod.val_natCast (F.order d), Nat.cast_mul, hx, ZMod.natCast_zmod_val]
  rw [hz, mul_smul, sub_self, zero_smul]

variable (F) in
/-- Ideal-sampling Schnorr eavesdropping attack game (`α, r ← PMF.uniformOfFintype`) when the
honest prover reuses one nonce `r` across two overheard transcripts with arbitrary fixed challenge
words `c₁ n` and `c₂ n`, then runs the shared `schnorrVerifyGame` verifier continuation with a
fresh uniform `k n`-bit challenge. -/
noncomputable def schnorrNonceReuseEavesdropGame (setup : ℕ → PMF F.Desc)
    (c₁ c₂ : ℕ → List Bool) (k : ℕ → ℕ) (A : F.SchnorrEavesdropAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let r ← PMF.uniformOfFintype (ZMod (F.order d))
  let t := F.encode d (r • F.generator d)
  let tr₁ := (t, c₁ n, (r + (ofBits (c₁ n) : ZMod (F.order d)) * α).val.bits)
  let tr₂ := (t, c₂ n, (r + (ofBits (c₂ n) : ZMod (F.order d)) * α).val.bits)
  let pk := F.encode d (α • F.generator d)
  F.schnorrVerifyGame d pk (k n) (A.commit n (d, pk, [tr₁, tr₂])) (A.respond n)

private theorem schnorrNonceReuseEavesdropGame_eq_pure_true (setup : ℕ → PMF F.Desc)
    {c₁ c₂ : ℕ → List Bool} (k : ℕ → ℕ) {n : ℕ}
    (hc : ∀ d ∈ (setup n).support,
      (ofBits (c₁ n) : ZMod (F.order d)) ≠ ofBits (c₂ n)) :
    F.schnorrNonceReuseEavesdropGame setup c₁ c₂ k schnorrNonceReuseEavesdropAdversary n =
      PMF.pure true := by
  simp only [schnorrNonceReuseEavesdropGame, schnorrVerifyGame, encodeSchnorrVerify_encode,
    schnorrNonceReuseEavesdropAdversary, pmf_norm, ProbComp.eval_pure, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun d hd => ?_).trans (PMF.bind_const _ _)
  have hconst : ∀ (α r : ZMod (F.order d)) (c : List Bool),
      decide (F.encode d (0 • F.generator d) = F.encode d
        ((ofBits ((ofBits c * ofBits (dropDelimited (encProd encBits encBits ((F.order d).bits,
          (extractNat (F.order d) (ofBits (c₁ n))
            (ofBits (r + (ofBits (c₁ n) : ZMod (F.order d)) * α).val.bits)
            (ofBits (c₂ n))
            (ofBits (r + (ofBits (c₂ n) : ZMod (F.order d)) * α).val.bits)).bits))) %
          ofBits (undelimit (encProd encBits encBits ((F.order d).bits,
            (extractNat (F.order d) (ofBits (c₁ n))
              (ofBits (r + (ofBits (c₁ n) : ZMod (F.order d)) * α).val.bits)
              (ofBits (c₂ n))
              (ofBits (r + (ofBits (c₂ n) : ZMod (F.order d)) * α).val.bits)).bits)))).bits) :
            ZMod (F.order d)) • F.generator d -
          (ofBits c : ZMod (F.order d)) • (α • F.generator d))) = true := fun α r c => by
    simp only [decide_eq_true_eq]
    exact schnorrNonceReuseEavesdropAdversary_accepts d α r (c := c) (hc d hd)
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
/-- Ideal-sampling Schnorr eavesdropping attack game with uniform random `k n`-bit challenges
`c₁, c₂` sharing a single ideal prover nonce `r`. -/
noncomputable def schnorrNonceReuseUniformEavesdropGame (setup : ℕ → PMF F.Desc)
    (k : ℕ → ℕ) (A : F.SchnorrEavesdropAdversary) (n : ℕ) : Game := do
  let c₁ ← BitString.uniformList (k n)
  let c₂ ← BitString.uniformList (k n)
  F.schnorrNonceReuseEavesdropGame setup (fun _ => c₁) (fun _ => c₂) k A n

/-- In the ideal-sampling uniform-challenge nonce-reuse game with `2 ^ k n ≤ F.order d`,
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
    simp only [schnorrNonceReuseUniformEavesdropGame, BitString.uniformList, PMF.map,
      PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine Probability.PMF.bind_apply_le_on_support _ fun c₁ _ => ?_
    have hmono := Probability.PMF.bind_apply_mono_on_support
      (PMF.uniformOfFintype (BitString (k n)))
      (f := fun c₂ => g c₁ c₂)
      (g := fun c₂ => PMF.pure (decide (c₂ ≠ c₁))) false fun c₂ _ => by
        by_cases hc : c₁ = c₂
        · subst hc
          simpa using PMF.coe_le_one (g c₁ c₁) false
        · simp [g, hwin c₁ c₂ hc]
    refine hmono.trans_eq ?_
    have heq : ∀ a : BitString (k n),
        (PMF.pure (decide (a ≠ c₁))) false = if a = c₁ then (1 : ℝ≥0∞) else 0 := by
      intro a
      by_cases ha : a = c₁ <;> simp [ha]
    simp only [PMF.bind_apply, heq, mul_ite, mul_one, mul_zero, tsum_ite_eq,
      PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
  have hfail_nnreal : Game.failProbability (F.schnorrNonceReuseUniformEavesdropGame setup k
      schnorrNonceReuseEavesdropAdversary n) ≤ (1 : ℝ≥0) / 2 ^ k n := by
    rw [Game.failProbability, ← ENNReal.toNNReal_coe ((1 : ℝ≥0) / 2 ^ k n)]
    refine ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_
    simpa [ENNReal.coe_div] using hfail
  have hsum := Game.succProbability_add_failProbability
    (F.schnorrNonceReuseUniformEavesdropGame setup k schnorrNonceReuseEavesdropAdversary n)
  exact tsub_le_iff_right.mpr (hsum.symm.le.trans (add_le_add le_rfl hfail_nnreal))

end Cslib.Crypto.PrimeOrderGroupFamily
