/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWayToSignature
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Concrete security and attacks for one-way functions and Lamport signatures

Packages the Lamport one-time signature reduction and converse OWF-from-signature constructions from
`CslibFrontier/Crypto/Computational/OneWayToSignature.lean` into concrete finite-resource
`Game.SuccWithin` transfers, alongside certified PPT forgery breaks:

* Concrete Lamport security transfers (`lamport_eufOneTime_succWithin_of_reduction_le`,
  `lamport_eufOneTime_succWithin`, `lamport_eufOneTime_succWithin_ppt`,
  `lamport_eufOneTime_succWithin_four_mul`) with explicit `(dyadicSize (2 * n) : ℝ≥0)` loss, and a
  concrete-to-asymptotic corollary (`oneWayOn_oneTimeEUFCMA_lamport_concrete`).
* Concrete seeded-key converse (`seededKeyOWF`, `seededKeyForger`,
  `succProbability_inversionGame_seededKeyOWF_le`, `seededKeyOWF_succWithin_of_oneTimeEUF`,
  `isQueryBounded_limitToOneQuery`, `eufOneTime_succWithin_of_eufCma`), plus asymptotic corollaries
  (`seededKeyOWF_oneWay_of_oneTimeEUFCMA`, `eufCma_exists_oneWay_concrete`).
* Certified `0`-query inversion break `lamportInversionForger` (refuting both `eufOneTimeGame` and
  `eufCmaGame` over arbitrary `{Within}` admitting it when `f` has an efficiently computable
  right inverse on `n`-bit strings) and certified `2`-query key-reuse break `lamportReuseForger`
  (`IsOraclePPT`, `IsQueryBounded 2`) breaking `(lamportScheme f hf).eufCmaGame` with exact
  probability `1` for every `f` whenever `2 ≤ n`.

## Main definitions

* `Cslib.Crypto.seededKeyOWF`: reindexed public-key generation one-way function from any seeded key
  evaluator and polynomial schedule.
* `Cslib.Crypto.seededKeyForger`: `0`-query forger wrapping an OWF inverter against a signature
  scheme.
* `Cslib.Crypto.lamportInversionForger`: `0`-query forger inverting every `0`-bit slot of a Lamport
  public key using a candidate preimage oracle.
* `Cslib.Crypto.lamportReuseForger`: `2`-query uniform strict oracle-PPT key-reuse forger against
  `lamportScheme f hf` for any `f`.

## Main results

* `Cslib.Crypto.lamport_eufOneTime_succWithin`, `Cslib.Crypto.lamport_eufOneTime_succWithin_ppt`,
  `Cslib.Crypto.lamport_eufOneTime_succWithin_four_mul`: concrete Lamport `OneTimeEUFCMA` bounds.
* `Cslib.Crypto.succProbability_inversionGame_seededKeyOWF_le`,
  `Cslib.Crypto.seededKeyOWF_succWithin_of_oneTimeEUF`,
  `Cslib.Crypto.eufOneTime_succWithin_of_eufCma`: concrete converse transfers.
* `Cslib.Crypto.not_eufOneTime_lamport_succWithin_of_inverse`,
  `Cslib.Crypto.not_eufCma_lamport_succWithin`: certified `0`-query and `2`-query refutations over
  arbitrary `{Within}` predicates.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete Lamport one-time security from concrete one-wayness -/

/-- Concrete Lamport reduction with explicit `dyadicSize (2 * n)` multiplicative loss: any
concrete `inversionGameOn f valid` bound `ε` yields concrete `eufOneTimeGame` security for
`lamportScheme f hf` with bound `(dyadicSize (2 * n) : ℝ≥0) * ε n (mapResource n r)`. -/
theorem lamport_eufOneTime_succWithin_of_reduction_le {ResourceOWF ResourceSig : Type}
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {valid : ℕ → List Bool → Bool} (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true)
    {WithinOWF : ℕ → ResourceOWF → Inverter → Prop}
    {WithinSig : ℕ → ResourceSig → Forger → Prop}
    {ε : ℕ → ResourceOWF → ℝ≥0} (mapResource : ℕ → ResourceSig → ResourceOWF)
    (hred : ∀ n r adversary, WithinSig n r adversary →
      WithinOWF n (mapResource n r) (lamportInverter f hf adversary))
    (hsec : Game.SuccWithin (fun inverter k => ProbComp.eval (inversionGameOn f valid inverter k))
      WithinOWF ε) :
    Game.SuccWithin (fun adversary k => ProbComp.eval ((lamportScheme f hf).eufOneTimeGame
        adversary k))
      WithinSig (fun n r => (dyadicSize (2 * n) : ℝ≥0) * ε n (mapResource n r)) := by
  simpa only [add_zero] using
    Game.SuccWithin.of_reduction hsec
      (fun adversary => lamportInverter f hf adversary) mapResource
      (fun n _ => (dyadicSize (2 * n) : ℝ≥0)) (fun _ _ => 0) hred
      fun n _ adversary _ => by
        simpa only [add_zero] using
          succProbability_eufOneTimeGame_lamport_le hf (hvalid n) adversary

/-- General concrete Lamport transfer allowing any target bound `εSig` above
`(dyadicSize (2 * n) : ℝ≥0) * εOWF n (mapResource n r)`. -/
theorem lamport_eufOneTime_succWithin {ResourceOWF ResourceSig : Type}
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {valid : ℕ → List Bool → Bool} (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true)
    {WithinOWF : ℕ → ResourceOWF → Inverter → Prop}
    {WithinSig : ℕ → ResourceSig → Forger → Prop}
    {εOWF : ℕ → ResourceOWF → ℝ≥0} {εSig : ℕ → ResourceSig → ℝ≥0}
    (mapResource : ℕ → ResourceSig → ResourceOWF)
    (hred : ∀ n r adversary, WithinSig n r adversary →
      WithinOWF n (mapResource n r) (lamportInverter f hf adversary))
    (hε : ∀ n r, (dyadicSize (2 * n) : ℝ≥0) * εOWF n (mapResource n r) ≤ εSig n r)
    (hsec : Game.SuccWithin (fun inverter k => ProbComp.eval (inversionGameOn f valid inverter k))
      WithinOWF εOWF) :
    Game.SuccWithin (fun adversary k => ProbComp.eval ((lamportScheme f hf).eufOneTimeGame
        adversary k)) WithinSig εSig :=
  (lamport_eufOneTime_succWithin_of_reduction_le hf hvalid mapResource hred hsec).mono hε

/-- Uniform strict-PPT concrete Lamport security transfer. -/
theorem lamport_eufOneTime_succWithin_ppt {Resource : Type}
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {valid : ℕ → List Bool → Bool} (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true)
    {ε : ℕ → Resource → ℝ≥0}
    (hsec : Game.SuccWithin (fun inverter k => ProbComp.eval (inversionGameOn f valid inverter k))
      (fun _ _ (inverter : Inverter) => IsPPT encBits inverter) ε) :
    Game.SuccWithin (fun adversary k => ProbComp.eval ((lamportScheme f hf).eufOneTimeGame
        adversary k))
      (fun _ _ (adversary : Forger) => IsOraclePPT (encProd encBits encBits) adversary)
      (fun n r => (dyadicSize (2 * n) : ℝ≥0) * ε n r) :=
  lamport_eufOneTime_succWithin_of_reduction_le hf hvalid (fun _ r => r)
    (fun _ _ _ hA => isPPT_lamportInverter hf hA) hsec

/-- Linearly simplified concrete Lamport transfer replacing `dyadicSize (2 * n)` with the explicit
cap `4 * n + 2` (`dyadicSize_le`). -/
theorem lamport_eufOneTime_succWithin_four_mul {ResourceOWF ResourceSig : Type}
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {valid : ℕ → List Bool → Bool} (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true)
    {WithinOWF : ℕ → ResourceOWF → Inverter → Prop}
    {WithinSig : ℕ → ResourceSig → Forger → Prop}
    {ε : ℕ → ResourceOWF → ℝ≥0} (mapResource : ℕ → ResourceSig → ResourceOWF)
    (hred : ∀ n r adversary, WithinSig n r adversary →
      WithinOWF n (mapResource n r) (lamportInverter f hf adversary))
    (hsec : Game.SuccWithin (fun inverter k => ProbComp.eval (inversionGameOn f valid inverter k))
      WithinOWF ε) :
    Game.SuccWithin (fun adversary k => ProbComp.eval ((lamportScheme f hf).eufOneTimeGame
        adversary k))
      WithinSig (fun n r => (4 * (n : ℝ≥0) + 2) * ε n (mapResource n r)) := by
  refine lamport_eufOneTime_succWithin hf hvalid mapResource hred (fun n _ => ?_) hsec
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  have hle : dyadicSize (2 * n) ≤ 4 * n + 2 := (dyadicSize_le (2 * n)).trans (by lia)
  exact_mod_cast hle

/-- Asymptotic `OneWayOn.oneTimeEUFCMA_lamport` recovered from singleton concrete
`Game.SuccWithin` transfers. -/
theorem oneWayOn_oneTimeEUFCMA_lamport_concrete {f : List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} (hf : OneWayOn f valid)
    (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true) :
    (lamportScheme f hf.polyTime).OneTimeEUFCMA := by
  refine SignatureScheme.OneTimeEUFCMA.of_negligible fun adversary hadversary => ?_
  have hsucc : Game.SuccWithin
      (fun adv k => ProbComp.eval ((lamportScheme f hf.polyTime).eufOneTimeGame adv k))
      (fun _ target adv => adv = target)
      (fun n target => (dyadicSize (2 * n) : ℝ≥0) *
        Game.succProbability (ProbComp.eval
          (inversionGameOn f valid (lamportInverter f hf.polyTime target) n))) :=
    lamport_eufOneTime_succWithin_of_reduction_le hf.polyTime hvalid
      (WithinOWF := fun _ (target inv : Inverter) => inv = target)
      (WithinSig := fun _ (target adv : Forger) => adv = target)
      (ε := fun n (target : Inverter) =>
        Game.succProbability (ProbComp.eval (inversionGameOn f valid target n)))
      (fun _ target => lamportInverter f hf.polyTime target)
      (fun _ _ _ h => by subst h; rfl) (fun _ _ _ h => by subst h; exact le_rfl)
  have hscaled : Negligible (fun n => (dyadicSize (2 * n) : ℝ≥0) *
      Game.succProbability (ProbComp.eval
        (inversionGameOn f valid (lamportInverter f hf.polyTime adversary) n))) :=
    (hf.negligible _ (isPPT_lamportInverter hf.polyTime hadversary)).polynomiallyBounded_mul
      (dyadicSize_polynomiallyBounded.comp (PolynomiallyBounded.const 2 |>.mul .id))
  exact negligible_of_le hscaled fun n => hsucc n adversary adversary rfl

/-! ### Concrete seeded-key converse (`OneTimeEUFCMA` and `EUFCMA` to `OneWay`) -/

/-- One-way function constructed from a deterministic seeded key evaluator `evaluate` and
reindexing schedule `schedule`: it maps a seed to `(n, pk)` where `n = parameter schedule
seed.length` and `pk = (evaluate n seed).1`. -/
def seededKeyOWF (evaluate : ℕ → List Bool → List Bool × List Bool) (schedule : ℕ → ℕ)
    (seed : List Bool) : List Bool :=
  let n := GeneratorReindex.parameter schedule seed.length
  encProd encUnary encBits (n, (evaluate n seed).1)

/-- `seededKeyOWF` is computable in plain polynomial time whenever `evaluate` and `schedule` are. -/
theorem computableInPolyTime_seededKeyOWF
    {evaluate : ℕ → List Bool → List Bool × List Bool}
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => evaluate p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    {schedule : ℕ → ℕ} (hsched : ComputableInPolyTime schedule encUnary encUnary) :
    ComputableInPolyTime (seededKeyOWF evaluate schedule) encBits encBits := by
  have hparam : ComputableInPolyTime
      (fun seed : List Bool => GeneratorReindex.parameter schedule seed.length)
      encBits encUnary :=
    GeneratorReindex.isPolyTime_parameter hsched
      (ComputableInPolyTime.length_bits.comp ComputableInPolyTime.id')
  have hpair : ComputableInPolyTime (fun seed : List Bool => (evaluate
      (GeneratorReindex.parameter schedule seed.length) seed).1) encBits encBits :=
    (heval.comp (hparam.prod ComputableInPolyTime.id')).fst'
  exact (hparam.prod hpair).of_enc_eq fun _ => rfl

/-- Closed probabilistic core of the `0`-query converse forger: sample a candidate input length
below `dyadicSize (schedule (n + 1))`, invoke the OWF inverter on `(n, pk)`, and sign the all-zero
`n`-bit message using the recovered secret key `(evaluate n cand).2`. -/
noncomputable def seededKeyForgerBody (S : SignatureScheme)
    (evaluate : ℕ → List Bool → List Bool × List Bool) (schedule : ℕ → ℕ)
    (adversary : Inverter) (n : ℕ) (pk : List Bool) : ProbComp (List Bool × List Bool) := do
  let size ← ProbComp.sampleDyadicIndex (schedule (n + 1))
  let cand ← adversary size (encProd encUnary encBits (n, pk))
  let msg := List.replicate n false
  let sig ← S.sign (evaluate n cand).2 msg
  return (msg, sig)

/-- `0`-query forger lifting `seededKeyForgerBody` into `Forger`. -/
noncomputable def seededKeyForger (S : SignatureScheme)
    (evaluate : ℕ → List Bool → List Bool × List Bool) (schedule : ℕ → ℕ)
    (adversary : Inverter) : Forger :=
  fun n pk => ProbOracleComp.sample (seededKeyForgerBody S evaluate schedule adversary n pk)

/-- `seededKeyForger` issues `0` external signing queries. -/
theorem isQueryBounded_seededKeyForger (S : SignatureScheme)
    (evaluate : ℕ → List Bool → List Bool × List Bool) (schedule : ℕ → ℕ)
    (adversary : Inverter) (n : ℕ) (pk : List Bool) :
    (seededKeyForger S evaluate schedule adversary n pk).IsQueryBounded 0 :=
  ProbOracleComp.IsQueryBounded.sample _

/-- `seededKeyForger` is uniformly strict oracle-PPT whenever `evaluate`, `schedule`, and
`adversary` are efficient. -/
theorem isOraclePPT_seededKeyForger (S : SignatureScheme)
    {evaluate : ℕ → List Bool → List Bool × List Bool}
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => evaluate p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    {schedule : ℕ → ℕ} (hsched : ComputableInPolyTime schedule encUnary encUnary)
    {adversary : Inverter} (hadversary : IsPPT encBits adversary) :
    IsOraclePPT (encProd encBits encBits) (seededKeyForger S evaluate schedule adversary) := by
  have hbody : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p : ℕ × List Bool => seededKeyForgerBody S evaluate schedule adversary p.1 p.2) := by
    unfold seededKeyForgerBody
    have hidx : IsPPTOn (encProd encUnary encBits) encUnary
        (fun p : ℕ × List Bool => ProbComp.sampleDyadicIndex (schedule (p.1 + 1))) :=
      isPPTOn_sampleDyadicIndex (by fun_prop)
    have hprep_cand : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × ℕ => (q.2, encProd encUnary encBits (q.1.1, q.1.2)))
        (encProd (encProd encUnary encBits) encUnary) (encProd encUnary encBits) :=
      (ComputableInPolyTime.snd _ _).prod
        (ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.fst _ _) fun _ => rfl)
    have hcand : IsPPTOn (encProd (encProd encUnary encBits) encUnary) encBits
        (fun q : (ℕ × List Bool) × ℕ =>
          adversary q.2 (encProd encUnary encBits (q.1.1, q.1.2))) :=
      hadversary.on.preprocess hprep_cand
    have hkeyseed : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × ℕ) × List Bool => (r.1.1.1, r.2))
        (encProd (encProd (encProd encUnary encBits) encUnary) encBits)
        (encProd encUnary encBits) := by fun_prop
    have hsign : IsPPTOn (encProd (encProd (encProd encUnary encBits) encUnary) encBits) encBits
        (fun r : ((ℕ × List Bool) × ℕ) × List Bool =>
          S.sign (evaluate r.1.1.1 r.2).2 (List.replicate r.1.1.1 false)) :=
      S.isPPTOn_sign_comp (heval.comp hkeyseed).snd' (by fun_prop)
    have hmsg : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × ℕ) × List Bool) × List Bool =>
          (List.replicate p.1.1.1.1 false, p.2))
        (encProd (encProd (encProd (encProd encUnary encBits) encUnary) encBits) encBits)
        (encProd encBits encBits) := by fun_prop
    exact hidx.bind_with (hcand.bind_with (hsign.bind_with hmsg.isPPTOn))
  exact hbody.isOraclePPTOn.isOraclePPT

private theorem seededKeyForger_sign_hit_one (S : SignatureScheme)
    (evaluate : ℕ → List Bool → List Bool × List Bool) (schedule : ℕ → ℕ)
    (hsupp : ∀ m seed, evaluate m seed ∈ (ProbComp.eval (S.keyGen m)).support)
    {n : ℕ} {keys : List Bool × List Bool} {cand : List Bool}
    (hhit : seededKeyOWF evaluate schedule cand = encProd encUnary encBits (n, keys.1)) :
    (∑' sig : List Bool, (ProbComp.eval (S.sign (evaluate n cand).2
        (List.replicate n false))) sig *
      (if true = (((List.replicate n false).length == n) &&
          !([] : List (List Bool)).contains (List.replicate n false) &&
            S.verify keys.1 (List.replicate n false) sig) then (1 : ℝ≥0∞) else 0)) = 1 := by
  have hpair : (evaluate n cand).1 = keys.1 := by
    have hinj := (encProd encUnary encBits).injective hhit
    have hn : GeneratorReindex.parameter schedule cand.length = n := (Prod.ext_iff.mp hinj).1
    have hv := (Prod.ext_iff.mp hinj).2
    simpa [seededKeyOWF, hn] using hv
  have hver : ∀ sig ∈ (ProbComp.eval (S.sign (evaluate n cand).2
      (List.replicate n false))).support,
      S.verify keys.1 (List.replicate n false) sig = true := fun sig hsig => by
    rw [← hpair]
    exact S.verify_sign n (evaluate n cand) (hsupp n cand) (List.replicate n false)
      (List.length_replicate) sig hsig
  have heq : (∑' sig, (ProbComp.eval (S.sign (evaluate n cand).2
      (List.replicate n false))) sig *
      (if true = (((List.replicate n false).length == n) &&
          !([] : List (List Bool)).contains (List.replicate n false) &&
            S.verify keys.1 (List.replicate n false) sig) then (1 : ℝ≥0∞) else 0)) =
      ∑' sig, (ProbComp.eval (S.sign (evaluate n cand).2 (List.replicate n false))) sig := by
    refine tsum_congr fun sig => ?_
    by_cases hmem : sig ∈ (ProbComp.eval (S.sign (evaluate n cand).2
        (List.replicate n false))).support
    · simp [hver sig hmem]
    · rw [PMF.mem_support_iff, not_not] at hmem
      simp [hmem]
  rw [heq, PMF.tsum_coe]

private theorem seededKeyForger_cond_le (S : SignatureScheme)
    (evaluate : ℕ → List Bool → List Bool × List Bool) (schedule : ℕ → ℕ)
    (hsupp : ∀ m seed, evaluate m seed ∈ (ProbComp.eval (S.keyGen m)).support)
    (adversary : Inverter) {size n : ℕ} (hlt : size < dyadicSize (schedule (n + 1)))
    (keys : List Bool × List Bool) :
    (dyadicSize (schedule (n + 1)) : ℝ≥0∞)⁻¹ *
        ((ProbComp.eval (adversary size (encProd encUnary encBits (n, keys.1)))).bind
          fun cand => PMF.pure (decide (seededKeyOWF evaluate schedule cand =
            encProd encUnary encBits (n, keys.1)))) true ≤
      ((ProbComp.eval (seededKeyForgerBody S evaluate schedule adversary n keys.1)).bind
        fun out => PMF.pure ((out.1.length == n) &&
          !([] : List (List Bool)).contains out.1 &&
            S.verify keys.1 out.1 out.2)) true := by
  simp only [seededKeyForgerBody, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_sampleDyadicIndex, pmf_norm, Function.comp_def]
  conv_rhs => rw [PMF.bind_apply, tsum_fintype]
  simp_rw [PMF.uniformOfFintype_apply, Fintype.card_fin]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ ⟨size, hlt⟩))
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  simp only [PMF.bind_apply, PMF.pure_apply]
  apply tsum_le_tsum
  intro cand
  dsimp only
  by_cases hhit : seededKeyOWF evaluate schedule cand = encProd encUnary encBits (n, keys.1)
  · simp only [hhit, decide_true, ↓reduceIte, mul_one]
    have hsum :
        (∑' a : List Bool,
          (ProbComp.eval (S.sign (evaluate n cand).2 (List.replicate n false))) a *
            @ite ℝ≥0∞ (true = (((List.replicate n false).length == n) &&
              !([] : List (List Bool)).contains (List.replicate n false) &&
                S.verify keys.1 (List.replicate n false) a)) (Classical.propDecidable _) 1 0) =
          1 := by
      convert seededKeyForger_sign_hit_one S evaluate schedule hsupp hhit
    rw [hsum, mul_one]
  · simp only [decide_eq_false hhit, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_le]

/-- Concrete converse probability bound for `seededKeyOWF`: at every input size `size ≥ schedule 0`,
`seededKeyForger` wins `S.eufOneTimeGame` at `n = parameter schedule size` with loss at most
`dyadicSize (schedule (n + 1))`. -/
theorem succProbability_inversionGame_seededKeyOWF_le (S : SignatureScheme)
    (evaluate : ℕ → List Bool → List Bool × List Bool) (schedule bound : ℕ → ℕ)
    (hge : ∀ m, m + 1 ≤ schedule m) (hbound : ∀ m, bound m ≤ schedule m)
    (hsupp : ∀ m seed, evaluate m seed ∈ (ProbComp.eval (S.keyGen m)).support)
    (hlaw : ∀ m len, bound m ≤ len →
      ProbComp.eval (S.keyGen m) = (BitString.uniformList len).map (evaluate m))
    (adversary : Inverter) {size : ℕ} (hsize : schedule 0 ≤ size) :
    Game.succProbability (ProbComp.eval (inversionGame (seededKeyOWF evaluate schedule)
        adversary size)) ≤
      (dyadicSize (schedule (GeneratorReindex.parameter schedule size + 1)) : ℝ≥0) *
        Game.succProbability (ProbComp.eval (S.eufOneTimeGame
          (seededKeyForger S evaluate schedule adversary)
          (GeneratorReindex.parameter schedule size))) := by
  set n := GeneratorReindex.parameter schedule size
  have hfits : schedule n ≤ size := GeneratorReindex.parameter_fits hsize
  have hlt : size < dyadicSize (schedule (n + 1)) :=
    (GeneratorReindex.lt_length_succ_parameter hge size).trans (lt_dyadicSize _)
  have hkeyLaw : ProbComp.eval (S.keyGen n) = (BitString.uniformList size).map (evaluate n) :=
    hlaw n size ((hbound n).trans hfits)
  have hinv_eq : ProbComp.eval (inversionGame (seededKeyOWF evaluate schedule) adversary size) =
      (ProbComp.eval (S.keyGen n)).bind fun keys =>
        (ProbComp.eval (adversary size (encProd encUnary encBits (n, keys.1)))).bind fun cand =>
          PMF.pure (decide (seededKeyOWF evaluate schedule cand =
            encProd encUnary encBits (n, keys.1))) := by
    simp only [inversionGame, inversionExperiment, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure]
    rw [hkeyLaw, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_
    have hlen : seed.length = size := BitString.length_of_mem_support_uniformList hseed
    have hseed_owf : seededKeyOWF evaluate schedule seed =
        encProd encUnary encBits (n, (evaluate n seed).1) := by
      simp [seededKeyOWF, hlen, n]
    rw [hseed_owf]
    congr 1
    funext cand
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq]
    exact ⟨decide_eq_true, of_decide_eq_true⟩
  have hforger_ge :
      (dyadicSize (schedule (n + 1)) : ℝ≥0∞)⁻¹ *
          ProbComp.eval (inversionGame (seededKeyOWF evaluate schedule) adversary size) true ≤
        ProbComp.eval (S.eufOneTimeGame
          (seededKeyForger S evaluate schedule adversary) n) true := by
    rw [hinv_eq]
    simp only [SignatureScheme.eufOneTimeGame, seededKeyForger, interp_norm,
      ProbComp.eval_bind, ProbComp.eval_pure]
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun keys => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    simpa only [ProbComp.eval_map, PMF.bind_map, Function.comp_def] using
      seededKeyForger_cond_le S evaluate schedule hsupp adversary hlt keys
  have hpos : (dyadicSize (schedule (n + 1)) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (dyadicSize_pos _).ne'
  have htop : (dyadicSize (schedule (n + 1)) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmul := mul_le_mul_of_nonneg_left hforger_ge
    (zero_le : 0 ≤ (dyadicSize (schedule (n + 1)) : ℝ≥0∞))
  rw [← mul_assoc, ENNReal.mul_inv_cancel hpos htop, one_mul] at hmul
  simpa only [Game.succProbability, ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast] using
    ENNReal.toNNReal_mono (ENNReal.mul_ne_top htop (PMF.apply_ne_top _ _)) hmul

/-- Concrete converse transfer from `OneTimeEUFCMA` (`Game.SuccWithin` on `eufOneTimeGame`) to
concrete one-wayness of `seededKeyOWF` across all input lengths. -/
theorem seededKeyOWF_succWithin_of_oneTimeEUF {ResourceOWF ResourceSig : Type}
    (S : SignatureScheme) (evaluate : ℕ → List Bool → List Bool × List Bool)
    (schedule bound : ℕ → ℕ)
    (hge : ∀ m, m + 1 ≤ schedule m) (hbound : ∀ m, bound m ≤ schedule m)
    (hsupp : ∀ m seed, evaluate m seed ∈ (ProbComp.eval (S.keyGen m)).support)
    (hlaw : ∀ m len, bound m ≤ len →
      ProbComp.eval (S.keyGen m) = (BitString.uniformList len).map (evaluate m))
    {WithinOWF : ℕ → ResourceOWF → Inverter → Prop}
    {WithinSig : ℕ → ResourceSig → Forger → Prop}
    {εSig : ℕ → ResourceSig → ℝ≥0} (mapResource : ℕ → ResourceOWF → ResourceSig)
    (hred : ∀ size r adversary, WithinOWF size r adversary →
      WithinSig (GeneratorReindex.parameter schedule size) (mapResource size r)
        (seededKeyForger S evaluate schedule adversary))
    (hsec : Game.SuccWithin (fun forger k => ProbComp.eval (S.eufOneTimeGame forger k))
      WithinSig εSig) :
    Game.SuccWithin (fun adversary size =>
        ProbComp.eval (inversionGame (seededKeyOWF evaluate schedule) adversary size))
      WithinOWF (fun size r =>
        if size < schedule 0 then 1
        else (dyadicSize (schedule (GeneratorReindex.parameter schedule size + 1)) : ℝ≥0) *
          εSig (GeneratorReindex.parameter schedule size) (mapResource size r)) := by
  intro size r adversary hW
  by_cases hlt : size < schedule 0
  · simpa only [hlt, ↓reduceIte] using Game.succProbability_le_one _
  · have hsize : schedule 0 ≤ size := Nat.le_of_not_lt hlt
    simp only [hlt, ↓reduceIte]
    refine (succProbability_inversionGame_seededKeyOWF_le S evaluate schedule bound hge hbound
      hsupp hlaw adversary hsize).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    exact hsec (GeneratorReindex.parameter schedule size) (mapResource size r)
      (seededKeyForger S evaluate schedule adversary) (hred size r adversary hW)

private theorem limitToOneQuery_cost_le
    (adm : ℕ → List Bool → Bool) (bound : ℕ → ℕ → ℕ) (n : ℕ) (pk : List Bool) :
    ∀ {α : Type} (prog : ProbOracleComp (fun _ : Unit × List Bool => List Bool) α) (b : Bool),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (SignatureScheme.oneTimeFilterHandler adm bound (n, pk))) prog).run b)
        (if b then 0 else 1) := by
  intro α prog
  induction prog using OracleComp.induction with
  | pure a =>
    intro b
    simp only [OracleComp.interpret_pure, StateT.run_pure]
    exact (OracleComp.IsCostBounded.pure (a, b) 0).mono (by cases b <;> simp)
  | query_bind q cont ih =>
    intro b
    change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
      ((OracleComp.interpret
        (m := StateT Bool (ProbOracleComp (fun _ : Unit × List Bool => List Bool)))
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (SignatureScheme.oneTimeFilterHandler adm bound (n, pk)))
        (OracleComp.query q >>= cont)).run b) (if b then 0 else 1)
    rcases q with k | ⟨⟨⟩, req⟩
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        StateT.run_lift, bind_assoc, pure_bind]
      simpa only [zero_add] using
        (ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin k)).bind fun x => ih x b
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      dsimp only [OracleComp.sumHandler, SignatureScheme.oneTimeFilterHandler, StateT.run]
      cases b
      · by_cases hadm : adm n req = true
        · simp only [Bool.false_eq_true, ↓reduceIte, hadm, ← bind_pure_comp, bind_assoc,
            pure_bind]
          have hq := (ProbOracleComp.IsQueryBounded.query ((), req)).bind fun r =>
            ih (List.take (bound n req.length) r) true
          simp only [↓reduceIte, add_zero] at hq
          exact hq
        · simp only [Bool.false_eq_true, ↓reduceIte, hadm, pure_bind]
          exact ih [] false
      · simp only [↓reduceIte, pure_bind]
        exact ih [] true

/-- `limitToOneQuery` guarantees at most `1` external signing query regardless of how many queries
the underlying adversary attempts. -/
theorem isQueryBounded_limitToOneQuery (adm : ℕ → List Bool → Bool) (bound : ℕ → ℕ → ℕ)
    (adversary : Forger) (n : ℕ) (pk : List Bool) :
    (SignatureScheme.limitToOneQuery adm bound adversary n pk).IsQueryBounded 1 := by
  rw [SignatureScheme.limitToOneQuery, ← bind_pure_comp]
  simpa only [Bool.false_eq_true, ↓reduceIte, add_zero] using
    (limitToOneQuery_cost_le adm bound n pk (adversary n pk) false).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0

/-- Zero-loss concrete `EUFCMA → OneTimeEUFCMA` transfer via `SignatureScheme.limitToOneQuery`
(`CslibFrontier/Crypto/Computational/Signature.lean`). -/
theorem eufOneTime_succWithin_of_eufCma {ResourceCma ResourceOne : Type} (S : SignatureScheme)
    (bound : ℕ → ℕ → ℕ)
    (hbound : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ bound n msg.length)
    {WithinCma : ℕ → ResourceCma → Forger → Prop}
    {WithinOne : ℕ → ResourceOne → Forger → Prop}
    {ε : ℕ → ResourceCma → ℝ≥0} (mapResource : ℕ → ResourceOne → ResourceCma)
    (hred : ∀ n r adversary, WithinOne n r adversary →
      WithinCma n (mapResource n r)
        (SignatureScheme.limitToOneQuery (fun m msg => msg.length == m) bound adversary))
    (hsec : Game.SuccWithin (fun forger k => ProbComp.eval (S.eufCmaGame forger k)) WithinCma ε) :
    Game.SuccWithin (fun forger k => ProbComp.eval (S.eufOneTimeGame forger k))
      WithinOne (fun n r => ε n (mapResource n r)) := by
  simpa only [one_mul, add_zero] using
    Game.SuccWithin.of_reduction hsec
      (SignatureScheme.limitToOneQuery (fun m msg => msg.length == m) bound) mapResource
      (fun _ _ => 1) (fun _ _ => 0) hred fun n _ adversary _ => by
        simp only [one_mul, add_zero]
        refine le_of_eq (congrArg Game.succProbability ?_)
        simp only [SignatureScheme.eufOneTimeGame, SignatureScheme.eufCmaGame,
          ProbComp.eval_bind, ProbComp.eval_pure]
        refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
        have hrun := SignatureScheme.run_limitToOneQuery_eq_oneTimeSigningOracleOn
          (fun m msg => msg.length == m) S.sign bound n keys.1 keys.2 (hbound n keys hkeys)
          (adversary n keys.1)
        dsimp only [SignatureScheme.limitToOneQuery]
        have h1 : S.oneTimeSigningOracle n keys.2 =
            SignatureScheme.oneTimeSigningOracleOn (fun msg => msg.length == n) S.sign keys.2 := by
          funext q; rfl
        have h2 : S.signingOracle n keys.2 =
            SignatureScheme.signingOracleOn (fun msg => msg.length == n) S.sign keys.2 := by
          funext q; rfl
        rw [OracleComp.interpret_map, StateT.run_map, h1, h2]
        exact congrArg (fun p : PMF ((List Bool × List Bool) × List (List Bool)) =>
          p.bind fun out => PMF.pure (decide (out.1.1.length = n) &&
            !out.2.contains out.1.1 && S.verify keys.1 out.1.1 out.1.2)) hrun.symm

/-- Asymptotic `OneTimeEUFCMA → OneWay` converse recovered from
`seededKeyOWF_succWithin_of_oneTimeEUF`. -/
theorem seededKeyOWF_oneWay_of_oneTimeEUFCMA {S : SignatureScheme} (hS : S.OneTimeEUFCMA) :
    ∃ f, OneWay f := by
  obtain ⟨c, d, evaluate, heval, hsupp, hlaw⟩ := S.keyGen_ppt.exists_total_seeded_evaluator
  let schedule (n : ℕ) : ℕ := c * (n + 1) ^ d + n + 1
  have hsched : ComputableInPolyTime schedule encUnary encUnary := by
    dsimp only [schedule]; fun_prop
  have hge : ∀ m, m + 1 ≤ schedule m := fun m => by dsimp [schedule]; lia
  have hbound : ∀ m, c * ((encUnary m).length + 1) ^ d ≤ schedule m := fun m => by
    simp only [encUnary_apply, List.length_replicate, schedule]; lia
  refine ⟨seededKeyOWF evaluate schedule,
    OneWay.of_inversion_negligible (computableInPolyTime_seededKeyOWF heval hsched) ?_⟩
  intro adversary hadversary
  have hforger : IsOraclePPT (encProd encBits encBits)
      (seededKeyForger S evaluate schedule adversary) :=
    isOraclePPT_seededKeyForger S heval hsched hadversary
  have hsucc := seededKeyOWF_succWithin_of_oneTimeEUF S evaluate schedule
    (fun m => c * ((encUnary m).length + 1) ^ d) hge hbound
    (fun m seed => hsupp m seed) (fun m len hlen => hlaw m len hlen)
    (WithinOWF := fun _ target inv => inv = target)
    (WithinSig := fun _ target forger => forger = target)
    (fun _ target => seededKeyForger S evaluate schedule target)
    (fun _ _ _ h => by subst h; rfl) (fun _ _ _ h => by subst h; exact le_rfl)
  have hscaled : Negligible (fun n => (dyadicSize (schedule (n + 1)) : ℝ≥0) *
      Game.succProbability (ProbComp.eval
        (S.eufOneTimeGame (seededKeyForger S evaluate schedule adversary) n))) :=
    (hS.negligible _ hforger).polynomiallyBounded_mul
      (dyadicSize_polynomiallyBounded.comp
        (hsched.polynomiallyBounded.comp (PolynomiallyBounded.id.add (.const 1))))
  have hdecay := hscaled.comp_of_polynomial_bound (GeneratorReindex.parameter_tendsto schedule)
    (hsched.polynomiallyBounded.comp (PolynomiallyBounded.id.add (.const 1)))
    (Filter.Eventually.of_forall fun size =>
      (GeneratorReindex.lt_length_succ_parameter hge size).le)
  refine negligible_of_eventually_le hdecay ?_
  filter_upwards [Filter.eventually_ge_atTop (schedule 0)] with size hsize
  have hlt : ¬ size < schedule 0 := Nat.not_lt.mpr hsize
  simpa only [hlt, ↓reduceIte] using hsucc size adversary adversary rfl

/-- Asymptotic `EUFCMA → OneWay` converse via `eufOneTime_succWithin_of_eufCma`. -/
theorem eufCma_exists_oneWay_concrete {S : SignatureScheme} (hS : S.EUFCMA) :
    ∃ f, OneWay f := by
  obtain ⟨bound, hbound_poly, hbound⟩ := S.exists_sign_length_bound
  have hOne : S.OneTimeEUFCMA := by
    refine SignatureScheme.OneTimeEUFCMA.of_negligible fun adversary hadversary => ?_
    have hsucc := eufOneTime_succWithin_of_eufCma S bound hbound
      (WithinCma := fun _ target adv => adv = target)
      (WithinOne := fun _ target adv => adv = target)
      (fun _ target => SignatureScheme.limitToOneQuery (fun m msg => msg.length == m) bound target)
      (fun _ _ _ h => by subst h; rfl) (fun _ _ _ h => by subst h; exact le_rfl)
    have hcma : Negligible (fun n => Game.succProbability (ProbComp.eval
        (S.eufCmaGame (SignatureScheme.limitToOneQuery
          (fun m msg => msg.length == m) bound adversary) n))) :=
      hS.negligible _ (SignatureScheme.isOraclePPT_limitToOneQuery (by fun_prop)
        hbound_poly hadversary)
    exact negligible_of_le hcma fun n => hsucc n adversary adversary rfl
  exact seededKeyOWF_oneWay_of_oneTimeEUFCMA hOne

/-! ### Certified PPT `0`-query inversion and `2`-query Lamport reuse attacks -/

private theorem frames_encList_bits (l : List (List Bool)) :
    frames (encList encBits l) = l := by
  rw [frames_encList]
  exact List.map_id l

private theorem length_encList_bits_eq (l : List (List Bool)) {n m : ℕ}
    (hl : l.length = m) (hw : ∀ w ∈ l, w.length = n) :
    (encList encBits l).length = m * (2 * n + 1) := by
  have hsum : (l.map fun a => (encBits a).length).sum = m * n := by
    have hmap : l.map (fun a => (encBits a).length) = List.replicate m n := by
      apply List.ext_getElem (by simp [hl])
      intro i hi _
      have hi' : i < l.length := by simpa using hi
      simp [hw l[i] (List.getElem_mem hi')]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [Cslib.Encoding.length_encList, hsum, hl]
  ring

private theorem lamportSign_replicate_eq {n : ℕ} (skWords : List (List Bool))
    (hskLen : skWords.length = 2 * n) (b : Bool) :
    lamportSign (encList encBits skWords) (List.replicate n b) =
      pure (encList encBits ((List.range n).map fun i => skWords.getD (2 * i + b.toNat) [])) := by
  simp only [lamportSign, frames_encList_bits, hskLen, List.length_replicate,
    beq_self_eq_true, ↓reduceIte]
  congr 2
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  simp [hi]

private theorem lamportVerify_inversionForger {f inv : List Bool → List Bool} {n : ℕ}
    (skWords : List (List Bool)) (hskLen : skWords.length = 2 * n)
    (hskElem : ∀ w ∈ skWords, w.length = n)
    (hpre : ∀ w : List Bool, w.length = n → (inv (f w)).length = n ∧ f (inv (f w)) = f w) :
    lamportVerify f (encList encBits (skWords.map f)) (List.replicate n false)
      (encList encBits ((List.range n).map fun i =>
        inv ((skWords.map f).getD (2 * i) []))) = true := by
  simp only [lamportVerify, frames_encList_bits, List.length_map, List.length_replicate,
    List.length_range, hskLen, beq_self_eq_true, Bool.true_and, List.all_eq_true, List.mem_range,
    Bool.and_eq_true, beq_iff_eq]
  intro i hi
  have h2i : 2 * i < skWords.length := by omega
  have hmsg : (List.replicate n false).getD i false = false := by
    rw [List.getD_eq_getElem _ _ (by simp [hi])]
    simp
  have hw_len : skWords[2 * i].length = n := hskElem skWords[2 * i] (List.getElem_mem h2i)
  have hget : (skWords.map f).getD (2 * i) [] = f skWords[2 * i] := by
    rw [List.getD_eq_getElem _ _ (by simpa using h2i), List.getElem_map]
  have hi_range : i < (List.range n).length := by simpa using hi
  rw [List.getD_eq_getElem _ _ (by simpa using hi_range), List.getElem_map, List.getElem_range,
    hmsg, Bool.toNat_false, add_zero, hget]
  exact hpre skWords[2 * i] hw_len

/-- `0`-query Lamport forger taking an inversion heuristic `inv`: it signs `List.replicate n false`
by applying `inv` to each even-indexed public-key block `2 * i`. -/
noncomputable def lamportInversionForger (inv : List Bool → List Bool) : Forger :=
  fun n pk =>
    let pkWords := frames pk
    let msg := List.replicate n false
    let sigWords := (List.range n).map fun i => inv (pkWords.getD (2 * i) [])
    pure (msg, encList encBits sigWords)

/-- `lamportInversionForger inv` issues `0` external signing queries. -/
theorem isQueryBounded_lamportInversionForger (inv : List Bool → List Bool) (n : ℕ)
    (pk : List Bool) :
    (lamportInversionForger inv n pk).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `lamportInversionForger inv` is uniformly strict oracle-PPT whenever `inv` is plain
polynomial-time. -/
theorem isOraclePPT_lamportInversionForger {inv : List Bool → List Bool}
    (hinv : ComputableInPolyTime inv encBits encBits) :
    IsOraclePPT (encProd encBits encBits) (lamportInversionForger inv) := by
  have hpk : ComputableInPolyTime (fun p : ℕ × List Bool => frames p.2)
      (encProd encUnary encBits) (encList encBits) :=
    computableInPolyTime_frames.comp (ComputableInPolyTime.snd _ _)
  have hi := ComputableInPolyTime.snd (encProd encUnary encBits) encUnary
  have hp1 := ComputableInPolyTime.fst (encProd encUnary encBits) encUnary
  have heven : ComputableInPolyTime (fun a : (ℕ × List Bool) × ℕ => 2 * a.2)
      (encProd (encProd encUnary encBits) encUnary) encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hi)
  have hslot : ComputableInPolyTime
      (fun a : (ℕ × List Bool) × ℕ => inv ((frames a.1.2).getD (2 * a.2) []))
      (encProd (encProd encUnary encBits) encUnary) encBits :=
    hinv.comp (ComputableInPolyTime.listGetDWithInput (hpk.comp hp1) heven [])
  have hsigWords : ComputableInPolyTime
      (fun p : ℕ × List Bool => (List.range p.1).map fun i => inv ((frames p.2).getD (2 * i) []))
      (encProd encUnary encBits) (encList encBits) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _)) hslot
  have hsig : ComputableInPolyTime
      (fun p : ℕ × List Bool => encList encBits ((List.range p.1).map
        fun i => inv ((frames p.2).getD (2 * i) [])))
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.of_enc_eq hsigWords fun _ => rfl
  have hmsg : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 false)
      (encProd encUnary encBits) encBits := by fun_prop
  simpa only [lamportInversionForger] using
    (hmsg.prod hsig).isOraclePPTOn.isOraclePPT

private theorem lamport_keyGen_lengths {n : ℕ} {skWords : List (List Bool)}
    (hsk : skWords ∈ (ProbComp.eval (OracleComp.replicate (2 * n)
      (BitString.sampleList n))).support) :
    skWords.length = 2 * n ∧ ∀ w ∈ skWords, w.length = n := by
  obtain ⟨hskLen, hskElem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hsk
  refine ⟨hskLen, fun w hw => ?_⟩
  have hs := hskElem w hw
  rw [BitString.eval_sampleList] at hs
  exact BitString.length_of_mem_support_uniformList hs

private theorem length_lamportReuse_half {n : ℕ} (skWords : List (List Bool))
    (hskLen : skWords.length = 2 * n) (hlen : ∀ w ∈ skWords, w.length = n) (b : ℕ) (hb : b ≤ 1) :
    (encList encBits ((List.range n).map fun i => skWords.getD (2 * i + b) [])).length =
      n * (2 * n + 1) := by
  refine length_encList_bits_eq _ (by simp) fun w hw => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  rw [List.mem_range] at hi
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact hlen _ (List.getElem_mem (by omega))

private theorem lamportVerify_inversionForger_pure {f inv : List Bool → List Bool} {n : ℕ}
    (skWords : List (List Bool))
    (hsk : skWords ∈ (ProbComp.eval (OracleComp.replicate (2 * n)
      (BitString.sampleList n))).support)
    (hpre : ∀ w : List Bool, w.length = n → (inv (f w)).length = n ∧ f (inv (f w)) = f w) :
    PMF.pure ((List.replicate n false).length == n &&
      !([] : List (List Bool)).contains (List.replicate n false) &&
        lamportVerify f (encList encBits (skWords.map f)) (List.replicate n false)
          (encList encBits ((List.range n).map fun i =>
            inv ((frames (encList encBits (skWords.map f))).getD (2 * i) [])))) =
      PMF.pure true := by
  obtain ⟨hskLen, hlen⟩ := lamport_keyGen_lengths hsk
  have hvis := lamportVerify_inversionForger skWords hskLen hlen hpre
  simp only [List.length_replicate, beq_self_eq_true, List.contains_nil, Bool.not_false,
    Bool.true_and, Bool.and_true, frames_encList_bits]
  exact congrArg PMF.pure hvis

/-- `lamportInversionForger inv` breaks `lamportScheme f hf` in `eufOneTimeGame` whenever `inv`
computes an `n`-bit `f`-preimage for every `n`-bit string. -/
theorem eval_eufOneTimeGame_lamport_inversionForger {f inv : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) {n : ℕ}
    (hpre : ∀ w : List Bool, w.length = n → (inv (f w)).length = n ∧ f (inv (f w)) = f w) :
    ProbComp.eval ((lamportScheme f hf).eufOneTimeGame (lamportInversionForger inv) n) =
      PMF.pure true := by
  simp only [SignatureScheme.eufOneTimeGame, lamportScheme, lamportKeyGen, lamportInversionForger,
    interp_norm, pmf_norm, ProbComp.eval_bind, ProbComp.eval_pure]
  exact (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun skWords hsk =>
    lamportVerify_inversionForger_pure skWords hsk hpre).trans (PMF.bind_const _ _)

/-- `lamportInversionForger inv` breaks `lamportScheme f hf` in `eufCmaGame` whenever `inv`
computes an `n`-bit `f`-preimage for every `n`-bit string. -/
theorem eval_eufCmaGame_lamport_inversionForger {f inv : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) {n : ℕ}
    (hpre : ∀ w : List Bool, w.length = n → (inv (f w)).length = n ∧ f (inv (f w)) = f w) :
    ProbComp.eval ((lamportScheme f hf).eufCmaGame (lamportInversionForger inv) n) =
      PMF.pure true := by
  simp only [SignatureScheme.eufCmaGame, lamportScheme, lamportKeyGen, lamportInversionForger,
    interp_norm, pmf_norm, ProbComp.eval_bind, ProbComp.eval_pure]
  exact (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun skWords hsk =>
    lamportVerify_inversionForger_pure skWords hsk hpre).trans (PMF.bind_const _ _)

/-- Concrete `0`-query one-time refutation of `lamportScheme f hf` over any `{Within}` admitting
`lamportInversionForger inv` below `1`. -/
theorem not_eufOneTime_lamport_succWithin_of_inverse {Resource : Type}
    {f inv : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hpre : ∀ w : List Bool, w.length = n → (inv (f w)).length = n ∧ f (inv (f w)) = f w)
    (hW : Within n r (lamportInversionForger inv)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun adversary k => ProbComp.eval ((lamportScheme f hf).eufOneTimeGame
        adversary k)) Within ε := by
  intro hsec
  have hle := hsec n r (lamportInversionForger inv) hW
  have hsucc : Game.succProbability
      (ProbComp.eval ((lamportScheme f hf).eufOneTimeGame (lamportInversionForger inv) n)) = 1 := by
    simp [Game.succProbability, eval_eufOneTimeGame_lamport_inversionForger hf hpre]
  rw [hsucc] at hle
  exact absurd hle (not_le_of_gt hε)

/-- Concrete `0`-query EUF-CMA refutation of `lamportScheme f hf` over any `{Within}` admitting
`lamportInversionForger inv` below `1`. -/
theorem not_eufCma_lamport_succWithin_of_inverse {Resource : Type}
    {f inv : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hpre : ∀ w : List Bool, w.length = n → (inv (f w)).length = n ∧ f (inv (f w)) = f w)
    (hW : Within n r (lamportInversionForger inv)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun adversary k => ProbComp.eval ((lamportScheme f hf).eufCmaGame
        adversary k)) Within ε := by
  intro hsec
  have hle := hsec n r (lamportInversionForger inv) hW
  have hsucc : Game.succProbability
      (ProbComp.eval ((lamportScheme f hf).eufCmaGame (lamportInversionForger inv) n)) = 1 := by
    simp [Game.succProbability, eval_eufCmaGame_lamport_inversionForger hf hpre]
  rw [hsucc] at hle
  exact absurd hle (not_le_of_gt hε)

/-- Certified `2`-query uniform strict oracle-PPT key-reuse forger against `lamportScheme f hf`
for EVERY `f`: it queries `List.replicate n false` and `List.replicate n true` (truncating each
signature reply to `n * (2 * n + 1)` bits) and splices a valid signature on `false :: true ::
List.replicate (n - 2) false`. -/
noncomputable def lamportReuseForger : Forger :=
  fun n _ => do
    let msg0 := List.replicate n false
    let msg1 := List.replicate n true
    let sig0 ← List.take (n * (2 * n + 1)) <$> ProbOracleComp.query ((), msg0)
    let sig1 ← List.take (n * (2 * n + 1)) <$> ProbOracleComp.query ((), msg1)
    let target := false :: true :: List.replicate (n - 2) false
    let sigWords := (List.range n).map fun i =>
      if i == 1 then (frames sig1).getD 1 [] else (frames sig0).getD i []
    return (target, encList encBits sigWords)

/-- `lamportReuseForger` issues at most `2` signing queries. -/
theorem isQueryBounded_lamportReuseForger (n : ℕ) (pk : List Bool) :
    (lamportReuseForger n pk).IsQueryBounded 2 := by
  have h : (lamportReuseForger n pk).IsQueryBounded (1 + (1 + 0)) := by
    simp only [lamportReuseForger, bind_pure_comp]
    refine (ProbOracleComp.IsQueryBounded.query ((), List.replicate n false)).bind fun _ => ?_
    exact (ProbOracleComp.IsQueryBounded.query ((), List.replicate n true)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0
  simpa using h

/-- `lamportReuseForger` is uniformly strict oracle-PPT (`IsOraclePPT`). -/
theorem isOraclePPT_lamportReuseForger :
    IsOraclePPT (encProd encBits encBits) lamportReuseForger := by
  have hq1 : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => List.take (p.1 * (2 * p.1 + 1)) <$>
        ProbOracleComp.query ((), List.replicate p.1 false)) :=
    IsOraclePPTOn.query_take () (by fun_prop) (by fun_prop)
  have hq2 : IsOraclePPTOn (encProd (encProd encUnary encBits) encBits) encBits
      (fun q : (ℕ × List Bool) × List Bool => List.take (q.1.1 * (2 * q.1.1 + 1)) <$>
        ProbOracleComp.query ((), List.replicate q.1.1 true)) :=
    IsOraclePPTOn.query_take () (by fun_prop) (by fun_prop)
  let γ := ((ℕ × List Bool) × List Bool) × List Bool
  have hframes0 : ComputableInPolyTime (fun r : γ => frames r.1.2)
      (encProd (encProd (encProd encUnary encBits) encBits) encBits) (encList encBits) :=
    computableInPolyTime_frames.comp (by fun_prop)
  have hframes1 : ComputableInPolyTime (fun r : γ => frames r.2)
      (encProd (encProd (encProd encUnary encBits) encBits) encBits) (encList encBits) :=
    computableInPolyTime_frames.comp (by fun_prop)
  have hp1 := ComputableInPolyTime.fst
    (encProd (encProd (encProd encUnary encBits) encBits) encBits) encUnary
  have hi := ComputableInPolyTime.snd
    (encProd (encProd (encProd encUnary encBits) encBits) encBits) encUnary
  have hslot1 : ComputableInPolyTime (fun a : γ × ℕ => (frames a.1.2).getD 1 [])
      (encProd (encProd (encProd (encProd encUnary encBits) encBits) encBits) encUnary) encBits :=
    ComputableInPolyTime.listGetDWithInput (hframes1.comp hp1) (by fun_prop) []
  have hslot0 : ComputableInPolyTime (fun a : γ × ℕ => (frames a.1.1.2).getD a.2 [])
      (encProd (encProd (encProd (encProd encUnary encBits) encBits) encBits) encUnary) encBits :=
    ComputableInPolyTime.listGetDWithInput (hframes0.comp hp1) hi []
  have hslot : ComputableInPolyTime
      (fun a : γ × ℕ => if a.2 == 1 then (frames a.1.2).getD 1 []
        else (frames a.1.1.2).getD a.2 [])
      (encProd (encProd (encProd (encProd encUnary encBits) encBits) encBits) encUnary) encBits :=
    ComputableInPolyTime.ite' (hi.beq (ComputableInPolyTime.const 1)) hslot1 hslot0
  have hsigWords : ComputableInPolyTime
      (fun r : γ => (List.range r.1.1.1).map fun i =>
        if i == 1 then (frames r.2).getD 1 [] else (frames r.1.2).getD i [])
      (encProd (encProd (encProd encUnary encBits) encBits) encBits) (encList encBits) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (by fun_prop)) hslot
  have hsig : ComputableInPolyTime
      (fun r : γ => encList encBits ((List.range r.1.1.1).map fun i =>
        if i == 1 then (frames r.2).getD 1 [] else (frames r.1.2).getD i []))
      (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBits :=
    ComputableInPolyTime.of_enc_eq hsigWords fun _ => rfl
  have htarget : ComputableInPolyTime
      (fun r : γ => false :: true :: List.replicate (r.1.1.1 - 2) false)
      (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBits := by
    fun_prop
  have hm : IsOraclePPTOn (encProd (encProd encUnary encBits) encBits) (encProd encBits encBits)
      (fun a : (ℕ × List Bool) × List Bool =>
        (fun b : List Bool => (false :: true :: List.replicate (a.1.1 - 2) false,
          encList encBits ((List.range a.1.1).map fun i =>
            if i == 1 then (frames b).getD 1 [] else (frames a.2).getD i []))) <$>
          (List.take (a.1.1 * (2 * a.1.1 + 1)) <$>
            ProbOracleComp.query ((), List.replicate a.1.1 true))) :=
    hq2.map_with (f := fun (a : (ℕ × List Bool) × List Bool) (b : List Bool) =>
      (false :: true :: List.replicate (a.1.1 - 2) false,
        encList encBits ((List.range a.1.1).map fun i =>
          if i == 1 then (frames b).getD 1 [] else (frames a.2).getD i [])))
      (htarget.prod hsig)
  simpa only [lamportReuseForger, bind_pure_comp] using (hq1.bind_with hm).isOraclePPT

private theorem lamportVerify_reuseForger (f : List Bool → List Bool) {n : ℕ} (hn : 2 ≤ n)
    (skWords : List (List Bool)) (hskLen : skWords.length = 2 * n)
    (hskElem : ∀ w ∈ skWords, w.length = n) :
    let sig0 := encList encBits ((List.range n).map fun i => skWords.getD (2 * i + 0) [])
    let sig1 := encList encBits ((List.range n).map fun i => skWords.getD (2 * i + 1) [])
    let target := false :: true :: List.replicate (n - 2) false
    let sigWords := (List.range n).map fun i =>
      if i == 1 then (frames sig1).getD 1 [] else (frames sig0).getD i []
    ((target.length == n) && !([List.replicate n true, List.replicate n false].contains target) &&
      lamportVerify f (encList encBits (skWords.map f)) target (encList encBits sigWords)) =
        true := by
  intro sig0 sig1 target sigWords
  have htargetLen : target.length = n := by simp [target]; omega
  have hne0 : target ≠ List.replicate n false := by
    intro h
    have h1 := congrArg (fun l => l.getD 1 false) h
    simp [target, show 1 < n by omega] at h1
  have hne1 : target ≠ List.replicate n true := by
    intro h
    have h0 := congrArg (fun l => l.getD 0 false) h
    simp [target, show 0 < n by omega] at h0
  have hnot : (!([List.replicate n true, List.replicate n false].contains target)) = true := by
    simp [hne1, hne0]
  have hsigLen : sigWords.length = n := by simp [sigWords]
  rw [htargetLen, beq_self_eq_true, hnot, Bool.true_and, Bool.true_and]
  simp only [lamportVerify, frames_encList_bits, List.length_map, hskLen, hsigLen, htargetLen,
    List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, true_and]
  intro i hi
  have h2i_0 : 2 * i < skWords.length := by omega
  have h2i_1 : 2 * i + 1 < skWords.length := by omega
  have hi_sig0 : i < (List.range n).length := by simpa using hi
  have hget_sig : sigWords.getD i [] =
      if i == 1 then (frames sig1).getD 1 [] else (frames sig0).getD i [] := by
    dsimp only [sigWords]
    rw [List.getD_eq_getElem _ _ (by simpa using hi_sig0), List.getElem_map, List.getElem_range]
  rw [hget_sig]
  by_cases hi1 : i = 1
  · subst hi1
    have hbit : target.getD 1 false = true := rfl
    have hslot1 : (frames sig1).getD 1 [] = skWords[2 * 1 + 1] := by
      dsimp only [sig1]
      rw [frames_encList_bits, List.getD_eq_getElem _ _ (by simpa using hi_sig0),
        List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h2i_1]
    have hpk1 : (skWords.map f).getD (2 * 1 + 1) [] = f skWords[2 * 1 + 1] := by
      rw [List.getD_eq_getElem _ _ (by simpa using h2i_1), List.getElem_map]
    simp only [hbit, Bool.toNat_true, hslot1, hpk1, beq_self_eq_true, ↓reduceIte,
      hskElem _ (List.getElem_mem h2i_1), and_self]
  · have hbit : target.getD i false = false := by
      rcases i with _ | _ | k
      · rfl
      · exact absurd rfl hi1
      · have hk : k < (List.replicate (n - 2) false).length := by simp; omega
        simp only [target, List.getD_cons_succ]
        rw [List.getD_eq_getElem _ _ hk, List.getElem_replicate]
    have hslot0 : (frames sig0).getD i [] = skWords[2 * i] := by
      dsimp only [sig0]
      rw [frames_encList_bits, List.getD_eq_getElem _ _ (by simpa using hi_sig0),
        List.getElem_map, List.getElem_range, Nat.add_zero, List.getD_eq_getElem _ _ h2i_0]
    have hpk0 : (skWords.map f).getD (2 * i) [] = f skWords[2 * i] := by
      rw [List.getD_eq_getElem _ _ (by simpa using h2i_0), List.getElem_map]
    simp only [hbit, Bool.toNat_false, Nat.add_zero, hslot0, hpk0, hi1, beq_iff_eq, ↓reduceIte,
      hskElem _ (List.getElem_mem h2i_0), and_self]

/-- For EVERY `f` (`hf`) and EVERY `2 ≤ n`, `lamportReuseForger` wins
`(lamportScheme f hf).eufCmaGame` with exact probability `1`. -/
theorem eval_eufCmaGame_lamport_reuseForger {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) {n : ℕ} (hn : 2 ≤ n) :
    ProbComp.eval ((lamportScheme f hf).eufCmaGame lamportReuseForger n) = PMF.pure true := by
  simp only [SignatureScheme.eufCmaGame, lamportScheme, lamportKeyGen, lamportReuseForger,
    interp_norm, pmf_norm, ProbComp.eval_bind, ProbComp.eval_pure]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun skWords hsk => ?_).trans
    (PMF.bind_const _ _)
  obtain ⟨hskLen, hlen⟩ := lamport_keyGen_lengths hsk
  have hlen0 := length_lamportReuse_half skWords hskLen hlen 0 (by omega)
  have hlen1 := length_lamportReuse_half skWords hskLen hlen 1 (by omega)
  dsimp only [SignatureScheme.signingOracle, SignatureScheme.signingOracleOn, StateT.run]
  simp only [lamportSign_replicate_eq skWords hskLen false,
    lamportSign_replicate_eq skWords hskLen true, List.length_replicate, beq_self_eq_true,
    ↓reduceIte, Bool.toNat_false, Bool.toNat_true, List.take_of_length_le hlen0.le,
    List.take_of_length_le hlen1.le, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
  exact congrArg PMF.pure (lamportVerify_reuseForger f hn skWords hskLen hlen)

/-- Concrete `2`-query key-reuse refutation for EVERY `f`: any concrete adversary class `Within`
admitting `lamportReuseForger` at `(n, r)` with `2 ≤ n` cannot achieve `Game.SuccWithin` below
`1` for `(lamportScheme f hf).eufCmaGame`. -/
theorem not_eufCma_lamport_succWithin {Resource : Type}
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hn : 2 ≤ n) (hW : Within n r lamportReuseForger) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun adversary k => ProbComp.eval ((lamportScheme f hf).eufCmaGame
        adversary k)) Within ε := by
  intro hsec
  have hle := hsec n r lamportReuseForger hW
  have hsucc : Game.succProbability
      (ProbComp.eval ((lamportScheme f hf).eufCmaGame lamportReuseForger n)) = 1 := by
    simp [Game.succProbability, eval_eufCmaGame_lamport_reuseForger hf hn]
  rw [hsucc] at hle
  exact absurd hle (not_le_of_gt hε)

end Cslib.Crypto
