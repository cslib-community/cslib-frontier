/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.CachedSampler
public import CslibFrontier.Crypto.Computational.Encryption.KEM
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Crypto.Game.CloseTo.RandomOracle
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# BUA-sKEM Security Games and OQUAKE 2-Round Feistel ROM Security

Original concrete finite-type and ROM formalization of `BUA-sKEM` and 2-round Feistel `OQUAKE`
following `draft-vos-cfrg-pqpake.md` (commit `b07674277361`), §§3.1–3.2, §5, §A.2. No mapping to
numbered theorems of uninspected papers is claimed; multi-session UC/QROM is out of scope.

* `SplittableKEM` (`PK ≃ Ut × Rho`), `upkAdvantage`, `anoCpaAdvantage`/`anoCcaAdvantage`,
  `indCpaAdvantage`/`indCcaAdvantage` (§§3.1–3.2).
* `oquake_initMsg_uniform_of_uniform_pads`: exact 2-round Feistel uniformity hiding `ut` (§5).
* `oquake_passive_keyInd_le`, `oquake_passive_keyInd_le_of_le`: passive ROM secrecy with explicit
  strict-PPT reductions (`isPPTOn_oquakeUpkDistinguisher`, `isPPTOn_oquakeIndDistinguisher`).
* `oquakeFinish_reject_key_uniform`, `oquake_forged_confirm_prob_le`: implicit rejection and
  active responder-tag forgery bound `qMax / 2 ^ bEprs + 1 / 2 ^ bKc` (§5, §A.2).

## References
* `draft-vos-cfrg-pqpake.md` (commit `b07674277361`), §§3.1–3.2, §5, §A.2.
* Background: `TEMPO`, `VJWYMS25`, `ABJ25` (all locators not verified).
-/

@[expose] public section
namespace Cslib.Crypto.Protocols.PAKE.OQUAKE
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: Splittable Binary UPK-ANO-KEM (`BUA-sKEM`) -/
/-- A splittable KEM (`BUA-sKEM`, §3.2) over `Cslib.Crypto.KEM` with `PK ≃ Ut × Rho`. -/
structure SplittableKEM (PK SK CT K Ut Rho : Type) where
  /-- Underlying key encapsulation mechanism. -/
  toKEM : KEM PK SK CT K
  /-- Split a public key into `(ut, rho)`. -/
  split : PK → Ut × Rho
  /-- Recombine `(ut, rho)` into a public key. -/
  combine : Ut × Rho → PK
  /-- Recombining a split public key recovers it. -/
  combine_split : ∀ pk, combine (split pk) = pk
  /-- Splitting a combined pair recovers it. -/
  split_combine : ∀ p, split (combine p) = p

attribute [simp, scoped grind =] SplittableKEM.combine_split SplittableKEM.split_combine
namespace SplittableKEM
variable {PK SK CT K Ut Rho : Type}
/-- Equivalence `PK ≃ Ut × Rho` witnessing public-key splitting. -/
def splitEquiv (S : SplittableKEM PK SK CT K Ut Rho) : PK ≃ Ut × Rho :=
  ⟨S.split, S.combine, S.combine_split, S.split_combine⟩
/-- Forward action of `splitEquiv`. -/
@[simp, scoped grind =] theorem splitEquiv_apply (S : SplittableKEM PK SK CT K Ut Rho) (pk : PK) :
    S.splitEquiv pk = S.split pk := rfl
/-- Inverse action of `splitEquiv`. -/
@[simp, scoped grind =] theorem splitEquiv_symm_apply (S : SplittableKEM PK SK CT K Ut Rho)
    (p : Ut × Rho) : S.splitEquiv.symm p = S.combine p := rfl

/-- Split-compatibility of UPK: `μ` on `PK` is uniform iff `μ.map S.split` is independent uniform
on `Ut × Rho`. -/
theorem uniform_split_iff [Fintype PK] [Nonempty PK] [Fintype Ut] [Nonempty Ut]
    [Fintype Rho] [Nonempty Rho] (S : SplittableKEM PK SK CT K Ut Rho) (μ : PMF PK) :
    μ = PMF.uniformOfFintype PK ↔
      μ.map S.split =
        (PMF.uniformOfFintype Ut).bind fun u => (PMF.uniformOfFintype Rho).map (u, ·) := by
  rw [PMF.uniformOfFintype_prod]
  refine ⟨fun h => h ▸ PMF.uniformOfFintype_map_equiv S.splitEquiv, fun h => ?_⟩
  have hinv := congrArg (PMF.map S.splitEquiv.symm) h
  simp only [PMF.map_comp] at hinv
  rwa [show (S.splitEquiv.symm ∘ S.split) = id from funext S.combine_split,
    PMF.map_id, PMF.uniformOfFintype_map_equiv] at hinv
/-- Splitting a uniform public key yields a uniform `rho` component. -/
theorem uniform_map_rho [Fintype PK] [Nonempty PK] [Finite Ut] [Nonempty Ut]
    [Fintype Rho] [Nonempty Rho] (S : SplittableKEM PK SK CT K Ut Rho) :
    (PMF.uniformOfFintype PK).map (fun pk => (S.split pk).2) = PMF.uniformOfFintype Rho := by
  let := Fintype.ofFinite Ut
  rw [show (fun pk => (S.split pk).2) = Prod.snd ∘ S.splitEquiv from rfl, ← PMF.map_comp,
    PMF.uniformOfFintype_map_equiv S.splitEquiv, PMF.uniformOfFintype_prod_map_snd]
end SplittableKEM

section BuaSkemGames
variable {PK SK CT K : Type} (E : KEM PK SK CT K)
/-- Uniform public key (UPK) experiment (§3.2). -/
def upkExperiment (samplePK : ProbComp PK) (D : PK → Experiment) (b : Bool) : Experiment := do
  let pk ← if b then samplePK else Prod.fst <$> E.keyGen
  D pk
/-- Concrete uniform public key (UPK) distinguishing advantage. -/
noncomputable abbrev upkAdvantage (samplePK : ProbComp PK) (D : PK → Experiment) : ℝ≥0 :=
  Experiment.advantage (upkExperiment E samplePK D false) (upkExperiment E samplePK D true)
/-- Challenge `(pk₀, pk₁, ct)` for KEM ciphertext anonymity (`ANO-CPA` / `ANO-CCA`). -/
structure AnoChallenge (PK CT : Type) where
  /-- First public key. -/
  pk₀ : PK
  /-- Second public key. -/
  pk₁ : PK
  /-- Challenge ciphertext encapsulated under `pk_b`. -/
  ct : CT
/-- Chosen-plaintext ciphertext anonymity experiment (`ANO-CPA`, §3.2). -/
def anoCpaExperiment (D : AnoChallenge PK CT → Experiment) (b : Bool) : Experiment := do
  let keys₀ ← E.keyGen; let keys₁ ← E.keyGen
  let enc ← E.encaps (if b then keys₁.1 else keys₀.1)
  D ⟨keys₀.1, keys₁.1, enc.1⟩
/-- Concrete `ANO-CPA` distinguishing advantage. -/
noncomputable abbrev anoCpaAdvantage (D : AnoChallenge PK CT → Experiment) : ℝ≥0 :=
  Experiment.advantage (anoCpaExperiment E D false) (anoCpaExperiment E D true)
/-- Punctured two-key decapsulation oracle for `ANO-CCA`. -/
def anoCcaOracle [DecidableEq CT] (sk₀ sk₁ : SK) (ctStar : CT) (req : Bool × CT) : Option K :=
  if req.2 = ctStar then none else E.decaps (if req.1 then sk₁ else sk₀) req.2
/-- Chosen-ciphertext ciphertext anonymity experiment (`ANO-CCA`, §3.2). -/
noncomputable def anoCcaExperiment [DecidableEq CT]
    (D : AnoChallenge PK CT → ProbOracleComp (fun _ : Bool × CT => Option K) Bool) (b : Bool) :
    Game := do
  let keys₀ ← ProbComp.eval E.keyGen; let keys₁ ← ProbComp.eval E.keyGen
  let enc ← ProbComp.eval (E.encaps (if b then keys₁.1 else keys₀.1))
  ProbComp.eval ((D ⟨keys₀.1, keys₁.1, enc.1⟩).run fun req =>
    pure (anoCcaOracle E keys₀.2 keys₁.2 enc.1 req))
/-- Concrete `ANO-CCA` distinguishing advantage. -/
noncomputable abbrev anoCcaAdvantage [DecidableEq CT]
    (D : AnoChallenge PK CT → ProbOracleComp (fun _ : Bool × CT => Option K) Bool) : ℝ≥0 :=
  Game.advantage (anoCcaExperiment E D false) (anoCcaExperiment E D true)
/-- Lifting a 0-query `ANO-CPA` distinguisher into `ANO-CCA` preserves exact advantage. -/
theorem anoCpaAdvantage_le_anoCcaAdvantage [DecidableEq CT] (D : AnoChallenge PK CT → Experiment) :
    anoCpaAdvantage E D ≤ anoCcaAdvantage E (fun ch => ProbOracleComp.sample (D ch)) := by
  simp only [anoCpaAdvantage, anoCcaAdvantage, Experiment.advantage, anoCpaExperiment,
    anoCcaExperiment, ProbOracleComp.run_sample, pmf_norm, le_rfl]
/-- Concrete KEM `IND-CPA` advantage reusing `Cslib.Crypto.KEM.cpaExperiment`. -/
noncomputable abbrev indCpaAdvantage (sampleKey : ProbComp K)
    (D : KEM.Challenge PK CT K → Experiment) : ℝ≥0 :=
  Experiment.advantage (E.cpaExperiment sampleKey D false) (E.cpaExperiment sampleKey D true)
/-- Punctured decapsulation oracle for KEM `IND-CCA`. -/
def indCcaOracle [DecidableEq CT] (sk : SK) (ctStar : CT) (c : CT) : Option K :=
  if c = ctStar then none else E.decaps sk c
/-- KEM `IND-CCA` experiment (§§3.1–3.2). -/
noncomputable def indCcaExperiment [DecidableEq CT] (sampleKey : ProbComp K)
    (D : KEM.Challenge PK CT K → ProbOracleComp (fun _ : CT => Option K) Bool) (b : Bool) :
    Game := do
  let keys ← ProbComp.eval E.keyGen; let enc ← ProbComp.eval (E.encaps keys.1)
  let key ← ProbComp.eval (if b then sampleKey else pure enc.2)
  ProbComp.eval ((D ⟨keys.1, enc.1, key⟩).run fun c => pure (indCcaOracle E keys.2 enc.1 c))
/-- Concrete KEM `IND-CCA` distinguishing advantage. -/
noncomputable abbrev indCcaAdvantage [DecidableEq CT] (sampleKey : ProbComp K)
    (D : KEM.Challenge PK CT K → ProbOracleComp (fun _ : CT => Option K) Bool) : ℝ≥0 :=
  Game.advantage (indCcaExperiment E sampleKey D false) (indCcaExperiment E sampleKey D true)
/-- Lifting a 0-query `IND-CPA` distinguisher into `IND-CCA` preserves exact advantage. -/
theorem indCpaAdvantage_le_indCcaAdvantage [DecidableEq CT] (sampleKey : ProbComp K)
    (D : KEM.Challenge PK CT K → Experiment) :
    indCpaAdvantage E sampleKey D ≤
      indCcaAdvantage E sampleKey (fun ch => ProbOracleComp.sample (D ch)) := by
  simp only [indCpaAdvantage, indCcaAdvantage, Experiment.advantage, KEM.cpaExperiment,
    indCcaExperiment, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_sample, pmf_norm, le_rfl]
end BuaSkemGames

/-! ### Section 2: 2-Round Feistel Masking and Information-Theoretic Uniformity -/
/-- Initiator message `(s, T, rho)` of `OQUAKE.Init` (§5). -/
structure OquakeInitMsg (bR bT : ℕ) (Rho : Type) where
  /-- Masked randomness `s = r ⊕ s_pad`. -/
  s : BitString bR
  /-- Masked public-key share `T = ut ⊕ T_pad`. -/
  T : BitString bT
  /-- Unmasked public-key seed `rho`. -/
  rho : Rho
  deriving DecidableEq

/-- Two-round Feistel masking of `OQUAKE.Init`: `T = ut + tPad`, `s = r + sPad`. -/
def feistelInitMsg {bR bT : ℕ} {Rho : Type} (ut : BitString bT) (rho : Rho)
    (r : BitString bR) (tPad : BitString bT) (sPad : BitString bR) : OquakeInitMsg bR bT Rho :=
  ⟨r + sPad, ut + tPad, rho⟩
/-- Responder Feistel decryption of `OQUAKE.Respond`: recovers `(r, ut) = (s + sPad, T + tPad)`. -/
def feistelRecover {bR bT : ℕ} {Rho : Type} (msg : OquakeInitMsg bR bT Rho)
    (sPad : BitString bR) (tPad : BitString bT) : BitString bR × BitString bT :=
  (msg.s + sPad, msg.T + tPad)
/-- Exact round-trip correctness of 2-round Feistel masking and recovery. -/
@[simp, scoped grind =] theorem feistelRecover_feistelInitMsg {bR bT : ℕ} {Rho : Type}
    (ut : BitString bT) (rho : Rho) (r : BitString bR) (tPad : BitString bT)
    (sPad : BitString bR) :
    feistelRecover (feistelInitMsg ut rho r tPad sPad) sPad tPad = (r, ut) := by
  simp only [feistelRecover, feistelInitMsg, BitString.add_cancel_right]

/-- **Exact 2-round Feistel uniformity (§5):** under independent uniform masks `tPad, sPad`,
`(s, T, rho)` is identically `(U(BitString bR), U(BitString bT), rho)` independently of `ut`. -/
theorem oquake_initMsg_uniform_of_uniform_pads {bR bT : ℕ} {Rho : Type}
    (ut : BitString bT) (rho : Rho) (μR : PMF (BitString bR)) :
    (μR.bind fun r => (PMF.uniformOfFintype (BitString bT)).bind fun tPad =>
        (PMF.uniformOfFintype (BitString bR)).map fun sPad => feistelInitMsg ut rho r tPad sPad) =
      (PMF.uniformOfFintype (BitString bR)).bind fun s =>
        (PMF.uniformOfFintype (BitString bT)).map fun T => ⟨s, T, rho⟩ := by
  trans (μR.bind fun _ => (PMF.uniformOfFintype (BitString bR)).bind fun s =>
      (PMF.uniformOfFintype (BitString bT)).map fun T => ⟨s, T, rho⟩)
  · refine congrArg _ (funext fun r => ?_)
    have hstep (tPad : BitString bT) :
        ((PMF.uniformOfFintype (BitString bR)).map fun sPad => feistelInitMsg ut rho r tPad sPad) =
          (PMF.uniformOfFintype (BitString bR)).map fun s => ⟨s, ut + tPad, rho⟩ := by
      rw [show (fun sPad => feistelInitMsg ut rho r tPad sPad) =
          (fun s => ⟨s, ut + tPad, rho⟩) ∘ (r + ·) from rfl,
        ← PMF.map_comp, PMF.uniformOfFintype_map_add_left]
    simp_rw [hstep]
    rw [PMF.uniformOfFintype_bind_add_left ut (fun T => (PMF.uniformOfFintype (BitString bR)).map
      fun s => (⟨s, T, rho⟩ : OquakeInitMsg bR bT Rho))]
    simpa only [PMF.map, Function.comp_def] using
      PMF.bind_comm (PMF.uniformOfFintype (BitString bT)) (PMF.uniformOfFintype (BitString bR))
        (fun T s => PMF.pure (⟨s, T, rho⟩ : OquakeInitMsg bR bT Rho))
  · exact PMF.bind_const _ _

/-! ### Section 3: Shared Random-Oracle, BitString, and PPT Helpers -/
/-- Sample a uniform `m`-bit string `BitString m` using `m` independent fair coins. -/
noncomputable def sampleBits (m : ℕ) : ProbComp (BitString m) :=
  BitString.ofList m <$> BitString.sampleList m
/-- `sampleBits m` has the exact uniform distribution on `BitString m`. -/
@[simp] theorem eval_sampleBits (m : ℕ) :
    ProbComp.eval (sampleBits m) = PMF.uniformOfFintype (BitString m) := by
  simp only [sampleBits, ProbComp.eval_map, BitString.eval_sampleList, BitString.uniformList,
    PMF.map_comp]
  rw [show BitString.ofList m ∘ List.ofFn = id from funext BitString.ofList_ofFn, PMF.map_id]
/-- Projecting a uniform `w`-bit list to its first `m` bits (`m ≤ w`) gives `U(BitString m)`. -/
theorem map_ofList_uniformList {m w : ℕ} (hmw : m ≤ w) :
    (BitString.uniformList w).map (BitString.ofList m) = PMF.uniformOfFintype (BitString m) := by
  rw [show BitString.ofList m = BitString.ofList m ∘ List.take m from
      funext fun l => (BitString.ofList_take m l).symm,
    ← PMF.map_comp, BitString.uniformList_take hmw, BitString.uniformList, PMF.map_comp,
    show BitString.ofList m ∘ List.ofFn = id from funext BitString.ofList_ofFn, PMF.map_id]
/-- Projecting a uniform `w`-bit list to `(0..a)` and `(a..a+b)` (`a + b ≤ w`) yields independent
uniform `BitString a × BitString b`. -/
theorem map_splitBits_uniformList {a b w : ℕ} (habw : a + b ≤ w) :
    (BitString.uniformList w).map
        (fun raw => (BitString.ofList a raw, BitString.ofList b (raw.drop a))) =
      (PMF.uniformOfFintype (BitString a)).bind fun x =>
        (PMF.uniformOfFintype (BitString b)).map (x, ·) := by
  have htake : (fun raw : List Bool => (BitString.ofList a raw, BitString.ofList b (raw.drop a))) =
      (fun u : List Bool => (BitString.ofList a (u.take a), BitString.ofList b (u.drop a))) ∘
        List.take (a + b) := by
    funext raw
    ext i
    · simp only [Function.comp_apply, BitString.ofList, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt i.isLt,
        List.getElem?_take_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b))]
    · simp only [Function.comp_apply, BitString.ofList, List.getD_eq_getElem?_getD,
        List.getElem?_drop, List.getElem?_take_of_lt (Nat.add_lt_add_left i.isLt a)]
  rw [htake, ← PMF.map_comp, BitString.uniformList_take habw]
  simp only [PMF.map, Function.comp_def]
  rw [BitString.uniformList_bind_split (next := fun u v =>
      PMF.pure (BitString.ofList a u, BitString.ofList b v))]
  simp only [BitString.uniformList, PMF.bind_map, Function.comp_def, BitString.ofList_ofFn]
/-- Lazy random-oracle handler returning uniform `w`-bit replies memoized in a list cache. -/
noncomputable def roHandler (w : ℕ) (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  cachedSamplerOracle (fun _ => true) (BitString.sampleList w) req.2
/-- Distribution-level counterpart of `roHandler w`. -/
noncomputable def roDistHandler (w : ℕ) (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) PMF (List Bool) :=
  memoize (fun _ => BitString.uniformList w) req.2
/-- Evaluating `roHandler w` gives `roDistHandler w`. -/
@[simp] theorem eval_roHandler (w : ℕ) (req : Unit × List Bool)
    (cache : List (List Bool × List Bool)) :
    ProbComp.eval (roHandler w req cache) = roDistHandler w req cache := by
  simp only [roHandler, roDistHandler, eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte,
    BitString.eval_sampleList]
/-- View an association-list cache as a `RandomOracle.Cache` indexed by `Unit × List Bool`. -/
def cacheOfList (c : List (List Bool × List Bool)) :
    RandomOracle.Cache (fun _ : Unit × List Bool => List Bool) :=
  fun q => c.lookup q.2
/-- Visible output equality between `roDistHandler w` and `RandomOracle.answer`. -/
theorem runWith_roDistHandler_eq_answer (w : ℕ) {α : Type}
    (prog : FunctionOracleComp Unit α) (c : List (List Bool × List Bool)) :
    (ProbOracleComp.runWith (roDistHandler w) prog c).map Prod.fst =
      (ProbOracleComp.runWith
        (RandomOracle.answer fun _ : Unit × List Bool => BitString.uniformList w)
        prog (cacheOfList c)).map Prod.fst := by
  have hsim := ProbOracleComp.runWith_map_state (roDistHandler w)
    (RandomOracle.answer fun _ : Unit × List Bool => BitString.uniformList w) cacheOfList
    (fun q cache => by
      dsimp only [roDistHandler]
      cases h : cache.lookup q.2 with
      | none =>
        rw [Cslib.memoize_of_none _ _ _ h, RandomOracle.answer_of_none _ (cacheOfList cache) q h]
        change ((BitString.uniformList w).map fun v => (v, (q.2, v) :: cache)).map _ = _
        rw [PMF.map_comp]
        congr 1
        funext v
        refine Prod.ext rfl (funext fun q' => ?_)
        by_cases hq : q' = q
        · subst hq
          simp [cacheOfList]
        · simp [cacheOfList, List.lookup_cons,
            beq_eq_false_iff_ne.mpr (fun h2 => hq (Prod.ext rfl h2)), Function.update_of_ne hq]
      | some v =>
        rw [Cslib.memoize_of_some _ _ _ _ h,
          RandomOracle.answer_of_some _ (cacheOfList cache) q v h]
        simp only [pure, PMF.pure_map]) prog c
  simpa only [PMF.map_comp, Function.comp_def] using congrArg (PMF.map Prod.fst) hsim
/-- Under `PMF.uniformOfFintype α`, any subsingleton set has outer measure `≤ |α|⁻¹`. -/
theorem toOuterMeasure_subsingleton_le {α : Type} [Fintype α] [Nonempty α]
    {S : Set α} (hS : S.Subsingleton) :
    (PMF.uniformOfFintype α).toOuterMeasure S ≤ (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rcases hS.eq_empty_or_singleton with rfl | ⟨a₀, rfl⟩
  · simp
  · rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
/-- Under `PMF.uniformOfFintype α`, any point preimage under an injection has measure `≤ |α|⁻¹`. -/
theorem toOuterMeasure_preimage_eq_le {α β : Type} [Fintype α] [Nonempty α]
    (f : α → β) (hf : Function.Injective f) (y : β) :
    (PMF.uniformOfFintype α).toOuterMeasure {a | f a = y} ≤ (Fintype.card α : ℝ≥0∞)⁻¹ :=
  toOuterMeasure_subsingleton_le fun _ ha _ hb => hf (ha.trans hb.symm)
/-- Coercion of `q / d` in `ℝ≥0` to `ℝ≥0∞` as `q * d⁻¹` for nonzero `d : ℕ`. -/
theorem coe_nat_div_eq_mul_inv {q d : ℕ} (hd : d ≠ 0) :
    (((q : ℝ≥0) / (d : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = (q : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr hd), ENNReal.coe_natCast, ENNReal.coe_natCast,
    div_eq_mul_inv]
/-- Coercion of `q / 2 ^ k` in `ℝ≥0` to `ℝ≥0∞` as `q * (2 ^ k)⁻¹`. -/
theorem coe_nat_div_pow_eq_mul_inv (q k : ℕ) :
    (((q : ℝ≥0) / (2 ^ k : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = (q : ℝ≥0∞) * (2 ^ k : ℝ≥0∞)⁻¹ := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    coe_nat_div_eq_mul_inv (q := q) (d := 2 ^ k) (pow_ne_zero k two_ne_zero)
/-- Dropping one secret-keyed entry `(tgt a, v)` (`a ← U(α)`) from a lazy-RO cache shifts any
`qMax`-query program's visible output by at most `qMax / |α|`. -/
theorem closeTo_drop_cache_entry {α β : Type} [Fintype α] [Nonempty α] (w : ℕ)
    (tgt : α → List Bool) (hinj : Function.Injective tgt) (v : List Bool)
    (base : List (List Bool × List Bool)) (prog : FunctionOracleComp Unit β)
    {qMax : ℕ} (hQ : prog.IsQueryBounded qMax) :
    CloseTo
      ((PMF.uniformOfFintype α).bind fun a =>
        (ProbOracleComp.runWith (roDistHandler w) prog ((tgt a, v) :: base)).map Prod.fst)
      ((ProbOracleComp.runWith (roDistHandler w) prog base).map Prod.fst)
      ((qMax : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹) := by
  simp_rw [runWith_roDistHandler_eq_answer]
  refine RandomOracle.closeTo_runWith_answer_of_hit_le (fun _ => BitString.uniformList w)
    (PMF.uniformOfFintype α) (fun a => cacheOfList ((tgt a, v) :: base)) (cacheOfList base)
    (fun a => {((), tgt a)}) (Fintype.card α : ℝ≥0∞)⁻¹ ?_ ?_ prog hQ
  · intro a _ q hq
    simp [cacheOfList, List.lookup_cons, beq_eq_false_iff_ne.mpr (fun he => hq (Prod.ext rfl he))]
  · intro q
    simpa only [Set.mem_singleton_iff, eq_comm] using
      toOuterMeasure_preimage_eq_le (fun a => ((), tgt a))
        (fun _ _ h => hinj (congrArg Prod.snd h)) q

/-- Dropping two disjoint secret-keyed entries `[(k₁ a, v₁), (k₂ a, v₂)]` (`a ← U(α)`) from an
empty lazy-RO cache shifts any `qMax`-query program's visible output by at most `qMax / |α|`. -/
theorem closeTo_drop_two_cache_entries {α β : Type} [Fintype α] [Nonempty α] (w : ℕ)
    (k₁ k₂ : α → List Bool) (h₁ : Function.Injective k₁) (h₂ : Function.Injective k₂)
    (hdisj : ∀ a₁ a₂, k₁ a₁ ≠ k₂ a₂) (v₁ v₂ : List Bool) (prog : FunctionOracleComp Unit β)
    {qMax : ℕ} (hQ : prog.IsQueryBounded qMax) :
    CloseTo
      ((PMF.uniformOfFintype α).bind fun a =>
        (ProbOracleComp.runWith (roDistHandler w) prog [(k₁ a, v₁), (k₂ a, v₂)]).map Prod.fst)
      ((ProbOracleComp.runWith (roDistHandler w) prog []).map Prod.fst)
      ((qMax : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹) := by
  simp_rw [runWith_roDistHandler_eq_answer]
  refine RandomOracle.closeTo_runWith_answer_of_hit_le (fun _ => BitString.uniformList w)
    (PMF.uniformOfFintype α) (fun a => cacheOfList [(k₁ a, v₁), (k₂ a, v₂)]) (cacheOfList [])
    (fun a => {((), k₁ a), ((), k₂ a)}) (Fintype.card α : ℝ≥0∞)⁻¹ ?_ ?_ prog hQ
  · intro a _ q hq
    simp [cacheOfList, List.lookup_cons,
      beq_eq_false_iff_ne.mpr (fun he => hq (Or.inl (Prod.ext rfl he))),
      beq_eq_false_iff_ne.mpr (fun he => hq (Or.inr (Prod.ext rfl he)))]
  · intro q
    refine toOuterMeasure_subsingleton_le ?_
    rintro a₁ (ha₁ | ha₁) a₂ (ha₂ | ha₂)
    · exact h₁ ((congrArg Prod.snd ha₁).symm.trans (congrArg Prod.snd ha₂))
    · exact (hdisj a₁ a₂ ((congrArg Prod.snd ha₁).symm.trans (congrArg Prod.snd ha₂))).elim
    · exact (hdisj a₂ a₁ ((congrArg Prod.snd ha₂).symm.trans (congrArg Prod.snd ha₁))).elim
    · exact h₂ ((congrArg Prod.snd ha₁).symm.trans (congrArg Prod.snd ha₂))
private theorem tag_match_prob_le_of_cache {α : Type} [Fintype α] [Nonempty α] {off bKc w : ℕ}
    (hoff : off + bKc ≤ w) (tgt : α → List Bool) (hinj : Function.Injective tgt)
    (c : List (List Bool × List Bool)) (h : BitString bKc) :
    (∑' a : α, PMF.uniformOfFintype α a *
      ((roDistHandler w ((), tgt a) c).map fun (raw, _) =>
        decide (h = BitString.ofList bKc (raw.drop off))) true) ≤
      (c.length : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ + (2 ^ bKc : ℝ≥0∞)⁻¹ := by
  have hpoint (a : α) : ((roDistHandler w ((), tgt a) c).map fun (raw, _) =>
      decide (h = BitString.ofList bKc (raw.drop off))) true ≤
      (if (c.lookup (tgt a)).isSome then 1 else 0) + (2 ^ bKc : ℝ≥0∞)⁻¹ := by
    cases hlk : c.lookup (tgt a) with
    | some _ =>
      simp only [Option.isSome_some, ↓reduceIte]
      exact (PMF.coe_le_one _ _).trans le_self_add
    | none =>
      dsimp only [roDistHandler]
      rw [Cslib.memoize_of_none _ _ _ hlk]
      have hdrop : (BitString.uniformList w).map (fun raw => BitString.ofList bKc (raw.drop off)) =
          PMF.uniformOfFintype (BitString bKc) := by
        simpa only [PMF.map_comp, PMF.map_bind, Function.comp_def, PMF.bind_const,
          show (fun x : BitString bKc => x) = id from rfl, PMF.map_id]
          using congrArg (PMF.map Prod.snd) (map_splitBits_uniformList hoff)
      change (((BitString.uniformList w).map fun raw => (raw, (tgt a, raw) :: c)).map
          fun (raw, _) => decide (h = BitString.ofList bKc (raw.drop off))) true ≤ _
      rw [PMF.map_comp, show ((fun p : List Bool × List (List Bool × List Bool) =>
            decide (h = BitString.ofList bKc (p.1.drop off))) ∘
            fun raw => (raw, (tgt a, raw) :: c)) =
          (fun x => decide (h = x)) ∘ (fun raw => BitString.ofList bKc (raw.drop off)) from rfl,
        ← PMF.map_comp, hdrop, PMF.map_apply, tsum_eq_single h]
      · simp only [decide_true, ↓reduceIte, PMF.uniformOfFintype_apply, BitString.card,
          Nat.cast_pow, Nat.cast_ofNat]
        exact le_add_self
      · intro x hx
        simp [Ne.symm hx]
  have hhit : (PMF.uniformOfFintype α).toOuterMeasure {a | (c.lookup (tgt a)).isSome} ≤
      (c.length : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    calc (PMF.uniformOfFintype α).toOuterMeasure {a | (c.lookup (tgt a)).isSome}
        ≤ (PMF.uniformOfFintype α).toOuterMeasure (⋃ i : Fin c.length, {a | tgt a = (c[i]).1}) :=
          (PMF.uniformOfFintype α).toOuterMeasure.mono fun a ha => by
            obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ha
            obtain ⟨_, _, hlist, _⟩ := List.lookup_eq_some_iff.mp hv
            obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (show (tgt a, v) ∈ c by simp [hlist])
            exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, (congrArg Prod.fst heq).symm⟩
      _ ≤ ∑ i : Fin c.length, (PMF.uniformOfFintype α).toOuterMeasure {a | tgt a = (c[i]).1} :=
          MeasureTheory.measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin c.length, (Fintype.card α : ℝ≥0∞)⁻¹ :=
          Finset.sum_le_sum fun i _ => toOuterMeasure_preimage_eq_le tgt hinj (c[i]).1
      _ = (c.length : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by simp
  calc _ ≤ ∑' a, (PMF.uniformOfFintype α a * (if (c.lookup (tgt a)).isSome then 1 else 0) +
          PMF.uniformOfFintype α a * (2 ^ bKc : ℝ≥0∞)⁻¹) :=
        tsum_le_tsum fun a => by
          rw [← mul_add]
          gcongr
          exact hpoint a
    _ = (PMF.uniformOfFintype α).toOuterMeasure {a | (c.lookup (tgt a)).isSome} +
          (2 ^ bKc : ℝ≥0∞)⁻¹ := by
        rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        congr 1
        simp only [PMF.toOuterMeasure_apply, Set.indicator, Set.mem_ofPred_eq]
        exact tsum_congr fun a => by split_ifs <;> simp
    _ ≤ _ := by gcongr

/-- Generic ROM secret-keyed tag-forgery bound: for a uniform secret `s ← U(BitString bSec)` and
`qMax`-query forger `F`, whenever acceptance extracts `(h, tgt)` with `tgt` injective in `s` and
`off + bKc ≤ w`, success probability is at most `qMax / 2 ^ bSec + (2 ^ bKc)⁻¹`. -/
theorem ro_forge_prob_le_of_injective {β : Type} {bSec off bKc w qMax : ℕ}
    (hoff : off + bKc ≤ w) (F : FunctionOracleComp Unit β) (hQ : F.IsQueryBounded qMax)
    (extract : β → Option (BitString bKc × (BitString bSec → List Bool)))
    (hinj : ∀ y h tgt, extract y = some (h, tgt) → Function.Injective tgt) :
    Game.succProbability
      ((PMF.uniformOfFintype (BitString bSec)).bind fun s =>
        (ProbOracleComp.runWith (roDistHandler w) F []).bind fun (y, c) =>
          match extract y with
          | none => PMF.pure false
          | some (h, tgt) => (roDistHandler w ((), tgt s) c).map fun (raw, _) =>
              decide (h = BitString.ofList bKc (raw.drop off))) ≤
      (qMax : ℝ≥0) / (2 ^ bSec : ℝ≥0) + (2 ^ bKc : ℝ≥0)⁻¹ := by
  let ν := ProbOracleComp.runWith (roDistHandler w) F []
  let f (s : BitString bSec) (out : β × List (List Bool × List Bool)) : ℝ≥0∞ :=
    (match extract out.1 with
     | none => PMF.pure false
     | some (h, tgt) => PMF.map (fun p : List Bool × List (List Bool × List Bool) =>
         decide (h = BitString.ofList bKc (p.1.drop off))) (roDistHandler w ((), tgt s) out.2)) true
  refine ENNReal.coe_le_coe.mp ?_
  rw [Game.coe_succProbability_ennreal, ENNReal.coe_add, coe_nat_div_pow_eq_mul_inv,
    ENNReal.coe_inv (pow_ne_zero bKc two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat]
  simp only [PMF.bind_apply]
  change (∑' s, PMF.uniformOfFintype (BitString bSec) s * ∑' out, ν out * f s out) ≤ _
  calc ∑' s, PMF.uniformOfFintype (BitString bSec) s * ∑' out, ν out * f s out
      = ∑' out, ν out * ∑' s, PMF.uniformOfFintype (BitString bSec) s * f s out := by
        simp_rw [← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _
    _ ≤ ∑' out, ν out * ((qMax : ℝ≥0∞) * (2 ^ bSec : ℝ≥0∞)⁻¹ + (2 ^ bKc : ℝ≥0∞)⁻¹) := by
        refine PMF.tsum_mul_mono_support ν fun ⟨y, c⟩ hout => ?_
        have hlen : c.length ≤ qMax :=
          length_le_of_mem_runState_cachedSamplerOracle (valid := fun _ => true)
            (sampleReply := BitString.sampleList w) hQ (by
              change (y, c) ∈ (ProbComp.eval ((F.runState (roHandler w)).run [])).support
              simpa only [ProbOracleComp.eval_runState, eval_roHandler] using hout)
        dsimp only [f]
        cases hext : extract y with
        | none => simp
        | some p =>
          have hle := tag_match_prob_le_of_cache hoff p.2 (hinj y p.1 p.2 hext) c p.1
          rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat] at hle
          exact hle.trans (by gcongr)
    _ = (qMax : ℝ≥0∞) * (2 ^ bSec : ℝ≥0∞)⁻¹ + (2 ^ bKc : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]
/-- Polynomial-time view of a bit list as a fixed-width `BitString m`. -/
@[fun_prop] theorem computable_ofList {α : Type} {enc : α ↪ List Bool} (m : ℕ) {f : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun a => BitString.ofList m (f a)) enc (encBitString m) :=
  (ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsAppend hf (ComputableInPolyTime.const (List.replicate m false)))
    (ComputableInPolyTime.const m)).of_enc_eq fun a => by
    simp only [encBitString_apply, encBits_apply, BitString.ofFn_ofList_eq_take]
/-- Polynomial-time coordinatewise XOR (`+`) on `BitString m`. -/
@[fun_prop] theorem computable_bitString_add {α : Type} {enc : α ↪ List Bool} {m : ℕ}
    {f g : α → BitString m} (hf : ComputableInPolyTime f enc (encBitString m))
    (hg : ComputableInPolyTime g enc (encBitString m)) :
    ComputableInPolyTime (fun a => f a + g a) enc (encBitString m) := by
  have hf' : ComputableInPolyTime (List.ofFn ∘ f) enc encBits := hf.of_enc_eq fun _ => rfl
  have hg' : ComputableInPolyTime (List.ofFn ∘ g) enc encBits := hg.of_enc_eq fun _ => rfl
  refine (ComputableInPolyTime.bitsZipWithInput Bool.xor hf' hg').of_enc_eq fun a => ?_
  simp only [encBitString_apply, encBits_apply]
  apply List.ext_getElem (by
    simp only [Function.comp_apply, List.length_ofFn, List.length_zipWith, min_self])
  intro i hi _
  simp only [Function.comp_apply, List.getElem_zipWith, List.getElem_ofFn]
  rfl
/-- `sampleBits m` is uniform strict-PPT for any fixed bit-width `m`. -/
@[fun_prop] theorem isPPTOn_sampleBits {α : Type} {enc : α ↪ List Bool} (m : ℕ) :
    IsPPTOn enc (encBitString m) (fun _ : α => sampleBits m) :=
  (ComputableInPolyTime.const m).sampleList.map (by fun_prop)
/-- Uniform strict-PPT realization of running an oracle-PPT program against `roHandler w`. -/
theorem isPPTOn_runState_roHandler {Caller α β : Type}
    {input : Caller ↪ List Bool} {source : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → FunctionOracleComp Unit β} {prepare : Caller → α}
    {initial : Caller → List (List Bool × List Bool)} (w : ℕ)
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare input source)
    (hinitial : ComputableInPolyTime initial input (encMemoCache encBits encBits)) :
    IsPPTOn input (encProd output (encMemoCache encBits encBits)) (fun a =>
      ((program (prepare a)).runState (roHandler w)).run (initial a)) := by
  obtain ⟨cS, dS, hlenS⟩ := ((ComputableInPolyTime.const (encIn := input) w).sampleList).length_le
  refine hprogram.run_interpret_preprocess_of_cons_le (operationEncoding := encFinEnum Unit)
    (entryEncoding := encProd encBits encBits)
    (entryBound := fun a query => 2 * query.length + cS * ((input a).length + 1) ^ dS + 1)
    hprepare (isPPTOn_cachedSamplerOracle (valid := fun _ _ => true)
      (sampleReply := fun _ => BitString.sampleList w) (ComputableInPolyTime.const true)
      (ComputableInPolyTime.const w).sampleList (by polytime) (by polytime))
    hinitial (by growth_poly) fun a request cache result hresult => ?_
  simp only [roHandler, cachedSamplerOracle, ↓reduceIte, ProbComp.eval_memoize] at hresult
  rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hresult with ⟨_, heq⟩ | ⟨_, hval, heq⟩
  · exact Or.inl heq
  · have hlen := hlenS a result.1 hval
    exact Or.inr ⟨(request.2, result.1), heq, by enc_len at hlen ⊢⟩

/-! ### Section 4: OQUAKE Domain-Separated ROM Security and Certified Reductions -/
/-- Domain-separation tag for `H_T(effective_PRS, rho, r)` (§5). -/
def tagT : List Bool := [false, false]
/-- Domain-separation tag for `H_s(effective_PRS, rho, T)` (§5). -/
def tagS : List Bool := [false, true]
/-- Domain-separation tag for `H_sk(effective_PRS, s, T, rho, pk, ct, k)` (§5). -/
def tagSk : List Bool := [true, false]
/-- Input tuple `(effective_PRS, rho, val)` for `H_T` (`val = r`) and `H_s` (`val = T`). -/
structure OquakeFeistelQuery (bEprs bVal : ℕ) (Rho : Type) where
  /-- Effective password-related string. -/
  ePRS : BitString bEprs
  /-- Unmasked public-key seed `rho`. -/
  rho : Rho
  /-- Randomness `r` (`H_T`) or masked key share `T` (`H_s`). -/
  val : BitString bVal
/-- Input tuple for the `H_sk` oracle query `(effective_PRS, s, T, rho, pk, ct, k)`. -/
structure OquakeSkQuery (bEprs bR bT : ℕ) (PK CT K Rho : Type) where
  /-- Effective password-related string. -/
  ePRS : BitString bEprs
  /-- Initiator masked randomness `s`. -/
  s : BitString bR
  /-- Initiator masked public-key part `T`. -/
  T : BitString bT
  /-- Unmasked public-key seed `rho`. -/
  rho : Rho
  /-- Reconstructed public key `pk`. -/
  pk : PK
  /-- Responder KEM ciphertext `ct`. -/
  ct : CT
  /-- Encapsulated KEM shared secret `k`. -/
  k : K
/-- Passive eavesdropper transcript plus session key `(s, T, rho, ct, h, key)` (§5). -/
structure OquakeView (bR bT bKc bKey : ℕ) (CT Rho : Type) where
  /-- Initiator masked randomness `s`. -/
  s : BitString bR
  /-- Initiator masked public-key part `T`. -/
  T : BitString bT
  /-- Unmasked public-key seed `rho`. -/
  rho : Rho
  /-- Responder KEM ciphertext `ct`. -/
  ct : CT
  /-- Responder key-confirmation tag `h`. -/
  h : BitString bKc
  /-- Output session key `key`. -/
  key : BitString bKey
section EncodingsAndKeys
variable {bEprs bVal bR bT bKc bKey : ℕ} {PK CT K Rho : Type}
/-- Framed tuple encoding of `OquakeFeistelQuery`. -/
enc_structure encOquakeFeistelQuery (encRho : Rho ↪ List Bool) :
    OquakeFeistelQuery bEprs bVal Rho where
  ePRS : (encBitString bEprs), rho : encRho, val : (encBitString bVal)
/-- Framed tuple encoding of `OquakeSkQuery`. -/
enc_structure encOquakeSkQuery (encPK : PK ↪ List Bool) (encCT : CT ↪ List Bool)
    (encK : K ↪ List Bool) (encRho : Rho ↪ List Bool) :
    OquakeSkQuery bEprs bR bT PK CT K Rho where
  ePRS : (encBitString bEprs), s : (encBitString bR), T : (encBitString bT),
  rho : encRho, pk : encPK, ct : encCT, k : encK
/-- Framed tuple encoding of `OquakeView`. -/
enc_structure encOquakeView (encCT : CT ↪ List Bool) (encRho : Rho ↪ List Bool) :
    OquakeView bR bT bKc bKey CT Rho where
  s : (encBitString bR), T : (encBitString bT), rho : encRho,
  ct : encCT, h : (encBitString bKc), key : (encBitString bKey)
/-- Framed tuple encoding of `KEM.Challenge`. -/
enc_structure encKemChallenge (encPK : PK ↪ List Bool) (encCT : CT ↪ List Bool)
    (encK : K ↪ List Bool) : KEM.Challenge PK CT K where
  pk : encPK, ct : encCT, key : encK
/-- Domain-tagged `H_T` query word. -/
def oquakeTKey (encRho : Rho ↪ List Bool) (ePRS : BitString bEprs) (rho : Rho)
    (r : BitString bR) : List Bool := tagT ++ encOquakeFeistelQuery encRho ⟨ePRS, rho, r⟩
/-- Domain-tagged `H_s` query word. -/
def oquakeSKey (encRho : Rho ↪ List Bool) (ePRS : BitString bEprs) (rho : Rho)
    (T : BitString bT) : List Bool := tagS ++ encOquakeFeistelQuery encRho ⟨ePRS, rho, T⟩
/-- Domain-tagged `H_sk` query word. -/
def oquakeSkKey (encPK : PK ↪ List Bool) (encCT : CT ↪ List Bool) (encK : K ↪ List Bool)
    (encRho : Rho ↪ List Bool) (ePRS : BitString bEprs) (s : BitString bR) (T : BitString bT)
    (rho : Rho) (pk : PK) (ct : CT) (k : K) : List Bool :=
  tagSk ++ encOquakeSkQuery encPK encCT encK encRho ⟨ePRS, s, T, rho, pk, ct, k⟩
end EncodingsAndKeys

section PassiveSecurity
variable {bEprs bR bT bKc bKey w : ℕ} {PK SK CT K Rho : Type}
variable (S : SplittableKEM PK SK CT K (BitString bT) Rho)
variable (encPK : PK ↪ List Bool) (encCT : CT ↪ List Bool) (encK : K ↪ List Bool)
variable (encRho : Rho ↪ List Bool)
/-- Explicit KEM `IND-CPA` reduction for passive OQUAKE (§5). -/
noncomputable def oquakeIndDistinguisher
    (A : OquakeView bR bT bKc bKey CT Rho → FunctionOracleComp Unit Bool)
    (ch : KEM.Challenge PK CT K) : Experiment := do
  let r ← sampleBits bR; let rawT ← BitString.sampleList w; let rawS ← BitString.sampleList w
  let rawSk ← BitString.sampleList w; let ePRS ← sampleBits bEprs
  let T := (S.split ch.pk).1 + BitString.ofList bT rawT
  let s := r + BitString.ofList bR rawS
  let rho := (S.split ch.pk).2
  let initCache : List (List Bool × List Bool) :=
    [(oquakeSkKey encPK encCT encK encRho ePRS s T rho ch.pk ch.ct ch.key, rawSk),
     (oquakeSKey encRho ePRS rho T, rawS), (oquakeTKey encRho ePRS rho r, rawT)]
  let out ← ((A ⟨s, T, rho, ch.ct, BitString.ofList bKc rawSk,
    BitString.ofList bKey (rawSk.drop bKc)⟩).runState (roHandler w)).run initCache
  return out.1

/-- Real passive OQUAKE execution in the domain-separated lazy ROM (§5). -/
noncomputable def oquakeRealGame
    (A : OquakeView bR bT bKc bKey CT Rho → FunctionOracleComp Unit Bool) : Experiment := do
  let keys ← S.toKEM.keyGen
  let enc ← S.toKEM.encaps (S.combine (S.split keys.1))
  oquakeIndDistinguisher (bEprs := bEprs) (w := w) S encPK encCT encK encRho A
    ⟨keys.1, enc.1, enc.2⟩
/-- Explicit UPK reduction for passive OQUAKE (§5). -/
noncomputable def oquakeUpkDistinguisher
    (A : OquakeView bR bT bKc bKey CT Rho → FunctionOracleComp Unit Bool) (pk : PK) :
    Experiment := do
  let s ← sampleBits bR; let T ← sampleBits bT; let enc ← S.toKEM.encaps pk
  let h ← sampleBits bKc; let key ← sampleBits bKey
  let out ← ((A ⟨s, T, (S.split pk).2, enc.1, h, key⟩).runState (roHandler w)).run []
  return out.1
/-- Password-free ideal passive OQUAKE execution: draws `pk ← samplePK` and runs
`oquakeUpkDistinguisher`. -/
noncomputable def oquakeIdealGame (samplePK : ProbComp PK)
    (A : OquakeView bR bT bKc bKey CT Rho → FunctionOracleComp Unit Bool) : Experiment := do
  let pk ← samplePK
  oquakeUpkDistinguisher (w := w) S A pk

/-- Uniform strict-PPT certificate for `oquakeUpkDistinguisher`. -/
theorem isPPTOn_oquakeUpkDistinguisher
    (hsplit : ComputableInPolyTime (fun pk => (S.split pk).2) encPK encRho)
    (hencaps : IsPPTOn encPK (encProd encCT encK) S.toKEM.encaps)
    {A : OquakeView bR bT bKc bKey CT Rho → FunctionOracleComp Unit Bool}
    (hA : IsOraclePPTOn (encOquakeView encCT encRho) encBool A) :
    IsPPTOn encPK encBool (oquakeUpkDistinguisher (w := w) S A) := by
  have hrun : IsPPTOn (encOquakeView encCT encRho) encBool
      (fun v => Prod.fst <$> ((A v).runState (roHandler w)).run []) :=
    (isPPTOn_runState_roHandler w hA (by fun_prop) (ComputableInPolyTime.const [])).map
      (by fun_prop)
  have hview : IsPPTOn encPK (encOquakeView encCT encRho) (fun pk => do
      let s ← sampleBits bR; let T ← sampleBits bT; let enc ← S.toKEM.encaps pk
      let h ← sampleBits bKc; let key ← sampleBits bKey
      return ⟨s, T, (S.split pk).2, enc.1, h, key⟩) := by realize_ppt
  exact (hview.bind hrun).congr fun pk => by
    simp only [oquakeUpkDistinguisher, pmf_norm, PMF.map, Function.comp_def]
/-- Uniform strict-PPT certificate for `oquakeIndDistinguisher`. -/
theorem isPPTOn_oquakeIndDistinguisher
    (hsplit : ComputableInPolyTime S.split encPK (encProd (encBitString bT) encRho))
    {A : OquakeView bR bT bKc bKey CT Rho → FunctionOracleComp Unit Bool}
    (hA : IsOraclePPTOn (encOquakeView encCT encRho) encBool A) :
    IsPPTOn (encKemChallenge encPK encCT encK) encBool
      (oquakeIndDistinguisher (bEprs := bEprs) (w := w) S encPK encCT encK encRho A) := by
  have hrun : IsPPTOn (encProd (encOquakeView encCT encRho) (encMemoCache encBits encBits)) encBool
      (fun p => Prod.fst <$> ((A p.1).runState (roHandler w)).run p.2) :=
    (isPPTOn_runState_roHandler w hA (by fun_prop) (by fun_prop)).map (by fun_prop)
  have hprep : IsPPTOn (encKemChallenge encPK encCT encK)
      (encProd (encOquakeView encCT encRho) (encMemoCache encBits encBits)) (fun ch => do
        let r ← sampleBits bR; let rawT ← BitString.sampleList w; let rawS ← BitString.sampleList w
        let rawSk ← BitString.sampleList w; let ePRS ← sampleBits bEprs
        let T := (S.split ch.pk).1 + BitString.ofList bT rawT
        let s := r + BitString.ofList bR rawS; let rho := (S.split ch.pk).2
        return (⟨s, T, rho, ch.ct, BitString.ofList bKc rawSk,
          BitString.ofList bKey (rawSk.drop bKc)⟩,
          [(oquakeSkKey encPK encCT encK encRho ePRS s T rho ch.pk ch.ct ch.key, rawSk),
           (oquakeSKey encRho ePRS rho T, rawS), (oquakeTKey encRho ePRS rho r, rawT)])) := by
    realize_ppt [oquakeSkKey, oquakeSKey, oquakeTKey, tagSk, tagS, tagT]
  exact (hprep.bind hrun).congr fun ch => by
    simp only [oquakeIndDistinguisher, pmf_norm, PMF.map, Function.comp_def]

private noncomputable abbrev oquakeRun
    (A : OquakeView bR bT bKc bKey CT Rho → FunctionOracleComp Unit Bool)
    (s : BitString bR) (T : BitString bT) (rho : Rho) (ct : CT) (rawSk : List Bool)
    (c : List (List Bool × List Bool)) : Game :=
  (ProbOracleComp.runWith (roDistHandler w)
    (A ⟨s, T, rho, ct, BitString.ofList bKc rawSk, BitString.ofList bKey (rawSk.drop bKc)⟩) c).map
    Prod.fst

private noncomputable def oquakeCachedGame
    (A : OquakeView bR bT bKc bKey CT Rho → FunctionOracleComp Unit Bool)
    (mkCache : PK → BitString bEprs → BitString bR → List Bool → List Bool →
      List (List Bool × List Bool)) : Game :=
  (ProbComp.eval S.toKEM.keyGen).bind fun keys => (ProbComp.eval (S.toKEM.encaps keys.1)).bind
  fun enc => (PMF.uniformOfFintype (BitString bR)).bind fun r =>
  (BitString.uniformList w).bind fun rawT => (BitString.uniformList w).bind fun rawS =>
  (BitString.uniformList w).bind fun rawSk => (PMF.uniformOfFintype (BitString bEprs)).bind
  fun ePRS => oquakeRun (w := w) A (r + BitString.ofList bR rawS) ((S.split keys.1).1 +
    BitString.ofList bT rawT) (S.split keys.1).2 enc.1 rawSk (mkCache keys.1 ePRS r rawT rawS)
private abbrev oquakeSTCache (pk : PK) (ePRS : BitString bEprs) (r : BitString bR)
    (rawT rawS : List Bool) : List (List Bool × List Bool) :=
  [(oquakeSKey encRho ePRS (S.split pk).2 ((S.split pk).1 + BitString.ofList bT rawT), rawS),
   (oquakeTKey encRho ePRS (S.split pk).2 r, rawT)]
private theorem oquake_hop_drop_sk [Fintype K] [Nonempty K]
    {sampleKey : ProbComp K} (hsampleKey : ProbComp.eval sampleKey = PMF.uniformOfFintype K)
    (A : OquakeView bR bT bKc bKey CT Rho → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Game.advantage (ProbComp.eval (S.toKEM.cpaExperiment sampleKey
        (oquakeIndDistinguisher (bEprs := bEprs) (w := w) S encPK encCT encK encRho A) true))
      (oquakeCachedGame (bEprs := bEprs) (w := w) S A (oquakeSTCache S encRho)) ≤
      (qMax : ℝ≥0) / (Fintype.card K : ℝ≥0) := by
  rw [← Game.closeTo_iff_advantage_le, coe_nat_div_eq_mul_inv Fintype.card_ne_zero]
  simp only [KEM.cpaExperiment, oquakeIndDistinguisher, oquakeCachedGame, oquakeSTCache, oquakeRun,
    ↓reduceIte, hsampleKey, ProbOracleComp.eval_runState, eval_roHandler, eval_sampleBits,
    BitString.eval_sampleList, pmf_norm]
  peel_binds keys enc
  let body (r : BitString bR) (rawT rawS rawSk : List Bool) (ePRS : BitString bEprs) (k : K) :=
    oquakeRun (w := w) A (r + BitString.ofList bR rawS) ((S.split keys.1).1 +
      BitString.ofList bT rawT) (S.split keys.1).2 enc.1 rawSk ((oquakeSkKey encPK encCT encK
      encRho ePRS (r + BitString.ofList bR rawS) ((S.split keys.1).1 + BitString.ofList bT rawT)
      (S.split keys.1).2 keys.1 enc.1 k, rawSk) :: oquakeSTCache S encRho keys.1 ePRS r rawT rawS)
  let lhs := (PMF.uniformOfFintype K).bind fun k => (PMF.uniformOfFintype (BitString bR)).bind
    fun r => (BitString.uniformList w).bind fun rawT => (BitString.uniformList w).bind fun rawS =>
    (BitString.uniformList w).bind fun rawSk => (PMF.uniformOfFintype (BitString bEprs)).bind
    fun ePRS => body r rawT rawS rawSk ePRS k
  change CloseTo lhs _ _
  rw [show lhs = ((PMF.uniformOfFintype (BitString bR)).bind fun r => (BitString.uniformList w).bind
      fun rawT => (BitString.uniformList w).bind fun rawS => (BitString.uniformList w).bind
      fun rawSk => (PMF.uniformOfFintype (BitString bEprs)).bind fun ePRS =>
      (PMF.uniformOfFintype K).bind fun k => body r rawT rawS rawSk ePRS k) by pmf_swap]
  peel_binds r rawT rawS rawSk ePRS
  exact closeTo_drop_cache_entry w _ (fun _ _ h => congrArg OquakeSkQuery.k
    ((encOquakeSkQuery encPK encCT encK encRho).injective (List.append_cancel_left h))) _ _ _ (hQ _)
private theorem oquake_hop_drop_s_t
    (A : OquakeView bR bT bKc bKey CT Rho → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Game.advantage
      (oquakeCachedGame (bEprs := bEprs) (w := w) S A (oquakeSTCache S encRho))
      (oquakeCachedGame (bEprs := bEprs) (w := w) S A fun _ _ _ _ _ => []) ≤
      (qMax : ℝ≥0) / (2 ^ bEprs : ℝ≥0) := by
  rw [← Game.closeTo_iff_advantage_le, coe_nat_div_pow_eq_mul_inv]
  dsimp only [oquakeCachedGame, oquakeSTCache, oquakeRun]
  peel_binds keys enc r rawT rawS rawSk
  rw [PMF.bind_const]
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
    closeTo_drop_two_cache_entries (α := BitString bEprs) w
      (fun e =>
        oquakeSKey encRho e (S.split keys.1).2 ((S.split keys.1).1 + BitString.ofList bT rawT))
      (fun e => oquakeTKey encRho e (S.split keys.1).2 r)
      (fun _ _ he => congrArg OquakeFeistelQuery.ePRS
        ((encOquakeFeistelQuery encRho).injective (List.append_cancel_left he)))
      (fun _ _ he => congrArg OquakeFeistelQuery.ePRS
        ((encOquakeFeistelQuery encRho).injective (List.append_cancel_left he)))
      (fun _ _ he => by
        have ht := congrArg (List.take 2) he
        simp [oquakeSKey, oquakeTKey, tagS, tagT] at ht)
      rawS rawT _ (hQ _)
private theorem oquake_emptyRO_eq_upk_false (samplePK : ProbComp PK)
    (hbT : bT ≤ w) (hbR : bR ≤ w) (hbKcKey : bKc + bKey ≤ w)
    (A : OquakeView bR bT bKc bKey CT Rho → FunctionOracleComp Unit Bool) :
    oquakeCachedGame (bEprs := bEprs) (w := w) S A (fun _ _ _ _ _ => []) =
      ProbComp.eval
        (upkExperiment S.toKEM samplePK (oquakeUpkDistinguisher (w := w) S A) false) := by
  simp only [oquakeCachedGame, oquakeRun, upkExperiment, oquakeUpkDistinguisher, Bool.false_eq_true,
    ↓reduceIte, ProbOracleComp.eval_runState, eval_roHandler, eval_sampleBits, pmf_norm,
    PMF.bind_const]
  refine congrArg _ (funext fun keys => ?_)
  trans ((ProbComp.eval (S.toKEM.encaps keys.1)).bind fun enc =>
    ((PMF.uniformOfFintype (BitString bR)).bind fun r =>
      (PMF.uniformOfFintype (BitString bT)).bind fun tPad =>
      (PMF.uniformOfFintype (BitString bR)).map fun sPad =>
        feistelInitMsg (S.split keys.1).1 (S.split keys.1).2 r tPad sPad).bind fun msg =>
    ((BitString.uniformList w).map fun rawSk =>
      (BitString.ofList bKc rawSk, BitString.ofList bKey (rawSk.drop bKc))).bind fun hk =>
      (ProbOracleComp.runWith (roDistHandler w)
        (A ⟨msg.s, msg.T, msg.rho, enc.1, hk.1, hk.2⟩) []).map Prod.fst)
  · refine congrArg _ (funext fun enc => ?_)
    simp only [pmf_norm, feistelInitMsg]
    refine congrArg _ (funext fun r => ?_)
    rw [← map_ofList_uniformList hbT, PMF.bind_map]
    refine congrArg _ (funext fun rawT => ?_)
    dsimp only [Function.comp_apply]
    rw [← map_ofList_uniformList hbR, PMF.bind_map]
    simp only [Function.comp_def]
  · simp_rw [oquake_initMsg_uniform_of_uniform_pads, map_splitBits_uniformList hbKcKey]
    simp only [pmf_norm, PMF.map, Function.comp_def]
    pmf_swap

/-- **Passive eavesdropper & session-key indistinguishability for OQUAKE in the ROM** (§5, §A.2):
against any `qMax`-query passive adversary `A` without knowledge of uniform `effective_PRS`,
distinguishing real execution from password-free simulation + independent uniform session key has
advantage `≤ upkAdvantage + indCpaAdvantage + qMax / 2 ^ bEprs + qMax / |K|`. -/
theorem oquake_passive_keyInd_le [Fintype K] [Nonempty K] (samplePK : ProbComp PK)
    {sampleKey : ProbComp K} (hsampleKey : ProbComp.eval sampleKey = PMF.uniformOfFintype K)
    (hbT : bT ≤ w) (hbR : bR ≤ w) (hbKcKey : bKc + bKey ≤ w)
    (A : OquakeView bR bT bKc bKey CT Rho → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (oquakeRealGame (bEprs := bEprs) (w := w) S encPK encCT encK encRho A)
        (oquakeIdealGame (w := w) S samplePK A) ≤
      upkAdvantage S.toKEM samplePK (oquakeUpkDistinguisher (w := w) S A) +
        indCpaAdvantage S.toKEM sampleKey
          (oquakeIndDistinguisher (bEprs := bEprs) (w := w) S encPK encCT encK encRho A) +
        (qMax : ℝ≥0) / (2 ^ bEprs : ℝ≥0) + (qMax : ℝ≥0) / (Fintype.card K : ℝ≥0) := by
  let D := oquakeIndDistinguisher (bEprs := bEprs) (w := w) S encPK encCT encK encRho A
  let U := oquakeUpkDistinguisher (w := w) S A
  have h1 := oquake_hop_drop_sk (bEprs := bEprs) (w := w) S encPK encCT encK encRho hsampleKey A hQ
  have h2 := oquake_hop_drop_s_t (bEprs := bEprs) (w := w) S encRho A hQ
  have h3 := oquake_emptyRO_eq_upk_false (bEprs := bEprs) (w := w) S samplePK hbT hbR hbKcKey A
  simp only [Experiment.advantage, upkAdvantage, indCpaAdvantage,
    show ProbComp.eval (oquakeRealGame (bEprs := bEprs) (w := w) S encPK encCT encK encRho A) =
      ProbComp.eval (S.toKEM.cpaExperiment sampleKey D false) by
        simp only [KEM.cpaExperiment, oquakeRealGame, D, S.combine_split, Bool.false_eq_true,
          ↓reduceIte, pmf_norm],
    show ProbComp.eval (oquakeIdealGame (w := w) S samplePK A) =
      ProbComp.eval (upkExperiment S.toKEM samplePK U true) by
        simp only [oquakeIdealGame, upkExperiment, U, ↓reduceIte, pmf_norm]]
  let gReal := ProbComp.eval (S.toKEM.cpaExperiment sampleKey D false)
  let gIndT := ProbComp.eval (S.toKEM.cpaExperiment sampleKey D true)
  let gDropSk := oquakeCachedGame (bEprs := bEprs) (w := w) S A (oquakeSTCache S encRho)
  let gEmpty := oquakeCachedGame (bEprs := bEprs) (w := w) S A fun _ _ _ _ _ => []
  let gIdeal := ProbComp.eval (upkExperiment S.toKEM samplePK U true)
  rw [← h3, show Game.advantage gEmpty gIdeal + Game.advantage gReal gIndT +
      (qMax : ℝ≥0) / (2 ^ bEprs : ℝ≥0) + (qMax : ℝ≥0) / (Fintype.card K : ℝ≥0) =
      Game.advantage gReal gIndT + (qMax : ℝ≥0) / (Fintype.card K : ℝ≥0) +
      (qMax : ℝ≥0) / (2 ^ bEprs : ℝ≥0) + Game.advantage gEmpty gIdeal by ring]
  game_trans [gIndT, gDropSk, gEmpty] using [le_rfl, h1, h2, le_rfl]
/-- Specialization when `bR ≤ bEprs` (as in §A.2): gives the `qMax / 2 ^ bR` nonce-width bound
`upkAdvantage + indCpaAdvantage + qMax / 2 ^ bR + qMax / |K|`. -/
theorem oquake_passive_keyInd_le_of_le [Fintype K] [Nonempty K] (samplePK : ProbComp PK)
    {sampleKey : ProbComp K} (hsampleKey : ProbComp.eval sampleKey = PMF.uniformOfFintype K)
    (hbT : bT ≤ w) (hbR : bR ≤ w) (hbKcKey : bKc + bKey ≤ w) (hRle : bR ≤ bEprs)
    (A : OquakeView bR bT bKc bKey CT Rho → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (oquakeRealGame (bEprs := bEprs) (w := w) S encPK encCT encK encRho A)
        (oquakeIdealGame (w := w) S samplePK A) ≤
      upkAdvantage S.toKEM samplePK (oquakeUpkDistinguisher (w := w) S A) +
        indCpaAdvantage S.toKEM sampleKey
          (oquakeIndDistinguisher (bEprs := bEprs) (w := w) S encPK encCT encK encRho A) +
        (qMax : ℝ≥0) / (2 ^ bR : ℝ≥0) + (qMax : ℝ≥0) / (Fintype.card K : ℝ≥0) := by
  refine (oquake_passive_keyInd_le (bEprs := bEprs) (w := w) S encPK encCT encK encRho samplePK
    hsampleKey hbT hbR hbKcKey A hQ).trans ?_
  gcongr
  norm_num
end PassiveSecurity

/-! ### Section 5: `OQUAKE.Finish` Implicit Rejection and Responder-Tag Forgery Bound -/
/-- Output of `OQUAKE.Finish` (§5): session key and confirmation bit. -/
structure OquakeFinishResult (bKey : ℕ) where
  /-- Output session key (real key on match, fresh uniform key on rejection). -/
  key : BitString bKey
  /-- Whether decapsulation and confirmation-tag check both succeeded. -/
  accepted : Bool
section FinishAndForge
variable {bEprs bR bT bKc bKey w : ℕ} {PK SK CT K Rho : Type} (E : KEM PK SK CT K)
/-- `OQUAKE.Finish` (§5): rejects on `DecapsError` (`none`) or tag mismatch with uniform key. -/
noncomputable def oquakeFinish (sk : SK) (ct : CT) (h : BitString bKc) (rawSk : K → List Bool) :
    ProbComp (OquakeFinishResult bKey) :=
  match E.decaps sk ct with
  | none => (fun key => ⟨key, false⟩) <$> sampleBits bKey
  | some k =>
    let raw := rawSk k
    if h = BitString.ofList bKc raw then pure ⟨BitString.ofList bKey (raw.drop bKc), true⟩
    else (fun key => ⟨key, false⟩) <$> sampleBits bKey
/-- Whenever `oquakeFinish` rejects, the returned key is identically uniform on `BitString bKey`. -/
theorem oquakeFinish_reject_key_uniform (sk : SK) (ct : CT) (h : BitString bKc)
    (rawSk : K → List Bool)
    (hrej : ∀ k, E.decaps sk ct = some k → h ≠ BitString.ofList bKc (rawSk k)) :
    (ProbComp.eval (oquakeFinish (bKey := bKey) E sk ct h rawSk)).map OquakeFinishResult.key =
      PMF.uniformOfFintype (BitString bKey) := by
  unfold oquakeFinish
  cases hdec : E.decaps sk ct with
  | none =>
    simp only [ProbComp.eval_map, eval_sampleBits, PMF.map_comp]
    exact PMF.map_id _
  | some k =>
    simp only [hrej k hdec, ↓reduceIte, ProbComp.eval_map, eval_sampleBits, PMF.map_comp]
    exact PMF.map_id _
/-- Active responder-tag forgery experiment in the ROM (§5). -/
noncomputable def oquakeForgeGame (encPK : PK ↪ List Bool) (encCT : CT ↪ List Bool)
    (encK : K ↪ List Bool) (encRho : Rho ↪ List Bool) (pk : PK) (sk : SK) (s : BitString bR)
    (T : BitString bT) (rho : Rho) (F : FunctionOracleComp Unit (CT × BitString bKc)) : Game :=
  (PMF.uniformOfFintype (BitString bEprs)).bind fun ePRS =>
  (ProbOracleComp.runWith (roDistHandler w) F []).bind fun ((ct, h), cache) =>
  match E.decaps sk ct with
  | none => PMF.pure false
  | some k =>
    (roDistHandler w ((), oquakeSkKey encPK encCT encK encRho ePRS s T rho pk ct k) cache).map
      fun (raw, _) => decide (h = BitString.ofList bKc raw)
/-- Active responder-tag forgery bound (§5, §A.2): without knowing `effective_PRS`, any
`qMax`-query forger `F` passes confirmation with probability `≤ qMax / 2 ^ bEprs + 1 / 2 ^ bKc`. -/
theorem oquake_forged_confirm_prob_le (encPK : PK ↪ List Bool) (encCT : CT ↪ List Bool)
    (encK : K ↪ List Bool) (encRho : Rho ↪ List Bool) (hbKc : bKc ≤ w) (pk : PK) (sk : SK)
    (s : BitString bR) (T : BitString bT) (rho : Rho)
    (F : FunctionOracleComp Unit (CT × BitString bKc)) {qMax : ℕ} (hQ : F.IsQueryBounded qMax) :
    Game.succProbability (oquakeForgeGame (bEprs := bEprs) (w := w) E encPK encCT encK encRho
        pk sk s T rho F) ≤
      (qMax : ℝ≥0) / (2 ^ bEprs : ℝ≥0) + (2 ^ bKc : ℝ≥0)⁻¹ := by
  let ext (y : CT × BitString bKc) : Option (BitString bKc × (BitString bEprs → List Bool)) :=
    (E.decaps sk y.1).map fun k =>
      (y.2, fun ePRS => oquakeSkKey encPK encCT encK encRho ePRS s T rho pk y.1 k)
  refine le_of_eq_of_le (congrArg Game.succProbability ?_)
    (ro_forge_prob_le_of_injective (off := 0) (by simpa only [Nat.zero_add] using hbKc) F hQ ext ?_)
  · refine congrArg _ (funext fun ePRS => congrArg _ (funext fun ⟨⟨ct, h⟩, c⟩ => ?_))
    dsimp only [ext]
    cases E.decaps sk ct <;> simp only [Option.map_none, Option.map_some, List.drop_zero]
  · intro ⟨ct, h⟩ h' tgt hxt
    simp only [ext, Option.map_eq_some_iff] at hxt
    obtain ⟨k, _, hpair⟩ := hxt
    obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
    exact fun _ _ he => congrArg OquakeSkQuery.ePRS
      ((encOquakeSkQuery encPK encCT encK encRho).injective (List.append_cancel_left he))
/-- Exact 0-query responder-tag forgery bound: probability at most `(2 ^ bKc)⁻¹`. -/
theorem oquake_forged_confirm_prob_zero_query_le (encPK : PK ↪ List Bool) (encCT : CT ↪ List Bool)
    (encK : K ↪ List Bool) (encRho : Rho ↪ List Bool) (hbKc : bKc ≤ w) (pk : PK) (sk : SK)
    (s : BitString bR) (T : BitString bT) (rho : Rho) (F : ProbComp (CT × BitString bKc)) :
    Game.succProbability (oquakeForgeGame (bEprs := bEprs) (w := w) E encPK encCT encK encRho
        pk sk s T rho (ProbOracleComp.sample F)) ≤ (2 ^ bKc : ℝ≥0)⁻¹ := by
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    oquake_forged_confirm_prob_le (bEprs := bEprs) (w := w) E encPK encCT encK encRho hbKc
      pk sk s T rho (ProbOracleComp.sample F) (ProbOracleComp.IsQueryBounded.sample F)
end FinishAndForge

/-! ### Section 6: Concrete Non-Vacuity and Boundary Witnesses -/
section Witnesses
private noncomputable def toySplittableKEM :
    SplittableKEM (BitString 8 × BitString 8) Unit (BitString 8) (BitString 8)
      (BitString 8) (BitString 8) where
  toKEM :=
    { keyGen := do let ut ← sampleBits 8; let rho ← sampleBits 8; return ((ut, rho), ())
      encaps := fun _ => do let ct ← sampleBits 8; let k ← sampleBits 8; return (ct, k)
      decaps := fun _ ct => some ct }
  split := id; combine := id; combine_split _ := rfl; split_combine _ := rfl
private example :
    let enc8 := encBitString 8; let encPK := encProd enc8 enc8
    let z8 : BitString 8 := fun _ => false
    let samplePK : ProbComp (BitString 8 × BitString 8) :=
      do let ut ← sampleBits 8; let rho ← sampleBits 8; return (ut, rho)
    let A : OquakeView 8 8 8 8 (BitString 8) (BitString 8) → FunctionOracleComp Unit Bool :=
      fun _ => pure false
    Experiment.advantage
        (oquakeRealGame (bEprs := 8) (w := 16) toySplittableKEM encPK enc8 enc8 enc8 A)
        (oquakeIdealGame (w := 16) toySplittableKEM samplePK A) ≤
      ((1 : ℝ≥0) / (2 ^ 8 : ℝ≥0) + (1 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) ∧
    Game.succProbability (oquakeForgeGame (bEprs := 8) (w := 16) toySplittableKEM.toKEM
        encPK enc8 enc8 enc8 (z8, z8) () z8 z8 z8 (pure (z8, z8))) ≤
      (1 : ℝ≥0) / (2 ^ 8 : ℝ≥0) + (2 ^ 8 : ℝ≥0)⁻¹ ∧
    ((1 : ℝ≥0) / (2 ^ 8 : ℝ≥0) + (1 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) < 1 := by
  intro enc8 encPK z8 samplePK A
  have hbound := oquake_passive_keyInd_le (bEprs := 8) (w := 16) toySplittableKEM encPK enc8 enc8
    enc8 samplePK (eval_sampleBits 8) (by decide) (by decide) (by decide) A (fun _ => .pure false 1)
  have hupk : upkAdvantage toySplittableKEM.toKEM samplePK
      (oquakeUpkDistinguisher (w := 16) toySplittableKEM A) = 0 := by
    simp only [upkAdvantage, Experiment.advantage, upkExperiment, toySplittableKEM, samplePK,
      Bool.false_eq_true, ↓reduceIte, pmf_norm, Game.advantage_self]
  have hind : indCpaAdvantage toySplittableKEM.toKEM (sampleBits 8)
      (oquakeIndDistinguisher (bEprs := 8) (w := 16) toySplittableKEM encPK enc8 enc8 enc8 A) =
      0 := by
    simp only [indCpaAdvantage, Experiment.advantage, KEM.cpaExperiment, toySplittableKEM,
      Bool.false_eq_true, ↓reduceIte, eval_sampleBits, pmf_norm, PMF.bind_const,
      Game.advantage_self]
  have hf := oquake_forged_confirm_prob_le (bEprs := 8) (w := 16) toySplittableKEM.toKEM
    encPK enc8 enc8 enc8 (by decide) (z8, z8) () z8 z8 z8 (pure (z8, z8)) (.pure _ 1)
  rw [hupk, hind, zero_add, zero_add, BitString.card] at hbound
  exact ⟨by simpa only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hbound,
    by simpa only [Nat.cast_one] using hf, by norm_num⟩
private example (ut rho r tPad sPad : BitString 8) :
    (feistelRecover (feistelInitMsg ut rho r tPad sPad) sPad tPad).2 = ut := by
  simp only [feistelRecover_feistelInitMsg]
end Witnesses
end Cslib.Crypto.Protocols.PAKE.OQUAKE
