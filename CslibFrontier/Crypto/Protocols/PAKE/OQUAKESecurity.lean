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
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Splittable KEM (`BUA-sKEM`) and Uniform-`effective_PRS` OQUAKE 2-Round Feistel ROM Security

Original concrete single-session finite-type and lazy-ROM formalization of splittable KEMs and
2-round Feistel `OQUAKE` following `draft-vos-cfrg-pqpake.md` (commit `b07674277361`), §§4.1–4.2,
§6 (§§6.1–6.3), and §A.2. No mapping to numbered theorems of uninspected papers is claimed.

* **Scope:** Passive secrecy (`oquake_uniformEprs_passive_keyInd_le`) and active responder-tag
  forgery (`oquake_uniformEprs_forged_confirm_prob_le`) are proved under **uniform high-entropy
  `effective_PRS`** (matching Stage 2 of `CPaceOQUAKE` when Stage 1 supplies high-entropy
  `secret_context`). Standalone low-entropy-password OQUAKE (requiring `ANO` and online-guess
  accounting) and multi-session UC/QROM extraction remain open in `#18075`.
* `SplittableKEM` (`§§4.1–4.2`), `upkAdvantage`, and `indCpaAdvantage` over `Cslib.Crypto.KEM`.
* `feistelInitMsg`, `feistelRecover`, `feistelRecover_feistelInitMsg`, and
  `oquake_initMsg_uniform_of_uniform_pads`: 2-round Feistel inversion and uniformity (§§6.1–6.2).
* `oquake_uniformEprs_passive_keyInd_le`: passive ROM secrecy under uniform `effective_PRS`, with
  fixed-parameter `IsPPTOn` reduction certificates (`isPPTOn_oquakeUpkDistinguisher`,
  `isPPTOn_oquakeIndDistinguisher`).
* `oquakeFinish`, `oquakeFinish_reject_key_uniform`, `oquake_uniformEprs_forged_confirm_prob_le`:
  implicit rejection and active responder-tag forgery bound `qMax / 2 ^ bEprs + 1 / 2 ^ bKc`
  (§§6.1–6.3, §A.2).

## References
* `draft-vos-cfrg-pqpake.md` (commit `b07674277361`), §§4.1–4.2, §6 (§§6.1–6.3), §A.2.
* Background: `TEMPO`, `VJWYMS25`, `ABJ25` (all locators not verified).
-/

@[expose] public section
namespace Cslib.Crypto.Protocols.PAKE.OQUAKE
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: Splittable Binary KEM (`BUA-sKEM`, §§4.1–4.2) -/

/-- A splittable KEM (`BUA-sKEM`, §4.2) over `Cslib.Crypto.KEM` with `PK ≃ Ut × Rho`. -/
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

section BuaSkemGames
variable {PK SK CT K : Type} (E : KEM PK SK CT K)

/-- Uniform public key (UPK) experiment (§4.2). -/
def upkExperiment (samplePK : ProbComp PK) (D : PK → Experiment) (b : Bool) : Experiment := do
  let pk ← if b then samplePK else Prod.fst <$> E.keyGen
  D pk

/-- Concrete uniform public key (UPK) distinguishing advantage. -/
noncomputable abbrev upkAdvantage (samplePK : ProbComp PK) (D : PK → Experiment) : ℝ≥0 :=
  Experiment.advantage (upkExperiment E samplePK D false) (upkExperiment E samplePK D true)

/-- Concrete KEM `IND-CPA` advantage reusing `Cslib.Crypto.KEM.cpaExperiment` (§4.1). -/
noncomputable abbrev indCpaAdvantage (sampleKey : ProbComp K)
    (D : KEM.Challenge PK CT K → Experiment) : ℝ≥0 :=
  Experiment.advantage (E.cpaExperiment sampleKey D false) (E.cpaExperiment sampleKey D true)
end BuaSkemGames

/-! ### Section 2: 2-Round Feistel Masking and Uniformity (§§6.1–6.2) -/

/-- Initiator message `(s, T, rho)` of `OQUAKE.Init` (§6.1). -/
structure OquakeInitMsg (bR bT : ℕ) (Rho : Type) where
  /-- Masked randomness `s = r ⊕ H_s(..., T)`. -/
  s : BitString bR
  /-- Masked public-key share `T = ut ⊕ H_T(..., r)`. -/
  T : BitString bT
  /-- Unmasked public-key seed `rho`. -/
  rho : Rho
  deriving DecidableEq

/-- Two-round Feistel masking of `OQUAKE.Init` (§6.1): first `T = ut ⊕ hT r`, then
`s = r ⊕ hS T`. -/
def feistelInitMsg {bR bT : ℕ} {Rho : Type} (ut : BitString bT) (rho : Rho) (r : BitString bR)
    (hT : BitString bR → BitString bT) (hS : BitString bT → BitString bR) :
    OquakeInitMsg bR bT Rho :=
  let T := ut + hT r
  ⟨r + hS T, T, rho⟩

/-- Responder 2-round Feistel inversion of `OQUAKE.Respond` (§6.2): first `r = s ⊕ hS T`, then
`ut = T ⊕ hT r`. -/
def feistelRecover {bR bT : ℕ} {Rho : Type} (msg : OquakeInitMsg bR bT Rho)
    (hS : BitString bT → BitString bR) (hT : BitString bR → BitString bT) :
    BitString bR × BitString bT :=
  let r := msg.s + hS msg.T
  (r, msg.T + hT r)

/-- Exact round-trip inversion of 2-round Feistel masking (`OQUAKE.Respond` after `OQUAKE.Init`,
§§6.1–6.2). -/
@[simp, scoped grind =] theorem feistelRecover_feistelInitMsg {bR bT : ℕ} {Rho : Type}
    (ut : BitString bT) (rho : Rho) (r : BitString bR)
    (hT : BitString bR → BitString bT) (hS : BitString bT → BitString bR) :
    feistelRecover (feistelInitMsg ut rho r hT hS) hS hT = (r, ut) := by
  simp only [feistelRecover, feistelInitMsg, BitString.add_cancel_right]

/-- **Exact 2-round Feistel uniformity (§6.1):** under independent uniform masks `tPad, sPad`,
`(s, T, rho)` is identically `(U(BitString bR), U(BitString bT), rho)` independently of `ut`. -/
theorem oquake_initMsg_uniform_of_uniform_pads {bR bT : ℕ} {Rho : Type}
    (ut : BitString bT) (rho : Rho) (μR : PMF (BitString bR)) :
    (μR.bind fun r => (PMF.uniformOfFintype (BitString bT)).bind fun tPad =>
        (PMF.uniformOfFintype (BitString bR)).map fun sPad =>
          feistelInitMsg ut rho r (fun _ => tPad) (fun _ => sPad)) =
      (PMF.uniformOfFintype (BitString bR)).bind fun s =>
        (PMF.uniformOfFintype (BitString bT)).map fun T => ⟨s, T, rho⟩ := by
  trans (μR.bind fun _ => (PMF.uniformOfFintype (BitString bR)).bind fun s =>
      (PMF.uniformOfFintype (BitString bT)).map fun T => ⟨s, T, rho⟩)
  · refine congrArg _ (funext fun r => ?_)
    have hstep (tPad : BitString bT) :
        ((PMF.uniformOfFintype (BitString bR)).map fun sPad =>
            feistelInitMsg ut rho r (fun _ => tPad) (fun _ => sPad)) =
          (PMF.uniformOfFintype (BitString bR)).map fun s => ⟨s, ut + tPad, rho⟩ := by
      rw [show (fun sPad => feistelInitMsg ut rho r (fun _ => tPad) (fun _ => sPad)) =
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

private def cacheOfList (c : List (List Bool × List Bool)) :
    RandomOracle.Cache (fun _ : Unit × List Bool => List Bool) :=
  fun q => c.lookup q.2

private theorem runWith_roDistHandler_eq_answer (w : ℕ) {α : Type}
    (prog : FunctionOracleComp Unit α) (c : List (List Bool × List Bool)) :
    (ProbOracleComp.runWith (roDistHandler w) prog c).map Prod.fst =
      (ProbOracleComp.runWith
        (RandomOracle.answer fun _ : Unit × List Bool => BitString.uniformList w)
        prog (cacheOfList c)).map Prod.fst := by
  have hmap : (ProbOracleComp.runWith (roDistHandler w) prog c).map (Prod.map id cacheOfList) =
      ProbOracleComp.runWith
        (RandomOracle.answer fun _ : Unit × List Bool => BitString.uniformList w)
        prog (cacheOfList c) := by
    refine ProbOracleComp.runWith_map_state (roDistHandler w)
      (RandomOracle.answer fun _ : Unit × List Bool => BitString.uniformList w) cacheOfList
      (fun q cache => ?_) prog c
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
      simp only [pure, PMF.pure_map]
  have hfst : Prod.fst ∘ Prod.map (@id α) cacheOfList = Prod.fst := rfl
  simpa only [PMF.map_comp, hfst] using congrArg (PMF.map Prod.fst) hmap

private theorem toOuterMeasure_subsingleton_le {α : Type} [Fintype α] [Nonempty α]
    {S : Set α} (hS : S.Subsingleton) :
    (PMF.uniformOfFintype α).toOuterMeasure S ≤ (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rcases hS.eq_empty_or_singleton with rfl | ⟨a₀, rfl⟩
  · simp
  · rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]

private theorem toOuterMeasure_preimage_eq_le {α β : Type} [Fintype α] [Nonempty α]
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

private theorem tsum_avg_bind_le {α ι : Type} (ν : PMF α) (d : PMF ι) (f : ι → α → ℝ≥0∞)
    {B : ℝ≥0∞} (hf : ∀ i, ∑' a, ν a * f i a ≤ B) :
    ∑' a, ν a * (∑' i, d i * f i a) ≤ B := by
  calc _ = ∑' i, d i * ∑' a, ν a * f i a := by
        simp_rw [← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _
    _ ≤ ∑' i, d i * B := tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (hf i) zero_le
    _ = B := by rw [ENNReal.tsum_mul_right, d.tsum_coe, one_mul]

open Classical in
private theorem ro_bind_check_step_le {α β : Type} (w : ℕ)
    (init : α → List (List Bool × List Bool)) (check : α → β → List (List Bool × List Bool) → Game)
    (pred : List Bool → α → Prop) (hinit : ∀ a, ∀ e ∈ init a, pred e.1 a)
    (cont : List Bool → FunctionOracleComp Unit β) (xq : List Bool)
    (pre : List (List Bool × List Bool)) (a : α) :
    let g (p : List (List Bool × List Bool)) (v : List Bool) : ℝ≥0∞ :=
      if ∃ e ∈ p, pred e.1 a then (0 : ℝ≥0∞)
      else ((ProbOracleComp.runWith (roDistHandler w) (cont v) (p ++ init a)).bind
        fun (y, c) => check a y c) true
    (if ∃ e ∈ pre, pred e.1 a then (0 : ℝ≥0∞)
      else ((ProbOracleComp.runWith (roDistHandler w)
        (OracleComp.query (.inr ((), xq)) >>= cont) (pre ++ init a)).bind
        fun (y, c) => check a y c) true) ≤
      (if pred xq a then (1 : ℝ≥0∞) else 0) +
        match pre.lookup xq with
        | some v => g pre v
        | none => ∑' v, BitString.uniformList w v * g ((xq, v) :: pre) v := by
  intro g
  by_cases hpre : ∃ e ∈ pre, pred e.1 a
  · simp [hpre]
  · by_cases hhit : pred xq a
    · simp only [hpre, hhit, ↓reduceIte]
      exact (PMF.coe_le_one _ _).trans le_self_add
    · simp only [hpre, hhit, ↓reduceIte, zero_add]
      have hlki : (init a).lookup xq = none :=
        List.lookup_eq_none_iff.2 fun e he => bne_iff_ne.2 fun hxq => hhit (hxq ▸ hinit a e he)
      have hlk : (pre ++ init a).lookup xq = pre.lookup xq := by
        rw [List.lookup_append, hlki, Option.or_none]
      change ((ProbOracleComp.runWith (roDistHandler w) (ProbOracleComp.query ((), xq) >>= cont)
        (pre ++ init a)).bind fun (y, c) => check a y c) true ≤ _
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind,
        roDistHandler]
      cases hl : pre.lookup xq with
      | some v =>
        rw [Cslib.memoize_of_some _ _ _ v (hlk.trans hl)]
        simp only [g, hpre, ↓reduceIte, pmf_norm, le_rfl]
      | none =>
        rw [Cslib.memoize_of_none _ _ _ (hlk.trans hl)]
        simp only [pmf_norm, PMF.bind_apply]
        exact tsum_le_tsum fun v => by
          have hcons : ¬ ∃ e ∈ (xq, v) :: pre, pred e.1 a := by
            rintro ⟨e, he, hp⟩
            rcases List.mem_cons.mp he with rfl | he'
            · exact hhit hp
            · exact hpre ⟨e, he', hp⟩
          simp only [g, hcons, ↓reduceIte, List.cons_append, PMF.bind_apply, le_rfl]

open Classical in
private theorem ro_bind_check_le_with_init_aux {α β : Type} [Fintype α] [Nonempty α] (w : ℕ)
    (init : α → List (List Bool × List Bool)) (check : α → β → List (List Bool × List Bool) → Game)
    (pred : List Bool → α → Prop) (hsub : ∀ k, {a : α | pred k a}.Subsingleton)
    (hinit : ∀ a, ∀ e ∈ init a, pred e.1 a) {p₀ : ℝ≥0∞}
    (hmiss : ∀ a y pre, (∀ e ∈ pre, ¬ pred e.1 a) → check a y (pre ++ init a) true ≤ p₀)
    {prog : FunctionOracleComp Unit β} {qMax : ℕ} (hQ : prog.IsQueryBounded qMax)
    (pre : List (List Bool × List Bool)) :
    ∑' a, PMF.uniformOfFintype α a *
      (if ∃ e ∈ pre, pred e.1 a then (0 : ℝ≥0∞)
       else ((ProbOracleComp.runWith (roDistHandler w) prog (pre ++ init a)).bind
         fun (y, c) => check a y c) true) ≤
      (qMax : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ + p₀ := by
  induction hQ generalizing pre with
  | pure y n =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
    calc _ ≤ ∑' a, PMF.uniformOfFintype α a * p₀ := tsum_le_tsum fun a =>
            mul_le_mul_of_nonneg_left (by
              split_ifs with h
              · exact zero_le
              · exact hmiss a y pre fun e he hp => h ⟨e, he, hp⟩) zero_le
      _ = p₀ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ _ := le_add_self
  | liftBind q cont k _ ih =>
    rcases q with n | ⟨⟨⟩, xq⟩
    · simp only [Sum.elim_inl, add_zero]
      rw [← ProbOracleComp.sample_unifFin]
      refine (tsum_congr fun a => ?_).trans_le
        (tsum_avg_bind_le (PMF.uniformOfFintype α) (ProbComp.eval (ProbComp.unifFin n)) _
          fun i => ih i pre)
      by_cases h : ∃ e ∈ pre, pred e.1 a
      · simp [h]
      · simp only [h, ↓reduceIte, ProbOracleComp.runWith_sample_bind, PMF.bind_bind, PMF.bind_apply]
    · simp only [Sum.elim_inr]
      let g (p : List (List Bool × List Bool)) (v : List Bool) (a : α) : ℝ≥0∞ :=
        if ∃ e ∈ p, pred e.1 a then (0 : ℝ≥0∞)
        else ((ProbOracleComp.runWith (roDistHandler w) (cont v) (p ++ init a)).bind
          fun (y, c) => check a y c) true
      let tail (a : α) : ℝ≥0∞ := match pre.lookup xq with
        | some v => g pre v a
        | none => ∑' v, BitString.uniformList w v * g ((xq, v) :: pre) v a
      have htail : ∑' a, PMF.uniformOfFintype α a * tail a ≤
          (k : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ + p₀ := by
        cases hl : pre.lookup xq with
        | some v => simpa only [tail, hl, g] using ih v pre
        | none =>
          simpa only [tail, hl] using tsum_avg_bind_le (PMF.uniformOfFintype α)
            (BitString.uniformList w) (fun v a => g ((xq, v) :: pre) v a)
            fun v => ih v ((xq, v) :: pre)
      have hhit : ∑' a, PMF.uniformOfFintype α a * (if pred xq a then (1 : ℝ≥0∞) else 0) ≤
          (Fintype.card α : ℝ≥0∞)⁻¹ := by
        have heq : (∑' a, PMF.uniformOfFintype α a * (if pred xq a then (1 : ℝ≥0∞) else 0)) =
            (PMF.uniformOfFintype α).toOuterMeasure {a | pred xq a} := by
          simp only [PMF.toOuterMeasure_apply, Set.indicator, Set.mem_ofPred_eq]
          exact tsum_congr fun a => by split_ifs <;> simp
        exact heq.trans_le (toOuterMeasure_subsingleton_le (hsub xq))
      calc _ ≤ ∑' a, (PMF.uniformOfFintype α a * (if pred xq a then (1 : ℝ≥0∞) else 0) +
              PMF.uniformOfFintype α a * tail a) := tsum_le_tsum fun a => by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left
              (ro_bind_check_step_le w init check pred hinit cont xq pre a) zero_le
        _ ≤ (Fintype.card α : ℝ≥0∞)⁻¹ + ((k : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ + p₀) := by
            rw [tsum_add]
            exact add_le_add hhit htail
        _ = ((k + 1 : ℕ) : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ + p₀ := by
            rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc,
              add_comm (Fintype.card α : ℝ≥0∞)⁻¹]

/-- Forgery/postprocessing bound in the lazy ROM with secret-keyed initial entries `init a`: if
every entry of `init a` satisfies `pred · a`, each key satisfies `pred` for at most one `a : α`,
and `check a y (pre ++ init a)` accepts with probability `≤ p₀` whenever no entry of `pre` satisfies
`pred · a`, then running a `qMax`-query program from `init a` and applying `check a` accepts with
probability `≤ qMax / |α| + p₀`. -/
theorem ro_bind_check_le_with_init {α β : Type} [Fintype α] [Nonempty α] (w : ℕ)
    (init : α → List (List Bool × List Bool)) (check : α → β → List (List Bool × List Bool) → Game)
    (pred : List Bool → α → Prop) (hsub : ∀ k, {a : α | pred k a}.Subsingleton)
    (hinit : ∀ a, ∀ e ∈ init a, pred e.1 a) {p₀ : ℝ≥0∞}
    (hmiss : ∀ a y pre, (∀ e ∈ pre, ¬ pred e.1 a) → check a y (pre ++ init a) true ≤ p₀)
    (prog : FunctionOracleComp Unit β) {qMax : ℕ} (hQ : prog.IsQueryBounded qMax) :
    ((PMF.uniformOfFintype α).bind fun a =>
      (ProbOracleComp.runWith (roDistHandler w) prog (init a)).bind fun (y, c) => check a y c)
        true ≤ (qMax : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ + p₀ := by
  simpa only [PMF.bind_apply, List.not_mem_nil, false_and, exists_false, ↓reduceIte,
    List.nil_append] using
    ro_bind_check_le_with_init_aux w init check pred hsub hinit hmiss hQ []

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

/-- Fixed-parameter strict-PPT certificate for `sampleBits m`. -/
@[fun_prop] theorem isPPTOn_sampleBits {α : Type} {enc : α ↪ List Bool} (m : ℕ) :
    IsPPTOn enc (encBitString m) (fun _ : α => sampleBits m) :=
  (ComputableInPolyTime.const m).sampleList.map (by fun_prop)

/-- Fixed-parameter strict-PPT realization of running an oracle-PPT program against `roHandler w`.
-/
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

/-! ### Section 4: Uniform-`effective_PRS` Passive OQUAKE ROM Security (§6, §A.2) -/

/-- Domain-separation tag for `H_T(effective_PRS, rho, r)` (§6.1). -/
def tagT : List Bool := [false, false]
/-- Domain-separation tag for `H_s(effective_PRS, rho, T)` (§6.1). -/
def tagS : List Bool := [false, true]
/-- Domain-separation tag for `H_sk(effective_PRS, s, T, rho, pk, ct, k)` (§§6.2–6.3). -/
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

/-- Passive eavesdropper transcript plus session key `(s, T, rho, ct, h, key)` (§6). -/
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

/-- Explicit KEM `IND-CPA` reduction for passive OQUAKE under uniform `effective_PRS` (§6),
forming the initiator message directly via `feistelInitMsg`. -/
noncomputable def oquakeIndDistinguisher
    (A : OquakeView bR bT bKc bKey CT Rho → FunctionOracleComp Unit Bool)
    (ch : KEM.Challenge PK CT K) : Experiment := do
  let r ← sampleBits bR; let rawT ← BitString.sampleList w; let rawS ← BitString.sampleList w
  let rawSk ← BitString.sampleList w; let ePRS ← sampleBits bEprs
  let msg := feistelInitMsg (S.split ch.pk).1 (S.split ch.pk).2 r
    (fun _ => BitString.ofList bT rawT) (fun _ => BitString.ofList bR rawS)
  let initCache : List (List Bool × List Bool) :=
    [(oquakeSkKey encPK encCT encK encRho ePRS msg.s msg.T msg.rho ch.pk ch.ct ch.key, rawSk),
     (oquakeSKey encRho ePRS msg.rho msg.T, rawS), (oquakeTKey encRho ePRS msg.rho r, rawT)]
  let out ← ((A ⟨msg.s, msg.T, msg.rho, ch.ct, BitString.ofList bKc rawSk,
    BitString.ofList bKey (rawSk.drop bKc)⟩).runState (roHandler w)).run initCache
  return out.1

/-- Real passive OQUAKE execution under uniform `effective_PRS` in the domain-separated lazy ROM
(§6). -/
noncomputable def oquakeRealGame
    (A : OquakeView bR bT bKc bKey CT Rho → FunctionOracleComp Unit Bool) : Experiment := do
  let keys ← S.toKEM.keyGen
  let enc ← S.toKEM.encaps (S.combine (S.split keys.1))
  oquakeIndDistinguisher (bEprs := bEprs) (w := w) S encPK encCT encK encRho A
    ⟨keys.1, enc.1, enc.2⟩

/-- Explicit UPK reduction for passive OQUAKE (§6). -/
noncomputable def oquakeUpkDistinguisher
    (A : OquakeView bR bT bKc bKey CT Rho → FunctionOracleComp Unit Bool) (pk : PK) :
    Experiment := do
  let s ← sampleBits bR; let T ← sampleBits bT; let enc ← S.toKEM.encaps pk
  let h ← sampleBits bKc; let key ← sampleBits bKey
  let out ← ((A ⟨s, T, (S.split pk).2, enc.1, h, key⟩).runState (roHandler w)).run []
  return out.1

/-- Password-free ideal passive OQUAKE execution: draws `pk ← samplePK` and runs
`oquakeUpkDistinguisher` (representing uniform-public-key simulation when `samplePK` is uniform
on `PK`). -/
noncomputable def oquakeIdealGame (samplePK : ProbComp PK)
    (A : OquakeView bR bT bKc bKey CT Rho → FunctionOracleComp Unit Bool) : Experiment := do
  let pk ← samplePK
  oquakeUpkDistinguisher (w := w) S A pk

/-- Fixed-parameter strict-PPT (`IsPPTOn`) certificate for `oquakeUpkDistinguisher` (at fixed bit
widths; family-uniform lifting over a security parameter `n : ℕ` is tracked in `#18075`). -/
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

/-- Fixed-parameter strict-PPT (`IsPPTOn`) certificate for `oquakeIndDistinguisher` (at fixed bit
widths; family-uniform lifting over a security parameter `n : ℕ` is tracked in `#18075`). -/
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
        let s := r + BitString.ofList bR rawS
        return (⟨s, T, (S.split ch.pk).2, ch.ct, BitString.ofList bKc rawSk,
          BitString.ofList bKey (rawSk.drop bKc)⟩,
          [(oquakeSkKey encPK encCT encK encRho ePRS s T (S.split ch.pk).2 ch.pk ch.ct ch.key,
            rawSk),
           (oquakeSKey encRho ePRS (S.split ch.pk).2 T, rawS),
           (oquakeTKey encRho ePRS (S.split ch.pk).2 r, rawT)])) :=
    by realize_ppt [oquakeSkKey, oquakeSKey, oquakeTKey, tagSk, tagS, tagT]
  exact (hprep.bind hrun).congr fun ch => by
    simp only [oquakeIndDistinguisher, feistelInitMsg, pmf_norm, PMF.map, Function.comp_def]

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
  simp only [KEM.cpaExperiment, oquakeIndDistinguisher, feistelInitMsg, oquakeCachedGame,
    oquakeSTCache, oquakeRun, ↓reduceIte, hsampleKey, ProbOracleComp.eval_runState, eval_roHandler,
    eval_sampleBits, BitString.eval_sampleList, pmf_norm]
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
        feistelInitMsg (S.split keys.1).1 (S.split keys.1).2 r (fun _ => tPad)
          (fun _ => sPad)).bind fun msg =>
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

/-- **Passive ROM session-key secrecy for OQUAKE under uniform high-entropy `effective_PRS`** (§6,
§A.2): against any `qMax`-query passive adversary `A` without knowledge of uniform `effective_PRS`
(as in Stage 2 of `CPaceOQUAKE`), distinguishing `oquakeRealGame` from `oquakeIdealGame` (which
models uniform-public-key simulation when `samplePK` is uniform on `PK`) has advantage
`≤ upkAdvantage + indCpaAdvantage + qMax / 2 ^ bEprs + qMax / |K|`. Standalone low-entropy-password
OQUAKE remains open in `#18075`. -/
theorem oquake_uniformEprs_passive_keyInd_le [Fintype K] [Nonempty K] (samplePK : ProbComp PK)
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
end PassiveSecurity

/-! ### Section 5: `OQUAKE.Finish` Rejection & Responder-Tag Forgery (§§6.1–6.3, §A.2) -/

/-- Instrumented output of `OQUAKE.Finish` (§6.3): the protocol itself intentionally returns only
`key` (omitting any acceptance flag so callers cannot distinguish failure from a random fallback
key); `accepted` is a proof-only instrumentation bit recording whether decapsulation and tag check
both succeeded. -/
structure OquakeFinishResult (bKey : ℕ) where
  /-- Output session key (real key on match, fresh uniform fallback key on rejection). -/
  key : BitString bKey
  /-- Proof-only instrumentation bit (not returned by §6.3 `OQUAKE.Finish`). -/
  accepted : Bool

section FinishAndForge
variable {bEprs bR bT bKc bKey w : ℕ} {PK SK CT K Rho : Type}

/-- `OQUAKE.Finish` (§6.3): rejects on `DecapsError` (`none`) or tag mismatch with a fresh uniform
key. -/
noncomputable def oquakeFinish (E : KEM PK SK CT K) (sk : SK) (ct : CT) (h : BitString bKc)
    (rawSk : K → List Bool) : ProbComp (OquakeFinishResult bKey) :=
  match E.decaps sk ct with
  | none => (fun key => ⟨key, false⟩) <$> sampleBits bKey
  | some k =>
    let raw := rawSk k
    if h = BitString.ofList bKc raw then pure ⟨BitString.ofList bKey (raw.drop bKc), true⟩
    else (fun key => ⟨key, false⟩) <$> sampleBits bKey

/-- Whenever `oquakeFinish` rejects, the returned key is identically uniform on `BitString bKey`. -/
theorem oquakeFinish_reject_key_uniform (E : KEM PK SK CT K) (sk : SK) (ct : CT)
    (h : BitString bKc) (rawSk : K → List Bool)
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

private theorem eval_oquakeFinish_accepted (E : KEM PK SK CT K) (sk : SK) (ct : CT)
    (h : BitString bKc) (rawSk : K → List Bool) :
    (ProbComp.eval (oquakeFinish (bKey := bKey) E sk ct h rawSk)).map
        OquakeFinishResult.accepted =
      match E.decaps sk ct with
      | none => PMF.pure false
      | some k => PMF.pure (decide (h = BitString.ofList bKc (rawSk k))) := by
  unfold oquakeFinish
  cases hdec : E.decaps sk ct with
  | none =>
    simp only [ProbComp.eval_map, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind,
      PMF.bind_const]
  | some k =>
    by_cases heq : h = BitString.ofList bKc (rawSk k)
    · simp [heq]
    · simp only [heq, ↓reduceIte, decide_false, ProbComp.eval_map, PMF.map, Function.comp_def,
        PMF.bind_bind, PMF.pure_bind, PMF.bind_const]

/-- Active responder-tag forgery experiment under uniform high-entropy `effective_PRS` (§§6.1–6.3):
the initiator runs `OQUAKE.Init` (`feistelInitMsg` with `H_T`/`H_s` cached in the lazy ROM), sends
`msg = (s, T, rho)` to `F`, and runs `oquakeFinish` on `F`'s reply `(ct, h)` against the updated RO
cache; `F` wins iff `OquakeFinishResult.accepted = true`. -/
noncomputable def oquakeForgeGame (S : SplittableKEM PK SK CT K (BitString bT) Rho)
    (encPK : PK ↪ List Bool) (encCT : CT ↪ List Bool) (encK : K ↪ List Bool)
    (encRho : Rho ↪ List Bool) (pk : PK) (sk : SK)
    (F : OquakeInitMsg bR bT Rho → FunctionOracleComp Unit (CT × BitString bKc)) : Game :=
  (PMF.uniformOfFintype (BitString bEprs)).bind fun ePRS =>
  (PMF.uniformOfFintype (BitString bR)).bind fun r =>
  (BitString.uniformList w).bind fun rawT => (BitString.uniformList w).bind fun rawS =>
  let msg := feistelInitMsg (S.split pk).1 (S.split pk).2 r
    (fun _ => BitString.ofList bT rawT) (fun _ => BitString.ofList bR rawS)
  let initCache : List (List Bool × List Bool) :=
    [(oquakeSKey encRho ePRS msg.rho msg.T, rawS), (oquakeTKey encRho ePRS msg.rho r, rawT)]
  (ProbOracleComp.runWith (roDistHandler w) (F msg) initCache).bind fun ((ct, h), cache) =>
  match S.toKEM.decaps sk ct with
  | none => (ProbComp.eval (oquakeFinish (bKey := 0) S.toKEM sk ct h fun _ => [])).map
      OquakeFinishResult.accepted
  | some k =>
    (roDistHandler w ((), oquakeSkKey encPK encCT encK encRho ePRS msg.s msg.T msg.rho pk ct k)
      cache).bind fun (raw, _) =>
      (ProbComp.eval (oquakeFinish (bKey := 0) S.toKEM sk ct h fun _ => raw)).map
        OquakeFinishResult.accepted

private theorem oquakeForge_pred_subsingleton (encPK : PK ↪ List Bool) (encCT : CT ↪ List Bool)
    (encK : K ↪ List Bool) (encRho : Rho ↪ List Bool) (msg : OquakeInitMsg bR bT Rho)
    (r : BitString bR) (pk : PK) (key : List Bool) :
    {ePRS : BitString bEprs |
      key = oquakeSKey encRho ePRS msg.rho msg.T ∨
      key = oquakeTKey encRho ePRS msg.rho r ∨
      ∃ ct' k', key = oquakeSkKey encPK encCT encK encRho ePRS msg.s msg.T msg.rho pk ct' k'
    }.Subsingleton := by
  rintro e₁ (h₁ | h₁ | ⟨_, _, h₁⟩) e₂ (h₂ | h₂ | ⟨_, _, h₂⟩) <;>
    have h12 := h₁.symm.trans h₂
  · exact congrArg OquakeFeistelQuery.ePRS
      ((encOquakeFeistelQuery encRho).injective (List.append_cancel_left h12))
  · simp [oquakeSKey, oquakeTKey, tagS, tagT] at h12
  · simp [oquakeSKey, oquakeSkKey, tagS, tagSk] at h12
  · simp [oquakeTKey, oquakeSKey, tagT, tagS] at h12
  · exact congrArg OquakeFeistelQuery.ePRS
      ((encOquakeFeistelQuery encRho).injective (List.append_cancel_left h12))
  · simp [oquakeTKey, oquakeSkKey, tagT, tagSk] at h12
  · simp [oquakeSkKey, oquakeSKey, tagSk, tagS] at h12
  · simp [oquakeSkKey, oquakeTKey, tagSk, tagT] at h12
  · exact congrArg OquakeSkQuery.ePRS
      ((encOquakeSkQuery encPK encCT encK encRho).injective (List.append_cancel_left h12))

private theorem oquakeForge_fixed_le (S : SplittableKEM PK SK CT K (BitString bT) Rho)
    (encPK : PK ↪ List Bool) (encCT : CT ↪ List Bool) (encK : K ↪ List Bool)
    (encRho : Rho ↪ List Bool) (hbKc : bKc ≤ w) (pk : PK) (sk : SK)
    (r : BitString bR) (rawT rawS : List Bool)
    (F : OquakeInitMsg bR bT Rho → FunctionOracleComp Unit (CT × BitString bKc))
    {qMax : ℕ} (hQ : ∀ m, (F m).IsQueryBounded qMax) :
    let msg := feistelInitMsg (S.split pk).1 (S.split pk).2 r
      (fun _ => BitString.ofList bT rawT) (fun _ => BitString.ofList bR rawS)
    ((PMF.uniformOfFintype (BitString bEprs)).bind fun ePRS =>
      let initCache := [(oquakeSKey encRho ePRS msg.rho msg.T, rawS),
        (oquakeTKey encRho ePRS msg.rho r, rawT)]
      (ProbOracleComp.runWith (roDistHandler w) (F msg) initCache).bind fun ((ct, h), cache) =>
        match S.toKEM.decaps sk ct with
        | none => PMF.pure false
        | some k =>
          (roDistHandler w ((), oquakeSkKey encPK encCT encK encRho ePRS msg.s msg.T msg.rho pk ct
            k) cache).map fun (raw, _) => decide (h = BitString.ofList bKc raw)) true ≤
      (qMax : ℝ≥0∞) * (2 ^ bEprs : ℝ≥0∞)⁻¹ + (2 ^ bKc : ℝ≥0∞)⁻¹ := by
  intro msg
  let pred (key : List Bool) (ePRS : BitString bEprs) : Prop :=
    key = oquakeSKey encRho ePRS msg.rho msg.T ∨
    key = oquakeTKey encRho ePRS msg.rho r ∨
    ∃ ct' k', key = oquakeSkKey encPK encCT encK encRho ePRS msg.s msg.T msg.rho pk ct' k'
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
    ro_bind_check_le_with_init (α := BitString bEprs) w
      (fun ePRS => [(oquakeSKey encRho ePRS msg.rho msg.T, rawS),
        (oquakeTKey encRho ePRS msg.rho r, rawT)])
      (fun ePRS (y : CT × BitString bKc) c => match S.toKEM.decaps sk y.1 with
        | none => PMF.pure false
        | some k => (roDistHandler w ((), oquakeSkKey encPK encCT encK encRho ePRS msg.s msg.T
            msg.rho pk y.1 k) c).map fun (raw, _) => decide (y.2 = BitString.ofList bKc raw))
      pred (oquakeForge_pred_subsingleton encPK encCT encK encRho msg r pk)
      (fun ePRS e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))
      (fun ePRS ⟨ct, h⟩ pre hpre => by
        cases S.toKEM.decaps sk ct with
        | none => simp
        | some k =>
          have hlkP : pre.lookup (oquakeSkKey encPK encCT encK encRho ePRS msg.s msg.T msg.rho pk
              ct k) = none :=
            List.lookup_eq_none_iff.2 fun e he => bne_iff_ne.2 fun hq =>
              hpre e he (Or.inr (Or.inr ⟨ct, k, hq.symm⟩))
          have hlkI : [(oquakeSKey encRho ePRS msg.rho msg.T, rawS),
              (oquakeTKey encRho ePRS msg.rho r, rawT)].lookup
              (oquakeSkKey encPK encCT encK encRho ePRS msg.s msg.T msg.rho pk ct k) = none :=
            List.lookup_eq_none_iff.2 fun e he => bne_iff_ne.2 fun hq => by
              have h1 := congrArg (List.take 2) hq
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl <;>
                simp [oquakeSkKey, oquakeSKey, oquakeTKey, tagSk, tagS, tagT] at h1
          have hlk : (pre ++ [(oquakeSKey encRho ePRS msg.rho msg.T, rawS),
              (oquakeTKey encRho ePRS msg.rho r, rawT)]).lookup
              (oquakeSkKey encPK encCT encK encRho ePRS msg.s msg.T msg.rho pk ct k) = none := by
            rw [List.lookup_append, hlkP, hlkI, Option.none_or]
          dsimp only [roDistHandler]
          rw [Cslib.memoize_of_none _ _ _ hlk]
          simp only [pmf_norm]
          change ((BitString.uniformList w).map
            ((fun x => decide (h = x)) ∘ BitString.ofList bKc)) true ≤ _
          rw [← PMF.map_comp, map_ofList_uniformList hbKc, PMF.map_apply, tsum_eq_single h]
          · simp [PMF.uniformOfFintype_apply]
          · intro x hx
            simp [Ne.symm hx])
      (F msg) (hQ msg)

/-- **Active responder-tag forgery bound under uniform high-entropy `effective_PRS`** (§§6.1–6.3,
§A.2): against any `qMax`-query active forger `F` observing the real `OQUAKE.Init` message
`(s, T, rho)` with cached `H_T`/`H_s` entries, passing `oquakeFinish`'s confirmation check succeeds
with probability `≤ qMax / 2 ^ bEprs + 1 / 2 ^ bKc`. Standalone low-entropy-password OQUAKE remains
open in `#18075`. -/
theorem oquake_uniformEprs_forged_confirm_prob_le (S : SplittableKEM PK SK CT K (BitString bT) Rho)
    (encPK : PK ↪ List Bool) (encCT : CT ↪ List Bool) (encK : K ↪ List Bool)
    (encRho : Rho ↪ List Bool) (hbKc : bKc ≤ w) (pk : PK) (sk : SK)
    (F : OquakeInitMsg bR bT Rho → FunctionOracleComp Unit (CT × BitString bKc))
    {qMax : ℕ} (hQ : ∀ m, (F m).IsQueryBounded qMax) :
    Game.succProbability (oquakeForgeGame (bEprs := bEprs) (w := w) S encPK encCT encK encRho
        pk sk F) ≤
      (qMax : ℝ≥0) / (2 ^ bEprs : ℝ≥0) + (2 ^ bKc : ℝ≥0)⁻¹ := by
  have hg : oquakeForgeGame (bEprs := bEprs) (w := w) S encPK encCT encK encRho pk sk F =
      (PMF.uniformOfFintype (BitString bR)).bind fun r =>
      (BitString.uniformList w).bind fun rawT => (BitString.uniformList w).bind fun rawS =>
      (PMF.uniformOfFintype (BitString bEprs)).bind fun ePRS =>
      let msg := feistelInitMsg (S.split pk).1 (S.split pk).2 r
        (fun _ => BitString.ofList bT rawT) (fun _ => BitString.ofList bR rawS)
      let initCache := [(oquakeSKey encRho ePRS msg.rho msg.T, rawS),
        (oquakeTKey encRho ePRS msg.rho r, rawT)]
      (ProbOracleComp.runWith (roDistHandler w) (F msg) initCache).bind fun ((ct, h), cache) =>
        match S.toKEM.decaps sk ct with
        | none => PMF.pure false
        | some k =>
          (roDistHandler w ((), oquakeSkKey encPK encCT encK encRho ePRS msg.s msg.T msg.rho pk ct
            k) cache).map fun (raw, _) => decide (h = BitString.ofList bKc raw) := by
    have hfin (ct : CT) (h : BitString bKc) (raw : List Bool) (k : K)
        (hdec : S.toKEM.decaps sk ct = some k) :
        (ProbComp.eval (oquakeFinish (bKey := 0) S.toKEM sk ct h fun _ => raw)).map
          OquakeFinishResult.accepted = PMF.pure (decide (h = BitString.ofList bKc raw)) := by
      rw [eval_oquakeFinish_accepted, hdec]
    have hnone (ct : CT) (h : BitString bKc) (hdec : S.toKEM.decaps sk ct = none) :
        (ProbComp.eval (oquakeFinish (bKey := 0) S.toKEM sk ct h fun _ => [])).map
          OquakeFinishResult.accepted = PMF.pure false := by
      rw [eval_oquakeFinish_accepted, hdec]
    unfold oquakeForgeGame
    trans ((PMF.uniformOfFintype (BitString bEprs)).bind fun ePRS =>
      (PMF.uniformOfFintype (BitString bR)).bind fun r =>
      (BitString.uniformList w).bind fun rawT => (BitString.uniformList w).bind fun rawS =>
      let msg := feistelInitMsg (S.split pk).1 (S.split pk).2 r
        (fun _ => BitString.ofList bT rawT) (fun _ => BitString.ofList bR rawS)
      let initCache := [(oquakeSKey encRho ePRS msg.rho msg.T, rawS),
        (oquakeTKey encRho ePRS msg.rho r, rawT)]
      (ProbOracleComp.runWith (roDistHandler w) (F msg) initCache).bind fun ((ct, h), cache) =>
        match S.toKEM.decaps sk ct with
        | none => PMF.pure false
        | some k =>
          (roDistHandler w ((), oquakeSkKey encPK encCT encK encRho ePRS msg.s msg.T msg.rho pk ct
            k) cache).map fun (raw, _) => decide (h = BitString.ofList bKc raw))
    · refine congrArg _ (funext fun ePRS => congrArg _ (funext fun r =>
        congrArg _ (funext fun rawT => congrArg _ (funext fun rawS => ?_))))
      dsimp only
      refine congrArg _ (funext fun ⟨⟨ct, h⟩, cache⟩ => ?_)
      cases hdec : S.toKEM.decaps sk ct with
      | none => exact hnone ct h hdec
      | some k =>
        simp only [PMF.map, Function.comp_def]
        exact congrArg _ (funext fun ⟨raw, _⟩ => hfin ct h raw k hdec)
    · pmf_swap
  refine ENNReal.coe_le_coe.mp ?_
  rw [Game.coe_succProbability_ennreal, ENNReal.coe_add, coe_nat_div_pow_eq_mul_inv,
    ENNReal.coe_inv (pow_ne_zero bKc two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat, hg]
  simp only [PMF.bind_apply]
  refine (tsum_le_tsum fun r => mul_le_mul_of_nonneg_left (tsum_le_tsum fun rawT =>
    mul_le_mul_of_nonneg_left (tsum_le_tsum fun rawS => mul_le_mul_of_nonneg_left
      (oquakeForge_fixed_le S encPK encCT encK encRho hbKc pk sk r rawT rawS F hQ) zero_le)
      zero_le) zero_le).trans_eq ?_
  simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
end FinishAndForge

/-! ### Section 6: Concrete Non-Vacuity Witnesses -/
section Witnesses
private noncomputable def toySplittableKEM :
    SplittableKEM (BitString 8 × BitString 8) Unit (BitString 8) (BitString 8)
      (BitString 8) (BitString 8) where
  toKEM :=
    { keyGen := do let ut ← sampleBits 8; let rho ← sampleBits 8; return ((ut, rho), ())
      encaps := fun _ => do let k ← sampleBits 8; return (k, k)
      decaps := fun _ ct => some ct }
  split := id; combine := id; combine_split _ := rfl; split_combine _ := rfl

private example :
    let enc8 := encBitString 8; let encPK := encProd enc8 enc8
    let z8 : BitString 8 := fun _ => false
    let samplePK : ProbComp (BitString 8 × BitString 8) :=
      do let ut ← sampleBits 8; let rho ← sampleBits 8; return (ut, rho)
    let A1 : OquakeView 8 8 8 8 (BitString 8) (BitString 8) → FunctionOracleComp Unit Bool :=
      fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure false
    let F1 : OquakeInitMsg 8 8 (BitString 8) →
        FunctionOracleComp Unit (BitString 8 × BitString 8) :=
      fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure (z8, z8)
    Experiment.advantage
        (oquakeRealGame (bEprs := 8) (w := 16) toySplittableKEM encPK enc8 enc8 enc8 A1)
        (oquakeIdealGame (w := 16) toySplittableKEM samplePK A1) ≤
      ((1 : ℝ≥0) / (2 ^ 8 : ℝ≥0) + (1 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) ∧
    Game.succProbability (oquakeForgeGame (bEprs := 8) (w := 16) toySplittableKEM
        encPK enc8 enc8 enc8 (z8, z8) () F1) ≤
      (1 : ℝ≥0) / (2 ^ 8 : ℝ≥0) + (2 ^ 8 : ℝ≥0)⁻¹ ∧
    ((1 : ℝ≥0) / (2 ^ 8 : ℝ≥0) + (1 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) < 1 := by
  intro enc8 encPK z8 samplePK A1 F1
  have hQ1 : ∀ v, (A1 v).IsQueryBounded 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure false 0
  have hQF1 : ∀ m, (F1 m).IsQueryBounded 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure (z8, z8) 0
  have hbound := oquake_uniformEprs_passive_keyInd_le (bEprs := 8) (w := 16) toySplittableKEM
    encPK enc8 enc8 enc8 samplePK (eval_sampleBits 8) (by decide) (by decide) (by decide) A1 hQ1
  have hupk : upkAdvantage toySplittableKEM.toKEM samplePK
      (oquakeUpkDistinguisher (w := 16) toySplittableKEM A1) = 0 := by
    simp only [upkAdvantage, Experiment.advantage, upkExperiment, toySplittableKEM, samplePK,
      Bool.false_eq_true, ↓reduceIte, pmf_norm, Game.advantage_self]
  have hind : indCpaAdvantage toySplittableKEM.toKEM (sampleBits 8)
      (oquakeIndDistinguisher (bEprs := 8) (w := 16) toySplittableKEM encPK enc8 enc8 enc8 A1) =
      0 := by
    simp only [indCpaAdvantage, Experiment.advantage, KEM.cpaExperiment, toySplittableKEM,
      oquakeIndDistinguisher, A1, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.eval_runState,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      eval_roHandler, pmf_norm, PMF.bind_const, Game.advantage_self]
  have hf := oquake_uniformEprs_forged_confirm_prob_le (bEprs := 8) (w := 16) toySplittableKEM
    encPK enc8 enc8 enc8 (by decide) (z8, z8) () F1 hQF1
  rw [hupk, hind, zero_add, zero_add, BitString.card] at hbound
  exact ⟨by simpa only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hbound,
    by simpa only [Nat.cast_one] using hf, by norm_num⟩

private example :
    let enc8 := encBitString 8; let encPK := encProd enc8 enc8
    let A0 : OquakeView 8 8 8 8 (BitString 8) (BitString 8) → FunctionOracleComp Unit Bool :=
      fun _ => pure false
    IsPPTOn (encKemChallenge encPK enc8 enc8) encBool
      (oquakeIndDistinguisher (bEprs := 8) (w := 16) toySplittableKEM encPK enc8 enc8 enc8 A0) :=
  isPPTOn_oquakeIndDistinguisher toySplittableKEM (encProd (encBitString 8) (encBitString 8))
    (encBitString 8) (encBitString 8) (encBitString 8)
    (by
      change ComputableInPolyTime (fun x => x) _ _
      fun_prop)
    ((ComputableInPolyTime.const false).isOraclePPTOn)

private example (ut rho r : BitString 8) (hT hS : BitString 8 → BitString 8) :
    feistelRecover (feistelInitMsg ut rho r hT hS) hS hT = (r, ut) := by
  simp only [feistelRecover_feistelInitMsg]
end Witnesses
end Cslib.Crypto.Protocols.PAKE.OQUAKE
