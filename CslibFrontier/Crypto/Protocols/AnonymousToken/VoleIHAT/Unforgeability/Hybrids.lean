/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Unforgeability.Interface
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Ring

/-!
# VOLE-IHAT Unforgeability: Shared `PMF` Helpers, Game `G_2`, and `G_0` to `G_2` Reduction

Provides shared `PMF` expectation helpers, the relational good-until-bad coupling lemma
`runWith_tsum_le_of_rel`, Game `G_2` (`Def2G2State`, `def2G2Handler`, `def2G2Game`), and the
two-hop `G_0 -> G_1 -> G_2` reduction (`def2G0_to_g2_le`).
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.VoleIHAT.Internal

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.AnonymousToken.VoleVitH
open scoped ENNReal NNReal

/-! ### Shared `PMF` Expectation and Relational-Coupling Helpers -/

section Helpers

lemma tsum_bind_mul {α β : Type*} (μ : PMF α) (f : α → PMF β) (g : β → ℝ≥0∞) :
    (∑' y, (μ.bind f) y * g y) = ∑' x, μ x * ∑' y, f x y * g y := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [tsum_comm]
  exact tsum_congr fun _ => ENNReal.tsum_mul_left

lemma tsum_map_mul {α β : Type*} (μ : PMF α) (f : α → β) (g : β → ℝ≥0∞) :
    (∑' y, (μ.map f) y * g y) = ∑' x, μ x * g (f x) := by
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  exact tsum_congr fun x => by simp

lemma toOuterMeasure_le_of_support {α : Type} {p : PMF α} {S T : Set α}
    (h : ∀ x ∈ p.support, x ∈ S → x ∈ T) : p.toOuterMeasure S ≤ p.toOuterMeasure T := by
  simp_rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
  refine Cslib.Probability.PMF.tsum_mul_mono_support p fun x hx => ?_
  by_cases hs : x ∈ S
  · simp [Set.indicator_of_mem hs, Set.indicator_of_mem (h x hx hs)]
  · simp [Set.indicator_of_notMem hs]

lemma map_decide_mem_apply_true {α : Type*} (μ : PMF α) (S : Set α) [DecidablePred (· ∈ S)] :
    (μ.map fun x => decide (x ∈ S)) true = μ.toOuterMeasure S := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1
  ext x
  simp

lemma tsum_swap_outer1 {ι α : Type*} (w : ι → ℝ≥0∞) (u : α → ℝ≥0∞) (f : ι → α → ℝ≥0∞) :
    (∑' k, w k * ∑' a, u a * f k a) = ∑' a, u a * ∑' k, w k * f k a := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _

lemma tsum_swap_outer3 {ι α β γ : Type*} (w : ι → ℝ≥0∞) (u : α → ℝ≥0∞) (v : β → ℝ≥0∞)
    (r : α → β → γ → ℝ≥0∞) (f : ι → α → β → γ → ℝ≥0∞) :
    (∑' k, w k * ∑' a, u a * ∑' b, v b * ∑' c, r a b c * f k a b c) =
      ∑' a, u a * ∑' b, v b * ∑' c, r a b c * ∑' k, w k * f k a b c := by
  rw [tsum_swap_outer1]
  refine tsum_congr fun a => congrArg _ ?_
  rw [tsum_swap_outer1]
  exact tsum_congr fun b => congrArg _ (tsum_swap_outer1 w (r a b) (fun k c => f k a b c))

lemma tsum_sampleVoleOracles_mul {Key ComDigest Salt Context Target Nullifier : Type} {maxCtr : ℕ}
    [Fintype Key] [DecidableEq Key] [Fintype ComDigest] [DecidableEq ComDigest] [Nonempty ComDigest]
    [Fintype Salt] [DecidableEq Salt] [Fintype Context] [DecidableEq Context]
    [Fintype Target] [Nonempty Target] [Fintype Nullifier] [Nonempty Nullifier]
    (f : VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr → ℝ≥0∞) :
    (∑' tbl, ProbComp.eval (sampleVoleOracles Key ComDigest Salt Context Target Nullifier maxCtr)
        tbl * f tbl) =
    ∑' com : Key → ComDigest, PMF.uniformOfFintype _ com *
      ∑' tag : ComDigest × Salt × Context → Target, PMF.uniformOfFintype _ tag *
        ∑' deriveFin : Key × Context × Fin maxCtr → Nullifier,
          PMF.uniformOfFintype _ deriveFin * f ⟨com, tag, deriveFin⟩ := by
  rw [eval_sampleVoleOracles_eq, tsum_bind_mul]
  refine tsum_congr fun _ => congrArg _ ?_
  rw [tsum_bind_mul]
  exact tsum_congr fun _ => congrArg _ (tsum_map_mul _ _ _)

/-- Combined relational good-until-bad and per-query additive-loss inequality for `runWith`. -/
private lemma runWith_tsum_le_of_rel {Q α S₁ S₂ : Type} {R : Q → Type}
    (h₁ : (q : Q) → S₁ → PMF (R q × S₁)) (h₂ : (q : Q) → S₂ → PMF (R q × S₂))
    (Good : S₁ → S₂ → Prop) (bad₂ : S₂ → Prop) (cost : Q → ℕ) (δ : ℝ≥0∞)
    (hmono : ∀ q s₂ r s₂', bad₂ s₂ → (r, s₂') ∈ (h₂ q s₂).support → bad₂ s₂')
    (hstep : ∀ q s₁ s₂, Good s₁ s₂ → ¬ bad₂ s₂ →
      (∀ r s₂', (r, s₂') ∈ (h₂ q s₂).support → bad₂ s₂') ∨
      ∀ (G₁ : R q × S₁ → ℝ≥0∞) (G₂ : R q × S₂ → ℝ≥0∞), (∀ x, G₁ x ≤ 1) →
        (∀ r s₁' s₂', Good s₁' s₂' → G₁ (r, s₁') ≤ G₂ (r, s₂')) →
        (∑' x, h₁ q s₁ x * G₁ x) ≤ (∑' y, h₂ q s₂ y * G₂ y) + cost q * δ)
    {prog : ProbOracleComp R α} {k : ℕ}
    (hk : IsCostBounded (Sum.elim (fun _ => 0) cost) prog k)
    {s₁ : S₁} {s₂ : S₂} (hG : Good s₁ s₂)
    (F₁ : α × S₁ → ℝ≥0∞) (F₂ : α × S₂ → ℝ≥0∞)
    (hF₁ : ∀ x, F₁ x ≤ 1) (hFG : ∀ a s₁' s₂', Good s₁' s₂' → F₁ (a, s₁') ≤ F₂ (a, s₂')) :
    (∑' x, ProbOracleComp.runWith h₁ prog s₁ x * F₁ x) ≤
      (∑' y, ProbOracleComp.runWith h₂ prog s₂ y * F₂ y) +
      (ProbOracleComp.runWith h₂ prog s₂).toOuterMeasure {y | bad₂ y.2} + k * δ := by
  have hle1 : ∀ μ : PMF (α × S₁), (∑' x, μ x * F₁ x) ≤ 1 :=
    fun μ => Cslib.Probability.PMF.tsum_mul_le_of_forall_le μ hF₁
  have hbad_one : ∀ (p : ProbOracleComp R α) s, bad₂ s →
      (ProbOracleComp.runWith h₂ p s).toOuterMeasure {y | bad₂ y.2} = 1 := fun p s hs => by
    have hinv := ProbOracleComp.runWith_invariant h₂ bad₂
      (fun q st hst a st' => hmono q st a st' hst) p s hs
    rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    exact Cslib.Probability.PMF.tsum_mul_eq_const_of_support _ fun y hy =>
      Set.indicator_of_mem (show y ∈ {y | bad₂ y.2} from hinv y.1 y.2 hy) _
  induction hk generalizing s₁ s₂ with
  | pure a k =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
    exact ((hFG a s₁ s₂ hG).trans le_self_add).trans le_self_add
  | liftBind op cont a _ ih =>
    rcases op with m | q
    · simp only [Sum.elim_inl, Nat.add_zero]
      rw [← ProbOracleComp.sample_unifFin, ProbOracleComp.runWith_sample_bind,
        ProbOracleComp.runWith_sample_bind, PMF.toOuterMeasure_bind_apply, tsum_bind_mul,
        tsum_bind_mul]
      refine (tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (ih i hG) zero_le).trans_eq ?_
      simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    · by_cases hb : bad₂ s₂
      · exact (hle1 _).trans_eq (hbad_one _ s₂ hb).symm |>.trans (le_add_self.trans le_self_add)
      · simp only [Sum.elim_inr]
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
          show OracleComp.query (Sum.inr q) = ProbOracleComp.query q from rfl,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_query, PMF.toOuterMeasure_bind_apply]
        rcases hstep q s₁ s₂ hG hb with hall | hrel
        · have h1 := Cslib.Probability.PMF.tsum_mul_eq_const_of_support (h₂ q s₂)
            (f := fun y => (ProbOracleComp.runWith h₂ (cont y.1) y.2).toOuterMeasure {z | bad₂ z.2})
            fun y hy => hbad_one (cont y.1) y.2 (hall y.1 y.2 hy)
          exact (hle1 _).trans_eq h1.symm |>.trans (le_add_self.trans le_self_add)
        · rw [tsum_bind_mul]
          refine (hrel (fun x => ∑' z, ProbOracleComp.runWith h₁ (cont x.1) x.2 z * F₁ z)
            (fun y => (∑' z, ProbOracleComp.runWith h₂ (cont y.1) y.2 z * F₂ z) +
              (ProbOracleComp.runWith h₂ (cont y.1) y.2).toOuterMeasure {z | bad₂ z.2} + a * δ)
            (fun _ => hle1 _) fun r _ _ hG' => ih r hG').trans_eq ?_
          simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
            ← tsum_bind_mul, Nat.cast_add]
          ring

/-- Patch `tA.deriveFin` on `range keys` using `tH.deriveFin`. -/
private noncomputable def patchDeriveTables {Key ComDigest Salt Context Target Nullifier : Type}
    {qHon maxCtr : ℕ} (keys : Fin qHon → Key)
    (tA tH : VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr) :
    VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr where
  com := tA.com
  tag := tA.tag
  deriveFin := fun (k, ctx, ctr) =>
    open Classical in
    if ∃ j : Fin qHon, keys j = k then tH.deriveFin (k, ctx, ctr) else tA.deriveFin (k, ctx, ctr)

private lemma eval_patchDeriveTables_eq {Key ComDigest Salt Context Target Nullifier : Type}
    [Fintype Key] [DecidableEq Key] [Fintype ComDigest] [DecidableEq ComDigest] [Nonempty ComDigest]
    [Fintype Salt] [DecidableEq Salt] [Fintype Context] [DecidableEq Context]
    [Fintype Target] [Nonempty Target] [Fintype Nullifier] [Nonempty Nullifier]
    {qHon : ℕ} (keys : Fin qHon → Key) (maxCtr : ℕ) :
    ((ProbComp.eval (sampleVoleOracles Key ComDigest Salt Context Target Nullifier maxCtr)).bind
      fun tA =>
        (ProbComp.eval (sampleVoleOracles Key ComDigest Salt Context Target Nullifier maxCtr)).map
          fun tH => patchDeriveTables keys tA tH) =
      ProbComp.eval (sampleVoleOracles Key ComDigest Salt Context Target Nullifier maxCtr) := by
  classical
  let D := Key × Context × Fin maxCtr → Nullifier
  let swapD : D × D → D × D := fun (dA, dH) =>
    (fun (k, ctx, ctr) =>
        if ∃ j : Fin qHon, keys j = k then dH (k, ctx, ctr) else dA (k, ctx, ctr),
     fun (k, ctx, ctr) =>
        if ∃ j : Fin qHon, keys j = k then dA (k, ctx, ctr) else dH (k, ctx, ctr))
  let e : D × D ≃ D × D := (show Function.Involutive swapD from fun ⟨_, _⟩ => by
    ext ⟨_, _, _⟩ <;> (
      dsimp only [swapD]
      split_ifs <;> rfl)).toPerm
  have hD := Cslib.Probability.PMF.uniformOfFintype_bind_map_fst_equiv e
  simp only [eval_sampleVoleOracles_eq, pmf_norm, PMF.map_comp, Function.comp_def,
    patchDeriveTables]
  refine PMF.bind_congr_on_support _ _ _ fun com _ =>
    PMF.bind_congr_on_support _ _ _ fun tag _ => ?_
  have hconst : ∀ dA : D,
      ((PMF.uniformOfFintype (Key → ComDigest)).bind fun _ =>
        (PMF.uniformOfFintype (ComDigest × Salt × Context → Target)).bind fun _ =>
          (PMF.uniformOfFintype D).map fun dH => VoleOracleTables.mk com tag (e (dA, dH)).1) =
      ((PMF.uniformOfFintype D).map fun dH => (e (dA, dH)).1).map (VoleOracleTables.mk com tag) :=
    fun _ => by
      simp only [PMF.bind_const, PMF.map_comp]
      rfl
  refine (PMF.bind_congr_on_support _ _ _ fun dA _ => hconst dA).trans ?_
  rw [← PMF.map_bind, hD]

/-- Single-entry prefix-hit union bound from balanced key-prefix cardinality. -/
private lemma toOuterMeasure_prefixHit_uniform_le {Key Prefix : Type}
    [Fintype Key] [Nonempty Key] [Fintype Prefix] [Nonempty Prefix] [DecidableEq Prefix]
    (prefixOfKey : Key → Prefix)
    (hPreBal : ∀ wHat : Prefix,
      (Finset.univ.filter fun k : Key => prefixOfKey k = wHat).card * Fintype.card Prefix ≤
        Fintype.card Key)
    {qHon : ℕ} (owners : List ℕ) (hOwners : ∀ o ∈ owners, o < qHon)
    (guesses : List (ℕ × Prefix)) :
    (PMF.uniformOfFintype (Fin qHon → Key)).toOuterMeasure
      {keys | PrefixHit (owners.map fun o =>
        if hlt : o < qHon then prefixOfKey (keys ⟨o, hlt⟩)
        else prefixOfKey (Classical.arbitrary Key)) guesses} ≤
      (guesses.length : ℝ≥0∞) * (Fintype.card Prefix : ℝ≥0∞)⁻¹ := by
  classical
  let fPre (keys : Fin qHon → Key) := owners.map fun o =>
    if hlt : o < qHon then prefixOfKey (keys ⟨o, hlt⟩)
    else prefixOfKey (Classical.arbitrary Key)
  rw [show {keys : Fin qHon → Key | PrefixHit (fPre keys) guesses} =
      {keys | guesses.any (fun g => decide ((fPre keys)[g.1]? = some g.2)) = true} from
    Set.ext fun _ => by simp [PrefixHit]]
  refine Cslib.Probability.PMF.toOuterMeasure_any_le _ guesses
    (fun g keys => decide ((fPre keys)[g.1]? = some g.2)) fun g _ => ?_
  have hKne : (Fintype.card Key : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hPne : (Fintype.card Prefix : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  cases ho : owners[g.1]? with
  | none => simp [fPre, List.getElem?_map, ho]
  | some o =>
    have hlt : o < qHon := hOwners o (List.mem_of_getElem? ho)
    rw [show {keys : Fin qHon → Key | decide ((fPre keys)[g.1]? = some g.2) = true} =
          (fun keys => keys ⟨o, hlt⟩) ⁻¹' {k | prefixOfKey k = g.2} from
        Set.ext fun _ => by simp [fPre, List.getElem?_map, ho, hlt],
      ← PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin qHon => Key) ⟨o, hlt⟩,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv,
      ENNReal.div_le_iff_le_mul (Or.inl hKne) (Or.inl (ENNReal.natCast_ne_top _)),
      mul_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl hPne) (Or.inl (ENNReal.natCast_ne_top _))]
    simpa only [Set.mem_ofPred_eq] using
      (show ((Finset.univ.filter fun k : Key => prefixOfKey k = g.2).card : ℝ≥0∞) *
        (Fintype.card Prefix : ℝ≥0∞) ≤ (Fintype.card Key : ℝ≥0∞) by exact_mod_cast hPreBal g.2)

end Helpers

/-! ### Game `G_2` Definitions and `G_0` to `G_2` Hybrid Reduction -/

section G0ToG2Proofs

variable {PK SK Target Preimage Key Prefix ComDigest Salt Context Challenge Nullifier Proof
  HQ HOut SimState : Type}

local notation "VParams" =>
  VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ HOut
local notation "VInst" => RedeemInstance PK Context Challenge Nullifier
local notation "VWit" => RedeemWitness Key Preimage ComDigest Salt
local notation "VSim" => ProbPrefixSim VInst Prefix Proof HQ HOut SimState
local notation "VVer" => VInst → Proof → OracleComp (fun _ : HQ => HOut) Bool
local notation "VAdv" =>
  RomDef2Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ HOut
local notation "VOracles" => VoleOracles Key ComDigest Salt Context Target Nullifier
local notation "VTup" =>
  Def2Tuple (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof)
local notation "VPVSt" =>
  Def2PVState PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof
local notation "VQuery" =>
  HQ ⊕ RomDef2Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof
local notation "VReply" =>
  (fun _ : HQ => HOut) ⊕ₒ
    romDef2Reply PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof

/-- Lift `ProbPrefixSim` to `VoleVitH.PrefixSim`. -/
noncomputable def toVolePrefixSim (sim : VSim) :
    VoleVitH.PrefixSim VInst Prefix Proof HQ (fun _ => HOut) SimState where
  init := sim.init
  simP x s := ProbComp.eval ((sim.simP x).run s)
  simH q s := ProbComp.eval ((sim.simH q).run s)

/-- Run deterministic `vithVerify` against `sim.simH` while recording prefix guesses. -/
def runVerifySimHWithGuesses (sim : VSim) (vithVerify : VVer) (x : VInst) (pf : Proof)
    (s : SimState × List (ℕ × Prefix)) : ProbComp (Bool × (SimState × List (ℕ × Prefix))) :=
  (OracleComp.interpret (m := StateT (SimState × List (ℕ × Prefix)) ProbComp)
    (fun hq sg => do
      let ((y, g?), s') ← (sim.simH hq).run sg.1
      return (y, (s', match g? with | none => sg.2 | some g => g :: sg.2)))
    (vithVerify x pf)).run s

/-- Evaluate `verifyOutputsPV` against `sim.simH` starting from `(simState, guesses)`. -/
noncomputable def evalVerifyOutputsSimH [DecidableEq PK] (p : VParams) (sim : VSim)
    (vithVerify : VVer) (outs : List VTup) (sg : SimState × List (ℕ × Prefix)) :
    ProbComp (Bool × (SimState × List (ℕ × Prefix))) :=
  if outs.all fun t =>
      validPolicyList p.validPK p.maxAnchorsCap t.policy &&
        voleValidBound p.maxShowsCap t.bound then
    let rec /-- Sequentially verify output tuples while tracking guesses. -/
      go : List VTup → SimState × List (ℕ × Prefix) →
        ProbComp (Bool × (SimState × List (ℕ × Prefix)))
      | [], sg => pure (true, sg)
      | t :: rest, sg => do
        let (ok, sg₁) ← runVerifySimHWithGuesses sim vithVerify
          ⟨t.policy, t.proof.1, t.ctxIss, t.ctxRed, t.chal, t.bound⟩ t.proof.2 sg
        let (okRest, sg₂) ← go rest sg₁
        return (ok && okRest, sg₂)
    go outs sg
  else pure (false, sg)

/-- State of Game `G_2`: honest client keys are decoupled from `Derive` and replaced by an
independent uniform table `nfHon`, while tracking `queriedDeriveKeys` and `provedOwners`. -/
structure Def2G2State (SimState Prefix PK SK Preimage Key ComDigest Salt Context Challenge
    Nullifier Proof : Type) where
  /-- Current simulator state. -/
  simState : SimState
  /-- Recorded prefix guesses from simulated `H` queries. -/
  guesses : List (ℕ × Prefix)
  /-- Honest-client indices that have produced a simulated proof. -/
  provedOwners : List ℕ
  /-- Keys queried to `Derive` by the adversary. -/
  queriedDeriveKeys : List Key
  /-- Generated issuer key pairs. -/
  keys : List (IHAT.KeyPair PK SK)
  /-- Issued commitment records `(anchorIdx, pk, ctxIss, com)`. -/
  issuedComs : List (ℕ × PK × Context × ComDigest)
  /-- Honest-issue metadata `(pk, ctxIss, honIdx)`. -/
  honMeta : List (PK × Context × ℕ)
  /-- Log of accepted honest redemptions. -/
  honestLog : List (Def2HonestRedeemEntry (voleIhatTypes PK SK Preimage Key ComDigest Salt Context
    Challenge Nullifier Proof))

local notation "VG2St" =>
  Def2G2State SimState Prefix PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof

/-- Oracle handler for Game `G_2`: independent of honest client keys `keys`. -/
noncomputable def def2G2Handler [DecidableEq PK] [Fintype Salt] [Nonempty Salt]
    [Inhabited Nullifier] (p : VParams) (maxCtr qHon : ℕ) (sim : VSim) (vithVerify : VVer)
    (O : VOracles) (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier)
    (q : VQuery) (st : VG2St) : PMF (VReply q × VG2St) :=
  match q with
  | .inl hq =>
    (ProbComp.eval ((sim.simH hq).run st.simState)).map fun ((y, g?), s') =>
      let L' := match g? with | none => st.guesses | some g => g :: st.guesses
      (y, { st with simState := s', guesses := L' })
  | .inr (.inl (.com k)) => PMF.pure (O.com k, st)
  | .inr (.inl (.tag c salt ctx)) => PMF.pure (O.tag (c, salt, ctx), st)
  | .inr (.inl (.derive k ctx ctr)) =>
    PMF.pure (O.derive (k, ctx, ctr), { st with queriedDeriveKeys := k :: st.queriedDeriveKeys })
  | .inr (.inr .keyGen) =>
    (ProbComp.eval p.sys.keyGen).map fun kp =>
      (kp.1, { st with keys := st.keys ++ [⟨kp.1, kp.2⟩] })
  | .inr (.inr (.issue i ctxIss c)) =>
    match st.keys[i]? with
    | none => PMF.pure (none, st)
    | some kp =>
      (ProbComp.eval (ProbComp.uniform Salt)).bind fun salt =>
        (ProbComp.eval (p.sys.invert kp.sk (O.tag (c, salt, ctxIss)))).map fun s? =>
          (s?.map (salt, ·), { st with issuedComs := st.issuedComs ++ [(i, kp.pk, ctxIss, c)] })
  | .inr (.inr (.honestIssue i ctxIss)) =>
    match st.keys[i]? with
    | none => PMF.pure ((), st)
    | some kp =>
      PMF.pure ((), { st with honMeta := st.honMeta ++ [(kp.pk, ctxIss, st.honMeta.length)] })
  | .inr (.inr (.honestRedeem h P ctxRed chal Bd ctr)) =>
    match st.honMeta[h]? with
    | some (pk, ctxIss, owner) =>
      if validPolicyList p.validPK p.maxAnchorsCap P && decide (pk ∈ P) &&
          voleValidBound p.maxShowsCap Bd && decide (ctr < Bd) then
        let nf :=
          if hh : owner < qHon then
            if hc : ctr < maxCtr then nfHon (⟨owner, hh⟩, ctxRed, ⟨ctr, hc⟩) else default
          else default
        let x : VInst := ⟨P, nf, ctxIss, ctxRed, chal, Bd⟩
        (ProbComp.eval ((sim.simP x).run st.simState)).bind fun (pf?, s₁) =>
          let st₁ := { st with simState := s₁, provedOwners := st.provedOwners ++ [owner] }
          match pf? with
          | none => PMF.pure (none, st₁)
          | some zkp =>
            (ProbComp.eval (runVerifySimHWithGuesses sim vithVerify x zkp (s₁, st.guesses))).map
              fun (ok, s₂, L₂) =>
                let log' :=
                  if ok then ⟨P, ctxIss, ctxRed, chal, Bd, nf⟩ :: st.honestLog else st.honestLog
                (some (nf, zkp), { st₁ with simState := s₂, guesses := L₂, honestLog := log' })
      else PMF.pure (none, st)
    | none => PMF.pure (none, st)

/-- Game `G_2` acceptance distribution (completely independent of honest client keys `keys`). -/
noncomputable def def2G2Game [DecidableEq PK] [DecidableEq Context] [DecidableEq Nullifier]
    [Fintype Key] [DecidableEq Key] [Fintype ComDigest] [DecidableEq ComDigest] [Nonempty ComDigest]
    [Fintype Salt] [DecidableEq Salt] [Nonempty Salt] [Fintype Context] [Fintype Target]
    [Nonempty Target] [Fintype Nullifier] [Nonempty Nullifier] [Inhabited Nullifier]
    (p : VParams) (maxCtr qHon : ℕ) (sim : VSim) (vithVerify : VVer) (A : VAdv) : Game :=
  (ProbComp.eval (sampleVoleOracles Key ComDigest Salt Context Target Nullifier maxCtr)).bind
    fun tbl =>
      (PMF.uniformOfFintype (Fin qHon × Context × Fin maxCtr → Nullifier)).bind fun nfHon =>
        (ProbOracleComp.runWith
          (def2G2Handler p maxCtr qHon sim vithVerify tbl.toVoleOracles nfHon)
          A ⟨sim.init, [], [], [], [], [], [], []⟩).bind fun (outs, st) =>
            (ProbComp.eval
              (evalVerifyOutputsSimH p sim vithVerify outs (st.simState, st.guesses))).map
              fun (allOk, _) =>
                def2AcceptStrongList (st.keys.map IHAT.KeyPair.pk)
                  (st.issuedComs.map fun (_, pk, ctx, _) => ⟨pk, ctx⟩) st.honestLog outs allOk

private lemma isCostBounded_liftVerifyToPV {Stmt WitPre WitSuf Proof HQ HOut : Type}
    {prog : OracleComp (fun _ : HQ => HOut) Bool} {q : ℕ} (hq : prog.IsQueryBounded q) :
    IsCostBounded (Sum.elim (fun _ => 0) (pvProveCost (Stmt := Stmt) (WitPre := WitPre)
      (WitSuf := WitSuf) (ROQuery := HQ)))
      (liftVerifyToPV (Stmt := Stmt) (WitPre := WitPre) (WitSuf := WitSuf) (Proof := Proof) prog)
      0 ∧
    IsCostBounded (Sum.elim (fun _ => 0) (pvROCost (Stmt := Stmt) (WitPre := WitPre)
      (WitSuf := WitSuf) (ROQuery := HQ)))
      (liftVerifyToPV (Stmt := Stmt) (WitPre := WitPre) (WitSuf := WitSuf) (Proof := Proof) prog)
      q :=
  ⟨(IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0) (fun _ => rfl) prog).interpret
      fun hq' => OracleComp.IsCostBounded.query (Sum.inr (Sum.inr hq')),
    hq.interpret fun hq' => OracleComp.IsCostBounded.query (Sum.inr (Sum.inr hq'))⟩

private lemma runWith_liftVerifyToPV_ideal (rel : VInst → Prefix × VWit → Bool) (sim : VSim)
    (prog : OracleComp (fun _ : HQ => HOut) Bool) (st : IdealPVState SimState Prefix) :
    ProbOracleComp.runWith (idealPVHandler rel (toVolePrefixSim sim))
      (liftVerifyToPV prog) st =
    (ProbComp.eval
      ((OracleComp.interpret (m := StateT (SimState × List (ℕ × Prefix)) ProbComp)
        (fun hq sg => do
          let ((y, g?), s') ← (sim.simH hq).run sg.1
          return (y, (s', match g? with | none => sg.2 | some g => g :: sg.2)))
        prog).run (st.sim, st.guesses))).map fun (b, s', L') =>
      (b, ⟨s', st.validPrefixes, L'⟩) := by
  induction prog generalizing st with
  | pure b => simp [liftVerifyToPV, OracleComp.interpret_pure, ProbOracleComp.runWith_pure]
  | liftBind hq cont ih =>
    rw [show (PFunctor.FreeM.liftBind hq cont : OracleComp (fun _ : HQ => HOut) Bool) =
          OracleComp.query hq >>= cont from rfl,
      liftVerifyToPV, OracleComp.interpret_bind, OracleComp.interpret_query,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
    simp only [idealPVHandler, toVolePrefixSim, StateT.run, ProbComp.eval_bind, ProbComp.eval_pure,
      pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨y, g?⟩, s₁⟩ _ => ?_
    cases g? <;>
      simpa [liftVerifyToPV, toVolePrefixSim, StateT.run] using ih y ⟨s₁, st.validPrefixes, _⟩

private lemma runVerifySimHWithGuesses_length_le (sim : VSim) (vithVerify : VVer) {qVerify : ℕ}
    (hqV : ∀ x pf, (vithVerify x pf).IsQueryBounded qVerify) (x : VInst) (pf : Proof)
    (sg sg' : SimState × List (ℕ × Prefix)) (b : Bool)
    (hsupp : (b, sg') ∈ (ProbComp.eval (runVerifySimHWithGuesses sim vithVerify x pf sg)).support) :
    sg'.2.length ≤ sg.2.length + qVerify := by
  suffices ∀ (prog : OracleComp (fun _ : HQ => HOut) Bool) n s s' r, prog.IsQueryBounded n →
      (r, s') ∈ (ProbComp.eval ((OracleComp.interpret
        (m := StateT (SimState × List (ℕ × Prefix)) ProbComp)
        (fun hq u => do
          let ((y, g?), u₁) ← (sim.simH hq).run u.1
          return (y, (u₁, match g? with | none => u.2 | some g => g :: u.2)))
        prog).run s)).support → s'.2.length ≤ s.2.length + n from
    this (vithVerify x pf) qVerify sg sg' b (hqV x pf) hsupp
  intro prog
  induction prog with
  | pure r =>
    intro _ s s' _ _ hr
    rw [show (PFunctor.FreeM.pure r : OracleComp (fun _ : HQ => HOut) Bool) = pure r from rfl,
      OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hr
    exact hr.2 ▸ Nat.le_add_right _ _
  | liftBind hq cont ih =>
    intro n s s' r' hn hr
    obtain ⟨hn1, hcont⟩ := IsCostBounded.liftBind_iff.mp hn
    rw [show (PFunctor.FreeM.liftBind hq cont : OracleComp (fun _ : HQ => HOut) Bool) =
        OracleComp.query hq >>= cont from rfl,
      OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind, ProbComp.eval_bind,
      PMF.mem_support_bind_iff] at hr
    rcases hr with ⟨⟨y, s₁⟩, h1, h2⟩
    supp_cases h1 [StateT.run] with ⟨⟨⟨_, g?⟩, _⟩, _, _, rfl⟩
    have hle := ih y (n - 1) _ s' r' (hcont y) h2
    cases g? <;> simp only [List.length_cons] at hle <;> omega

section WithParams

variable [DecidableEq PK]
  (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ HOut)
  (sim : ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut
    SimState)
  (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
    OracleComp (fun _ : HQ => HOut) Bool)

private lemma verifyOutputsPV_cost_bounds {qVerify : ℕ}
    (hqV : ∀ x pf, (vithVerify x pf).IsQueryBounded qVerify) (outs : List VTup) :
    IsCostBounded (Sum.elim (fun _ => 0) pvProveCost)
      (verifyOutputsPV (Prefix := Prefix) p vithVerify outs) 0 ∧
    IsCostBounded (Sum.elim (fun _ => 0) pvROCost)
      (verifyOutputsPV (Prefix := Prefix) p vithVerify outs) (outs.length * qVerify) := by
  have hgo : ∀ l : List VTup,
      IsCostBounded (Sum.elim (fun _ => 0) pvProveCost)
        (verifyOutputsPV.go (Prefix := Prefix) vithVerify l) 0 ∧
      IsCostBounded (Sum.elim (fun _ => 0) pvROCost)
        (verifyOutputsPV.go (Prefix := Prefix) vithVerify l) (l.length * qVerify) := fun l => by
    induction l with
    | nil =>
      simp only [verifyOutputsPV.go, List.length_nil, Nat.zero_mul]
      exact ⟨.pure true 0, .pure true 0⟩
    | cons t rest ih =>
      have hv := isCostBounded_liftVerifyToPV (Stmt := VInst) (WitPre := Prefix) (WitSuf := VWit)
        (Proof := Proof) (hqV ⟨t.policy, t.proof.1, t.ctxIss, t.ctxRed, t.chal, t.bound⟩ t.proof.2)
      exact ⟨hv.1.bind_zero_left fun _ => ih.1.bind_pure,
        by simpa only [verifyOutputsPV.go, List.length_cons, Nat.add_mul, Nat.one_mul,
            Nat.add_comm] using hv.2.bind fun _ => ih.2.bind_pure⟩
  unfold verifyOutputsPV
  split_ifs
  · exact hgo outs
  · exact ⟨.pure false 0, .pure false _⟩

private lemma def2PVStep_costs [DecidableEq Target] [Fintype Key] [Nonempty Key]
    [Fintype Salt] [Nonempty Salt] (prefixOfKey : Key → Prefix) (O : VOracles)
    {qHon : ℕ} (keys : Fin qHon → Key) {qVerify : ℕ}
    (hqV : ∀ x pf, (vithVerify x pf).IsQueryBounded qVerify) (q : VQuery) (st : VPVSt) :
    IsCostBounded (Sum.elim (fun _ => 0) pvProveCost)
      ((def2PVStep p prefixOfKey O keys vithVerify q).run st) (romDef2RedeemCost q) ∧
    IsCostBounded (Sum.elim (fun _ => 0) pvROCost)
      ((def2PVStep p prefixOfKey O keys vithVerify q).run st)
      (romDef2HCost q + qVerify * romDef2RedeemCost q) := by
  let pvSpec := PVSpec VInst Prefix VWit Proof HQ (fun _ => HOut)
  rcases q with hq | eq | dq
  · exact ⟨(ProbOracleComp.isCostBounded_query (spec := pvSpec) pvProveCost (Sum.inr hq)).bind_pure,
      ((ProbOracleComp.isCostBounded_query (spec := pvSpec) pvROCost (Sum.inr hq)).bind_pure).mono
        (by simp [pvROCost, romDef2HCost, romDef2RedeemCost])⟩
  · cases eq <;> exact ⟨.pure _ 0, .pure _ 0⟩
  · cases dq with
    | keyGen => constructor <;> exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
    | issue i _ _ =>
      dsimp only [def2PVStep, StateT.run, romDef2HCost, romDef2RedeemCost]
      cases st.keys[i]? with
      | none => exact ⟨.pure _ 0, .pure _ 0⟩
      | some _ =>
        constructor <;> exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
    | honestIssue i _ =>
      dsimp only [def2PVStep, StateT.run, romDef2HCost, romDef2RedeemCost]
      simp only [Nat.add_zero, Nat.mul_zero]
      cases st.keys[i]? with
      | none => exact ⟨.pure _ 0, .pure _ 0⟩
      | some _ =>
        dsimp only
        split_ifs <;> constructor <;> first
          | exact (IsCostBounded.pure _ 0).bind_zero_left fun _ =>
              ProbOracleComp.isCostBounded_sample_bind fun _ =>
                ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
          | exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
              ProbOracleComp.isCostBounded_sample_bind fun _ =>
                ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
    | honestRedeem h P _ _ _ _ =>
      dsimp only [def2PVStep, StateT.run, romDef2HCost, romDef2RedeemCost]
      simp only [Nat.zero_add, Nat.mul_one]
      cases st.honest[h]? with
      | none => exact ⟨.pure _ 1, .pure _ qVerify⟩
      | some hr =>
        rcases hr with ⟨_, _, _ | _⟩
        · exact ⟨.pure _ 1, .pure _ qVerify⟩
        · dsimp only
          split_ifs
          · cases Cslib.ForMathlib.List.findLastMatchIdx? _ P with
            | none => exact ⟨.pure _ 1, .pure _ qVerify⟩
            | some _ =>
              exact ⟨(ProbOracleComp.isCostBounded_query (spec := pvSpec) pvProveCost
                  (Sum.inl _)).bind_zero_right (fun
                    | none => .pure _ 0
                    | some zkp => (isCostBounded_liftVerifyToPV (hqV _ zkp)).1.bind_pure),
                (ProbOracleComp.isCostBounded_query (spec := pvSpec) pvROCost
                  (Sum.inl _)).bind_zero_left (fun
                    | none => .pure _ qVerify
                    | some zkp => (isCostBounded_liftVerifyToPV (hqV _ zkp)).2.bind_pure)⟩
          · exact ⟨.pure _ 1, .pure _ qVerify⟩

private lemma def2PVProg_cost_bounds [DecidableEq Context] [DecidableEq Target]
    [DecidableEq Nullifier] [Fintype Key] [Nonempty Key] [Fintype Salt] [Nonempty Salt]
    (prefixOfKey : Key → Prefix) (O : VOracles) {qHon : ℕ} (keys : Fin qHon → Key) {qVerify : ℕ}
    (hqV : ∀ x pf, (vithVerify x pf).IsQueryBounded qVerify) (A : VAdv) {B : RomDef2Budgets}
    (hB : RomDef2AdversaryBounded A B) :
    IsCostBounded (Sum.elim (fun _ => 0) pvProveCost)
      (def2PVProg p prefixOfKey O keys vithVerify A) B.qRedeem ∧
    IsCostBounded (Sum.elim (fun _ => 0) pvROCost)
      (def2PVProg p prefixOfKey O keys vithVerify A) (B.qH + (B.qRedeem + B.kMax) * qVerify) := by
  have hSimP := ProbOracleComp.IsCostBounded.run_interpret
    (fun q st => (def2PVStep_costs p vithVerify prefixOfKey O keys hqV q st).1)
    hB.redeemBound ⟨[], [], [], []⟩
  have hSimH := ProbOracleComp.IsCostBounded.run_interpret
    (fun q st => (def2PVStep_costs p vithVerify prefixOfKey O keys hqV q st).2)
    (isCostBounded_add_scale hB.hBound hB.redeemBound) ⟨[], [], [], []⟩
  have hOut := outputSatisfies_simulateState
    (def2PVStep p prefixOfKey O keys vithVerify) hB.outBound ⟨[], [], [], []⟩
  unfold def2PVProg
  exact ⟨hSimP.bind_zero_right fun ⟨outs, _⟩ =>
      (verifyOutputsPV_cost_bounds p vithVerify hqV outs).1.bind_pure,
    (isCostBounded_bind_of_outputSatisfies hSimH hOut fun ⟨outs, _⟩ hlen =>
      ((verifyOutputsPV_cost_bounds p vithVerify hqV outs).2.mono
        (Nat.mul_le_mul_right qVerify hlen)).bind_pure).mono (le_of_eq (by ring))⟩

private lemma runWith_verifyOutputsPV_ideal (rel : VInst → Prefix × VWit → Bool)
    (outs : List VTup) (st : IdealPVState SimState Prefix) :
    ProbOracleComp.runWith (idealPVHandler rel (toVolePrefixSim sim))
      (verifyOutputsPV p vithVerify outs) st =
    (ProbComp.eval (evalVerifyOutputsSimH p sim vithVerify outs (st.sim, st.guesses))).map
      fun (b, s', L') => (b, ⟨s', st.validPrefixes, L'⟩) := by
  have hgo : ∀ (l : List VTup) (s : IdealPVState SimState Prefix),
      ProbOracleComp.runWith (idealPVHandler rel (toVolePrefixSim sim))
        (verifyOutputsPV.go (Prefix := Prefix) vithVerify l) s =
      (ProbComp.eval (evalVerifyOutputsSimH.go sim vithVerify l (s.sim, s.guesses))).map
        fun (b, s', L') => (b, ⟨s', s.validPrefixes, L'⟩) := fun l => by
    induction l with
    | nil => exact fun _ => by simp [verifyOutputsPV.go, evalVerifyOutputsSimH.go,
        ProbOracleComp.runWith_pure]
    | cons t rest ih =>
      intro s
      simp only [verifyOutputsPV.go, evalVerifyOutputsSimH.go, ProbOracleComp.runWith_bind,
        runWith_liftVerifyToPV_ideal, runVerifySimHWithGuesses, ProbComp.eval_bind, PMF.bind_map,
        PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨ok, s₁, L₁⟩ _ => ?_
      dsimp only [Function.comp_def]
      rw [ih ⟨s₁, s.validPrefixes, L₁⟩]
      simp [ProbOracleComp.runWith_pure, ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
  unfold verifyOutputsPV evalVerifyOutputsSimH
  split_ifs
  · exact hgo outs st
  · simp [ProbOracleComp.runWith_pure]

private lemma evalVerifyOutputsSimH_guesses_length_le {qVerify : ℕ}
    (hqV : ∀ x pf, (vithVerify x pf).IsQueryBounded qVerify) (outs : List VTup)
    (sg sg' : SimState × List (ℕ × Prefix)) (b : Bool)
    (hsupp : (b, sg') ∈ (ProbComp.eval (evalVerifyOutputsSimH p sim vithVerify outs sg)).support) :
    sg'.2.length ≤ sg.2.length + outs.length * qVerify := by
  have hgo : ∀ (l : List VTup) sg sg' b,
      (b, sg') ∈ (ProbComp.eval (evalVerifyOutputsSimH.go sim vithVerify l sg)).support →
      sg'.2.length ≤ sg.2.length + l.length * qVerify := fun l => by
    induction l with
    | nil =>
      intro sg sg' b h
      supp_cases h [evalVerifyOutputsSimH.go]
      simp
    | cons t rest ih =>
      intro sg sg' b h
      supp_cases h [evalVerifyOutputsSimH.go] with ⟨⟨ok, sg₁⟩, h1, ⟨okR, sg₂⟩, h2, _, rfl⟩
      have h1' := runVerifySimHWithGuesses_length_le sim vithVerify hqV _ t.proof.2 sg sg₁ ok h1
      have h2' := ih sg₁ sg' okR h2
      simp only [List.length_cons, Nat.succ_mul]
      omega
  unfold evalVerifyOutputsSimH at hsupp
  split_ifs at hsupp
  · exact hgo outs sg sg' b hsupp
  · supp_cases hsupp
    omega

/-- Per-step growth and invariant bounds for `def2G2Handler` (shared with `Branches.lean`). -/
lemma def2G2Handler_step_bounds [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier]
    (maxCtr qHon : ℕ) {qVerify : ℕ} (hqV : ∀ x pf, (vithVerify x pf).IsQueryBounded qVerify)
    (O : VOracles) (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier)
    (q : VQuery) (s : VG2St) {res : VReply q} {s' : VG2St}
    (hsupp : (res, s') ∈ (def2G2Handler p maxCtr qHon sim vithVerify O nfHon q s).support) :
    s'.guesses.length ≤ s.guesses.length + (romDef2HCost q + qVerify * romDef2RedeemCost q) ∧
    s'.queriedDeriveKeys.length ≤ s.queriedDeriveKeys.length + romDef2DeriveCost q ∧
    s'.honMeta.length ≤ s.honMeta.length + romDef2HonCost q ∧
    (s.honMeta.length ≤ s'.honMeta.length ∧
      (∀ k ∈ s.queriedDeriveKeys, k ∈ s'.queriedDeriveKeys)) ∧
    (((∀ i (hi : i < s.honMeta.length), (fun (_, _, idx) => idx) s.honMeta[i] = i) ∧
        (∀ o ∈ s.provedOwners, o < s.honMeta.length)) →
      ((∀ i (hi : i < s'.honMeta.length), (fun (_, _, idx) => idx) s'.honMeta[i] = i) ∧
        (∀ o ∈ s'.provedOwners, o < s'.honMeta.length))) := by
  rcases q with _ | eq | dq
  · supp_cases hsupp [def2G2Handler]
    rename_i a _
    dsimp only
    cases a.1.2 <;>
      exact ⟨by simp [romDef2HCost], Nat.le_add_right _ _, Nat.le_add_right _ _,
        ⟨le_rfl, fun _ hk => hk⟩, id⟩
  · cases eq with
    | com _ | tag _ _ _ =>
      supp_cases hsupp [def2G2Handler]
      exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
        ⟨le_rfl, fun _ hk => hk⟩, id⟩
    | derive _ _ _ =>
      supp_cases hsupp [def2G2Handler]
      exact ⟨Nat.le_add_right _ _, by simp [romDef2DeriveCost], Nat.le_add_right _ _,
        ⟨le_rfl, fun _ hk => List.mem_cons_of_mem _ hk⟩, id⟩
  · cases dq with
    | keyGen =>
      supp_cases hsupp [def2G2Handler]
      exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
        ⟨le_rfl, fun _ hk => hk⟩, id⟩
    | issue i _ _ =>
      cases hki : s.keys[i]? <;> (
        supp_cases hsupp [def2G2Handler, hki]
        exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
          ⟨le_rfl, fun _ hk => hk⟩, id⟩)
    | honestIssue i _ =>
      cases hki : s.keys[i]? with
      | none =>
        supp_cases hsupp [def2G2Handler, hki]
        exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
          ⟨le_rfl, fun _ hk => hk⟩, id⟩
      | some _ =>
        supp_cases hsupp [def2G2Handler, hki]
        refine ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, by simp [romDef2HonCost],
          ⟨by simp, fun _ hk => hk⟩, fun ⟨h1, h2⟩ => ⟨fun idx hidx => ?_,
            fun o ho => by simpa using Nat.lt_succ_of_lt (h2 o ho)⟩⟩
        by_cases hlt : idx < s.honMeta.length
        · simpa [List.getElem_append_left hlt] using h1 idx hlt
        · simp only [List.length_append, List.length_singleton] at hidx
          have heq : idx = s.honMeta.length := by omega
          subst heq
          simp
    | honestRedeem h P _ _ Bd ctr =>
      cases hhm : s.honMeta[h]? with
      | none =>
        supp_cases hsupp [def2G2Handler, hhm]
        exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
          ⟨le_rfl, fun _ hk => hk⟩, id⟩
      | some hm =>
        dsimp only [def2G2Handler] at hsupp
        rw [hhm] at hsupp
        by_cases hcond : (validPolicyList p.validPK p.maxAnchorsCap P && decide (hm.1 ∈ P) &&
            voleValidBound p.maxShowsCap Bd && decide (ctr < Bd)) = true
        · simp only [hcond, ↓reduceIte] at hsupp
          supp_cases hsupp with ⟨⟨pf?, s₁⟩, _, hrest⟩
          have hpo : (∀ i (hi : i < s.honMeta.length), s.honMeta[i].2.2 = i) →
              (∀ o ∈ s.provedOwners, o < s.honMeta.length) →
              ∀ o ∈ s.provedOwners ++ [hm.2.2], o < s.honMeta.length := fun h1 h2 o ho =>
            (List.mem_append.mp ho).elim (h2 o) fun h2' => by
              obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hhm
              rw [List.mem_singleton.mp h2', ← heq]
              simpa [h1 h hlt] using hlt
          cases pf? with
          | none =>
            supp_cases hrest
            exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
              ⟨le_rfl, fun _ hk => hk⟩, fun ⟨h1, h2⟩ => ⟨h1, hpo h1 h2⟩⟩
          | some zkp =>
            supp_cases hrest with ⟨⟨ok, s₂, L₂⟩, hvg, rfl, rfl⟩
            have hlen := runVerifySimHWithGuesses_length_le sim vithVerify hqV _ zkp
              (s₁, s.guesses) (s₂, L₂) ok hvg
            dsimp only at hlen ⊢
            refine ⟨?_, Nat.le_add_right _ _, Nat.le_add_right _ _,
              ⟨le_rfl, fun _ hk => hk⟩, fun ⟨h1, h2⟩ => ⟨h1, hpo h1 h2⟩⟩
            simp only [romDef2HCost, romDef2RedeemCost]
            omega
        · supp_cases hsupp [hcond]
          exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
            ⟨le_rfl, fun _ hk => hk⟩, id⟩

private lemma def2G2Handler_support_bounds [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier]
    (maxCtr : ℕ) (B : RomDef2Budgets) {qVerify : ℕ}
    (hqV : ∀ x pf, (vithVerify x pf).IsQueryBounded qVerify) (O : VOracles)
    (nfHon : Fin B.qHon × Context × Fin maxCtr → Nullifier) (A : VAdv)
    (hB : RomDef2AdversaryBounded A B) {outs : List VTup} {st : VG2St}
    (hmem : (outs, st) ∈ (ProbOracleComp.runWith
      (def2G2Handler p maxCtr B.qHon sim vithVerify O nfHon) A
      ⟨sim.init, [], [], [], [], [], [], []⟩).support) :
    outs.length ≤ B.kMax ∧
    st.guesses.length ≤ B.qH + B.qRedeem * qVerify ∧
    st.queriedDeriveKeys.length ≤ B.qDerive ∧
    st.honMeta.length ≤ B.qHon ∧
    (∀ owner ∈ st.provedOwners, owner < B.qHon) := by
  have hS := fun (q : VQuery) (s : VG2St) (r : VReply q) (s' : VG2St)
      (hs : (r, s') ∈ (def2G2Handler p maxCtr B.qHon sim vithVerify O nfHon q s).support) =>
    def2G2Handler_step_bounds p sim vithVerify maxCtr B.qHon hqV O nfHon q s hs
  have hGL := ProbOracleComp.IsCostBounded.measure_runWith_le
    (isCostBounded_add_scale (k := qVerify) hB.hBound hB.redeemBound) _ (fun s => s.guesses.length)
    (fun q s r s' hs => (hS q s r s' hs).1) hmem
  have hDL := ProbOracleComp.IsCostBounded.measure_runWith_le hB.deriveBound _
    (fun s => s.queriedDeriveKeys.length) (fun q s r s' hs => (hS q s r s' hs).2.1) hmem
  have hHL := ProbOracleComp.IsCostBounded.measure_runWith_le hB.honBound _
    (fun s => s.honMeta.length) (fun q s r s' hs => (hS q s r s' hs).2.2.1) hmem
  have hInv := ProbOracleComp.runWith_invariant
    (def2G2Handler p maxCtr B.qHon sim vithVerify O nfHon)
    (fun s => (∀ i (hi : i < s.honMeta.length), s.honMeta[i].2.2 = i) ∧
      (∀ o ∈ s.provedOwners, o < s.honMeta.length))
    (fun q s hs r s' hsupp => (hS q s r s' hsupp).2.2.2.2 hs)
    A ⟨sim.init, [], [], [], [], [], [], []⟩ ⟨fun _ hi => by simp at hi, by simp⟩ outs st hmem
  exact ⟨OutputSatisfies.of_mem_support_runWith hB.outBound hmem, by simpa [Nat.mul_comm] using hGL,
    by simpa using hDL, by simpa using hHL,
    fun o ho => lt_of_lt_of_le (hInv.2 o ho) (by simpa using hHL)⟩

/-- Map `G_2` owner indices to honest key prefixes under `keys`. -/
private noncomputable def g2ValidPrefixes [Nonempty Key] {qHon : ℕ}
    (prefixOfKey : Key → Prefix) (keys : Fin qHon → Key) (owners : List ℕ) : List Prefix :=
  owners.map fun owner =>
    if hlt : owner < qHon then prefixOfKey (keys ⟨owner, hlt⟩)
    else prefixOfKey (Classical.arbitrary Key)

/-- Direct coupling relation between fused `G_1` states `(pv, idSt)` and `G_2` states `s₂`. -/
private structure G1G2Rel [Nonempty Key] {qHon : ℕ} (prefixOfKey : Key → Prefix)
    (O : VOracles) (keys : Fin qHon → Key)
    (pv : VPVSt) (idSt : IdealPVState SimState Prefix) (s₂ : VG2St) : Prop where
  simEq : idSt.sim = s₂.simState
  guessesEq : idSt.guesses = s₂.guesses
  prefixesEq : idSt.validPrefixes = g2ValidPrefixes prefixOfKey keys s₂.provedOwners
  keysEq : pv.keys = s₂.keys
  issuedEq : pv.issued = s₂.issuedComs.map (fun r => ⟨r.2.1, r.2.2.1⟩)
  logEq : pv.honestLog = s₂.honestLog
  honLen : pv.honest.length = s₂.honMeta.length
  honIdx : ∀ i (hi : i < s₂.honMeta.length), s₂.honMeta[i].2.2 = i
  keysSupp : ∀ kp ∈ pv.keys, (kp.pk, kp.sk) ∈ (ProbComp.eval p.sys.keyGen).support
  honEntry : ∀ i (hi : i < pv.honest.length) (hi₂ : i < s₂.honMeta.length),
    pv.honest[i].1 = s₂.honMeta[i].1 ∧
    pv.honest[i].2.1 = s₂.honMeta[i].2.1 ∧
    ∃ e, pv.honest[i].2.2 = some e ∧
      (∀ (hlt : i < qHon), e.key = keys ⟨i, hlt⟩) ∧
      p.sys.eval pv.honest[i].1 e.preimage = O.tag (O.com e.key, e.salt, pv.honest[i].2.1)

private lemma def2G1_to_g2_honestIssue [DecidableEq Target] [Nonempty Key]
    [Fintype Salt] [Nonempty Salt] (prefixOfKey : Key → Prefix) (O : VOracles)
    {qHon : ℕ} (keys : Fin qHon → Key) {ε_uov : ℝ≥0}
    (hUOV : ∀ kp ∈ (ProbComp.eval p.sys.keyGen).support, ∀ y,
      ProbComp.eval (p.sys.invert kp.2 y) none ≤ ε_uov ∧
      ∀ s, some s ∈ (ProbComp.eval (p.sys.invert kp.2 y)).support → p.sys.eval kp.1 s = y)
    {pv : VPVSt} {idSt : IdealPVState SimState Prefix} {s₂ : VG2St}
    (hG : G1G2Rel p prefixOfKey O keys pv idSt s₂)
    {kp : IHAT.KeyPair PK SK} (hkp : kp ∈ pv.keys) (ctx : Context) (hlt : s₂.honMeta.length < qHon)
    (G₁ : Unit × (VPVSt × IdealPVState SimState Prefix) → ℝ≥0∞) (G₂ : Unit × VG2St → ℝ≥0∞)
    (hG₁ : ∀ x, G₁ x ≤ 1)
    (hRel : ∀ r pv' idSt' s₂',
      G1G2Rel p prefixOfKey O keys pv' idSt' s₂' → G₁ (r, (pv', idSt')) ≤ G₂ (r, s₂')) :
    let key := keys ⟨pv.honest.length, hG.honLen ▸ hlt⟩
    let s₂' := { s₂ with honMeta := s₂.honMeta ++ [(kp.pk, ctx, s₂.honMeta.length)] }
    (∑' salt : Salt, PMF.uniformOfFintype Salt salt *
      ∑' s? : Option Preimage,
        ProbComp.eval (p.sys.invert kp.sk (O.tag (O.com key, salt, ctx))) s? *
          G₁ ((), ({ pv with honest := pv.honest ++ [(kp.pk, ctx, match s? with
            | some s => if decide (p.sys.eval kp.pk s = O.tag (O.com key, salt, ctx)) then
                some ⟨key, salt, s⟩ else none
            | none => none)] }, idSt))) ≤
      G₂ ((), s₂') + (ε_uov : ℝ≥0∞) := by
  intro key s₂'
  refine (tsum_le_tsum fun salt => mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq
    (Cslib.Probability.PMF.tsum_mul_const _ _)
  have ⟨hfail, hsound⟩ := hUOV (kp.pk, kp.sk) (hG.keysSupp kp hkp) (O.tag (O.com key, salt, ctx))
  let μ := ProbComp.eval (p.sys.invert kp.sk (O.tag (O.com key, salt, ctx)))
  have hlenEq : pv.honest.length = s₂.honMeta.length := hG.honLen
  refine ((tsum_le_tsum (g := fun s? => μ s? * G₂ ((), s₂') + Set.indicator {none} μ s?)
      fun s? => ?_).trans_eq tsum_add).trans (by
    rw [Cslib.Probability.PMF.tsum_mul_const,
      tsum_eq_single none (fun _ hs => Set.indicator_of_notMem (by simpa using hs) _),
      Set.indicator_of_mem rfl]
    exact add_le_add le_rfl hfail)
  cases s? with
  | none =>
    simp only [Set.mem_singleton_iff, Set.indicator_of_mem]
    exact (mul_le_of_le_one_right zero_le (hG₁ _)).trans le_add_self
  | some s =>
    simp only [Set.mem_singleton_iff, reduceCtorEq, not_false_eq_true, Set.indicator_of_notMem,
      add_zero]
    by_cases hsup : some s ∈ μ.support
    · have heq := hsound s hsup
      refine mul_le_mul_of_nonneg_left (hRel () _ idSt s₂' { hG with
        honLen := by simp [s₂', hlenEq]
        honIdx := fun i hi => by
          by_cases hi' : i < s₂.honMeta.length
          · simpa [s₂', List.getElem_append_left hi'] using hG.honIdx i hi'
          · simp only [s₂', List.length_append, List.length_singleton] at hi
            have : i = s₂.honMeta.length := by omega
            subst this
            simp [s₂']
        honEntry := fun i hi₁ hi₂ => by
          by_cases hi' : i < pv.honest.length
          · simpa [s₂', List.getElem_append_left hi',
              List.getElem_append_left (hlenEq ▸ hi')] using hG.honEntry i hi' (hlenEq ▸ hi')
          · simp only [List.length_append, List.length_singleton] at hi₁
            have : i = pv.honest.length := by omega
            subst this
            simp only [s₂', List.getElem_append_right (le_refl _),
              List.getElem_append_right hlenEq.symm.le, Nat.sub_self,
              show pv.honest.length - s₂.honMeta.length = 0 by omega,
              List.getElem_cons_zero, heq, decide_true, ↓reduceIte]
            exact ⟨trivial, trivial, ⟨key, salt, s⟩, rfl, fun _ => rfl, heq⟩ }) zero_le
    · rw [PMF.mem_support_iff, not_not] at hsup
      dsimp only [μ] at hsup
      simp [hsup]

section StepCoupling

variable [DecidableEq Target] [DecidableEq Prefix] [DecidableEq ComDigest] [DecidableEq Nullifier]
  [Fintype Key] [Nonempty Key] [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier]
  (prefixOfKey : Key → Prefix)

/-- Fused Game `G_1` step handler (`def2PVStep` composed with `idealPVHandler`). -/
private noncomputable def def2G1Fused (O : VOracles) {qHon : ℕ} (keys : Fin qHon → Key)
    (q : VQuery) (s : VPVSt × IdealPVState SimState Prefix) :=
  (ProbOracleComp.runWith (idealPVHandler (redeemRelBool p prefixOfKey O) (toVolePrefixSim sim))
    ((def2PVStep p prefixOfKey O keys vithVerify q).run s.1) s.2).map
    fun ((r, pv'), id') => (r, (pv', id'))

private lemma def2G1_to_g2_honestRedeem (maxCtr : ℕ) (hCap : p.maxShowsCap = some maxCtr)
    {qHon : ℕ} (tA tH : VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
    (keys : Fin qHon → Key) (h : ℕ) (P : List PK) (ctxRed : Context) (chal : Challenge)
    (Bd ctr : ℕ) {pv : VPVSt} {idSt : IdealPVState SimState Prefix} {s₂ : VG2St}
    (hG : G1G2Rel p prefixOfKey (patchDeriveTables keys tA tH).toVoleOracles keys pv idSt s₂)
    (hlen : s₂.honMeta.length ≤ qHon)
    (G₁ : Option (Nullifier × Proof) × (VPVSt × IdealPVState SimState Prefix) → ℝ≥0∞)
    (G₂ : Option (Nullifier × Proof) × VG2St → ℝ≥0∞)
    (hRel : ∀ r pv' idSt' s₂',
      G1G2Rel p prefixOfKey (patchDeriveTables keys tA tH).toVoleOracles keys pv' idSt' s₂' →
      G₁ (r, (pv', idSt')) ≤ G₂ (r, s₂')) :
    let O := (patchDeriveTables keys tA tH).toVoleOracles
    let nfHon : Fin qHon × Context × Fin maxCtr → Nullifier :=
      fun (j, ctx, ctr) => tH.deriveFin (keys j, ctx, ctr)
    (∑' x, def2G1Fused p sim vithVerify prefixOfKey O keys
        (.inr (.inr (.honestRedeem h P ctxRed chal Bd ctr))) (pv, idSt) x * G₁ x) ≤
      ∑' y, def2G2Handler p maxCtr qHon sim vithVerify tA.toVoleOracles nfHon
        (.inr (.inr (.honestRedeem h P ctxRed chal Bd ctr))) s₂ y * G₂ y := by
  classical
  intro O nfHon
  simp only [def2G1Fused, def2PVStep, def2G2Handler, StateT.run]
  cases hhm : s₂.honMeta[h]? with
  | none =>
    have hhr : pv.honest[h]? = none := List.getElem?_eq_none
      (hG.honLen ▸ List.getElem?_eq_none_iff.mp hhm)
    simpa [hhr, ProbOracleComp.runWith_pure] using hRel _ _ _ _ hG
  | some hm =>
    obtain ⟨hlt₂, hmEq⟩ := List.getElem?_eq_some_iff.mp hhm
    have ⟨hpk, hctx, e, he, hkey, htag⟩ := hG.honEntry h (hG.honLen ▸ hlt₂) hlt₂
    have hhr : pv.honest[h]? = some (hm.1, hm.2.1, some e) := by
      rw [List.getElem?_eq_getElem (hG.honLen ▸ hlt₂), ← hmEq, ← hpk, ← hctx, ← he]
    have hOwnLt : hm.2.2 < qHon := by
      have := hmEq ▸ hG.honIdx h hlt₂
      omega
    rw [hhr]
    dsimp only
    by_cases hcond : (validPolicyList p.validPK p.maxAnchorsCap P && decide (hm.1 ∈ P) &&
        voleValidBound p.maxShowsCap Bd && decide (ctr < Bd)) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq, voleValidBound, hCap] at hcond
      rcases hcond with ⟨⟨⟨hP, hmem⟩, hBd⟩, hctr⟩
      have hCtrLt : ctr < maxCtr := by omega
      have hkeyEq : e.key = keys ⟨hm.2.2, hOwnLt⟩ := by
        simpa [hmEq ▸ hG.honIdx h hlt₂] using hkey (by omega : h < qHon)
      have hnfEq : O.derive (e.key, ctxRed, ctr) =
          nfHon (⟨hm.2.2, hOwnLt⟩, ctxRed, ⟨ctr, hCtrLt⟩) := by
        simp [O, nfHon, VoleOracleTables.toVoleOracles, patchDeriveTables, hkeyEq, hCtrLt,
          show ∃ j : Fin qHon, keys j = keys ⟨hm.2.2, hOwnLt⟩ from ⟨⟨hm.2.2, hOwnLt⟩, rfl⟩]
      obtain ⟨idx, hfind⟩ := Cslib.ForMathlib.List.exists_findLastMatchIdx?_eq_some_of_mem
        (p := fun pk' => decide (p.sys.eval pk' e.preimage = O.tag (O.com e.key, e.salt, hm.2.1)))
        hmem (decide_eq_true (by simpa [← hmEq, ← hpk, ← hctx] using htag))
      obtain ⟨hidx_lt, hidx_eq, _⟩ := Cslib.ForMathlib.List.findLastMatchIdx?_eq_some_iff.mp hfind
      have hrelB : redeemRelBool p prefixOfKey O
          ⟨P, nfHon (⟨hm.2.2, hOwnLt⟩, ctxRed, ⟨ctr, hCtrLt⟩), hm.2.1, ctxRed, chal, Bd⟩
          (prefixOfKey e.key, ⟨e.key, ctr, e.preimage, O.com e.key, e.salt, idx⟩) = true := by
        rw [← hnfEq]
        exact (redeemRelBool_eq_true_iff _ _ _ _ _).mpr ⟨rfl, ⟨hP,
          ⟨hBd.1, fun m hm => (Option.some.inj (hCap.symm.trans hm)) ▸ hBd.2⟩,
          hidx_lt, hctr, rfl, (of_decide_eq_true hidx_eq).symm, rfl⟩⟩
      simp only [hfind, hOwnLt, hCtrLt, ↓reduceDIte, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, idealPVHandler, hnfEq, hrelB, ↓reduceIte,
        show (toVolePrefixSim sim).simP = fun x s => ProbComp.eval ((sim.simP x).run s) from rfl,
        PMF.map, PMF.bind_bind, PMF.pure_bind, tsum_bind_mul, Function.comp_def, hG.simEq]
      refine tsum_le_tsum fun ⟨pf?, s₁'⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
      have hvp : idSt.validPrefixes ++ [prefixOfKey e.key] =
          g2ValidPrefixes prefixOfKey keys (s₂.provedOwners ++ [hm.2.2]) := by
        simp [g2ValidPrefixes, hG.prefixesEq, hOwnLt, hkeyEq]
      cases pf? with
      | none =>
        simp only [ProbOracleComp.runWith_pure, PMF.pure_apply, ite_mul, one_mul, zero_mul,
          tsum_ite_eq]
        exact hRel _ _ _ _ { hG with simEq := rfl, prefixesEq := hvp }
      | some zkp =>
        simp only [ProbOracleComp.runWith_bind, runWith_liftVerifyToPV_ideal,
          runVerifySimHWithGuesses, ProbOracleComp.runWith_pure, PMF.map, PMF.bind_bind,
          PMF.pure_bind, tsum_bind_mul, Function.comp_def, hG.guessesEq]
        refine Cslib.Probability.PMF.tsum_mul_mono_support _ fun ⟨ok, s₂', L₂⟩ _ => ?_
        simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
        exact hRel _ _ _ _ { hG with
          simEq := rfl, guessesEq := rfl, prefixesEq := hvp,
          logEq := by cases ok <;> simp [hG.logEq] }
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
      simpa using hRel _ _ _ _ hG

private lemma def2G1_to_g2_step (maxCtr : ℕ) (hCap : p.maxShowsCap = some maxCtr)
    {qHon : ℕ} (tA tH : VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
    (keys : Fin qHon → Key) {ε_uov : ℝ≥0}
    (hUOV : ∀ kp ∈ (ProbComp.eval p.sys.keyGen).support, ∀ y,
      ProbComp.eval (p.sys.invert kp.2 y) none ≤ ε_uov ∧
      ∀ s, some s ∈ (ProbComp.eval (p.sys.invert kp.2 y)).support → p.sys.eval kp.1 s = y)
    (q : VQuery) (s₁ : VPVSt × IdealPVState SimState Prefix) (s₂ : VG2St)
    (hG : G1G2Rel p prefixOfKey (patchDeriveTables keys tA tH).toVoleOracles keys s₁.1 s₁.2 s₂)
    (hnb : ¬ ((∃ j : Fin qHon, keys j ∈ s₂.queriedDeriveKeys) ∨ qHon < s₂.honMeta.length)) :
    let O := (patchDeriveTables keys tA tH).toVoleOracles
    let nfHon : Fin qHon × Context × Fin maxCtr → Nullifier :=
      fun (j, ctx, ctr) => tH.deriveFin (keys j, ctx, ctr)
    let h₂ := def2G2Handler p maxCtr qHon sim vithVerify tA.toVoleOracles nfHon
    (∀ r s₂', (r, s₂') ∈ (h₂ q s₂).support →
      (∃ j : Fin qHon, keys j ∈ s₂'.queriedDeriveKeys) ∨ qHon < s₂'.honMeta.length) ∨
    ∀ (G₁ : _ → ℝ≥0∞) (G₂ : _ → ℝ≥0∞), (∀ x, G₁ x ≤ 1) →
      (∀ r s₁' s₂', G1G2Rel p prefixOfKey O keys s₁'.1 s₁'.2 s₂' → G₁ (r, s₁') ≤ G₂ (r, s₂')) →
      (∑' x, def2G1Fused p sim vithVerify prefixOfKey O keys q s₁ x * G₁ x) ≤
        (∑' y, h₂ q s₂ y * G₂ y) + romDef2HonCost q * (ε_uov : ℝ≥0∞) := by
  classical
  intro O nfHon h₂
  rcases s₁ with ⟨pv, idSt⟩
  dsimp only at hG
  rcases q with hq | eq | dq
  · refine Or.inr fun G₁ G₂ _ hRel => le_trans ?_ le_self_add
    simp only [def2G1Fused, def2PVStep, h₂, def2G2Handler, idealPVHandler, toVolePrefixSim,
      StateT.run, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, tsum_bind_mul,
      Function.comp_def, hG.simEq]
    refine Cslib.Probability.PMF.tsum_mul_mono_support _ fun ⟨⟨_, g?⟩, _⟩ _ => ?_
    simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
    cases g? <;> exact hRel _ (_, _) _ { hG with simEq := rfl, guessesEq := by simp [hG.guessesEq] }
  · cases eq with
    | com _ | tag _ _ _ =>
      exact Or.inr fun _ _ _ hRel => by
        simpa [def2G1Fused, def2PVStep, h₂, def2G2Handler, O, VoleOracleTables.toVoleOracles,
          patchDeriveTables, StateT.run, ProbOracleComp.runWith_pure, romDef2HonCost] using
          hRel _ (_, _) _ hG
    | derive k _ _ =>
      by_cases hk : ∃ j : Fin qHon, keys j = k
      · exact Or.inl fun _ _ hs => by
          supp_cases hs [h₂, def2G2Handler]
          rcases hk with ⟨j, rfl⟩
          exact Or.inl ⟨j, List.mem_cons_self⟩
      · exact Or.inr fun _ _ _ hRel => by
          simpa [def2G1Fused, def2PVStep, h₂, def2G2Handler, O, VoleOracleTables.toVoleOracles,
            patchDeriveTables, hk, StateT.run, ProbOracleComp.runWith_pure, romDef2HonCost] using
            hRel _ (_, _) { s₂ with queriedDeriveKeys := k :: s₂.queriedDeriveKeys }
              { hG with simEq := hG.simEq }
  · cases dq with
    | keyGen =>
      refine Or.inr fun G₁ G₂ _ hRel => le_trans ?_ le_self_add
      simp only [def2G1Fused, def2PVStep, h₂, def2G2Handler, StateT.run,
        ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, PMF.map, PMF.bind_bind,
        PMF.pure_bind, tsum_bind_mul, Function.comp_def]
      refine Cslib.Probability.PMF.tsum_mul_mono_support _ fun kp hkp => ?_
      simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
      exact hRel _ (_, _) _ { hG with
        keysEq := by simp [hG.keysEq],
        keysSupp := fun kp' hm => (List.mem_append.mp hm).elim (hG.keysSupp kp')
          fun h2 => (List.mem_singleton.mp h2).symm ▸ hkp }
    | issue i ctx c =>
      refine Or.inr fun G₁ G₂ _ hRel => le_trans ?_ le_self_add
      simp only [def2G1Fused, def2PVStep, h₂, def2G2Handler, StateT.run]
      cases hki : pv.keys[i]? with
      | none =>
        simpa [hG.keysEq ▸ hki, ProbOracleComp.runWith_pure, PMF.pure_map] using hRel _ (_, _) _ hG
      | some kp =>
        simp only [hG.keysEq ▸ hki, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure,
          PMF.map, PMF.bind_bind, PMF.pure_bind, O, VoleOracleTables.toVoleOracles,
          patchDeriveTables, tsum_bind_mul, Function.comp_def]
        refine tsum_le_tsum fun salt => mul_le_mul_of_nonneg_left
          (Cslib.Probability.PMF.tsum_mul_mono_support _ fun _ _ => ?_) zero_le
        simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
        exact hRel _ (_, _) _ { hG with issuedEq := by simp [hG.issuedEq] }
    | honestIssue i ctx =>
      simp only [def2G1Fused, def2PVStep, h₂, def2G2Handler, StateT.run]
      cases hki : pv.keys[i]? with
      | none =>
        exact Or.inr fun _ _ _ hRel => by
          simpa [hG.keysEq ▸ hki, ProbOracleComp.runWith_pure, romDef2HonCost] using
            (hRel _ (_, _) _ hG).trans le_self_add
      | some kp =>
        have hki₂ : s₂.keys[i]? = some kp := hG.keysEq ▸ hki
        by_cases hlt : s₂.honMeta.length < qHon
        · refine Or.inr fun G₁ G₂ hG₁ hRel => ?_
          simp only [hki₂, hG.honLen ▸ hlt, ↓reduceDIte, romDef2HonCost, Nat.cast_one, one_mul,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_sample,
            PMF.map, PMF.bind_bind, PMF.pure_bind, tsum_bind_mul, PMF.pure_apply, ite_mul, one_mul,
            zero_mul, tsum_ite_eq, Function.comp_def, ProbComp.eval_uniform]
          exact def2G1_to_g2_honestIssue p prefixOfKey O keys hUOV hG
            (List.mem_of_getElem? hki) ctx hlt G₁ G₂ hG₁ fun r pv' idSt' s₂' h =>
              hRel r (pv', idSt') s₂' h
        · exact Or.inl fun _ _ hs => by
            supp_cases hs [hki₂]
            exact Or.inr (by
              simp only [List.length_append, List.length_singleton]
              omega)
    | honestRedeem h P ctxRed chal Bd ctr =>
      exact Or.inr fun G₁ G₂ _ hRel =>
        (def2G1_to_g2_honestRedeem p sim vithVerify prefixOfKey maxCtr hCap tA tH keys
          h P ctxRed chal Bd ctr hG (Nat.le_of_not_lt fun h => hnb (Or.inr h)) G₁ G₂
          fun r pv' idSt' s₂' h => hRel r (pv', idSt') s₂' h).trans le_self_add

end StepCoupling

private lemma def2G2_prefixHit_le [DecidableEq Prefix] [Fintype Key] [Nonempty Key]
    [Fintype Prefix] [Nonempty Prefix] [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier]
    (prefixOfKey : Key → Prefix) (maxCtr : ℕ) (B : RomDef2Budgets) {qVerify : ℕ}
    (hqV : ∀ x pf, (vithVerify x pf).IsQueryBounded qVerify) (O : VOracles)
    (nfHon : Fin B.qHon × Context × Fin maxCtr → Nullifier) (A : VAdv)
    (hB : RomDef2AdversaryBounded A B)
    (hPreBal : ∀ wHat : Prefix,
      (Finset.univ.filter fun k : Key => prefixOfKey k = wHat).card * Fintype.card Prefix ≤
        Fintype.card Key)
    {x : List VTup × VG2St}
    (hx : x ∈ (ProbOracleComp.runWith (def2G2Handler p maxCtr B.qHon sim vithVerify O nfHon) A
      ⟨sim.init, [], [], [], [], [], [], []⟩).support) :
    let keysPMF := PMF.uniformOfFintype (Fin B.qHon → Key)
    (∑' keys, keysPMF keys *
      (ProbComp.eval (evalVerifyOutputsSimH p sim vithVerify x.1
        (x.2.simState, x.2.guesses))).toOuterMeasure
        {r | PrefixHit (g2ValidPrefixes prefixOfKey keys x.2.provedOwners) r.2.2}) ≤
      ((B.qH + (B.qRedeem + B.kMax) * qVerify : ℕ) : ℝ≥0∞) * (Fintype.card Prefix : ℝ≥0∞)⁻¹ := by
  classical
  intro keysPMF
  have ⟨hOutLen, hGLen, _, _, hOwn⟩ :=
    def2G2Handler_support_bounds p sim vithVerify maxCtr B hqV O nfHon A hB hx
  let ν := ProbComp.eval (evalVerifyOutputsSimH p sim vithVerify x.1 (x.2.simState, x.2.guesses))
  rw [show (∑' keys, keysPMF keys *
        ν.toOuterMeasure {r | PrefixHit (g2ValidPrefixes prefixOfKey keys x.2.provedOwners) r.2.2})
      = ∑' r, ν r * keysPMF.toOuterMeasure
        {keys | PrefixHit (g2ValidPrefixes prefixOfKey keys x.2.provedOwners) r.2.2} by
    simp_rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    rw [tsum_swap_outer1]
    exact tsum_congr fun r => congrArg _ (tsum_congr fun keys => by
      by_cases hP : PrefixHit (g2ValidPrefixes prefixOfKey keys x.2.provedOwners) r.2.2 <;>
        simp [hP])]
  refine Cslib.Probability.PMF.tsum_mul_le_of_support ν fun r hr => ?_
  have hlenR := evalVerifyOutputsSimH_guesses_length_le p sim vithVerify hqV x.1
    (x.2.simState, x.2.guesses) r.2 r.1 hr
  dsimp only at hlenR
  have hBound : r.2.2.length ≤ B.qH + (B.qRedeem + B.kMax) * qVerify := by
    have := Nat.mul_le_mul_right qVerify hOutLen
    rw [Nat.add_mul]
    omega
  exact (toOuterMeasure_prefixHit_uniform_le prefixOfKey hPreBal x.2.provedOwners hOwn r.2.2).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hBound) zero_le)

section MainReduction

variable [DecidableEq Context] [DecidableEq Target] [DecidableEq Nullifier] [DecidableEq Prefix]
  [Fintype Key] [DecidableEq Key] [Nonempty Key] [Fintype ComDigest] [DecidableEq ComDigest]
  [Nonempty ComDigest] [Fintype Salt] [DecidableEq Salt] [Nonempty Salt] [Fintype Context]
  [Fintype Target] [Nonempty Target] [Fintype Nullifier] [Nonempty Nullifier] [Inhabited Nullifier]
  (prefixOfKey : Key → Prefix) (maxCtr : ℕ) (B : RomDef2Budgets) {qVerify : ℕ}
  (hqV : ∀ x pf, (vithVerify x pf).IsQueryBounded qVerify)
  (A : RomDef2Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
    Proof HQ HOut) (hB : RomDef2AdversaryBounded A B)

include hqV hB

private lemma def2G0_to_g1_le [DecidableEq HQ] [Fintype HOut] [Nonempty HOut] {ε_zk : ℝ≥0}
    (hZK : ∀ O,
      VoleVitH.SatisfiesPrefixUnpredictableZK (redeemRelBool p prefixOfKey O)
        (fun x pw s => ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype HOut)
          ((p.vith O).prove x pw.2) s)
        (memoize fun _ => PMF.uniformOfFintype HOut) []
        ⟨sim.init, fun x s => ProbComp.eval ((sim.simP x).run s),
          fun q s => ProbComp.eval ((sim.simH q).run s)⟩
        B.qRedeem (B.qH + (B.qRedeem + B.kMax) * qVerify) (ε_zk : ℝ)) :
    let tblPMF :=
      ProbComp.eval (sampleVoleOracles Key ComDigest Salt Context Target Nullifier maxCtr)
    let keysPMF := PMF.uniformOfFintype (Fin B.qHon → Key)
    romDef2StrongGame p prefixOfKey maxCtr B.qHon vithVerify A true ≤
      (∑' tbl, tblPMF tbl * ∑' keys, keysPMF keys *
        VoleVitH.idealPVGame (redeemRelBool p prefixOfKey tbl.toVoleOracles) (toVolePrefixSim sim)
          (def2PVProg p prefixOfKey tbl.toVoleOracles keys vithVerify A) true) +
      (ε_zk : ℝ≥0∞) +
      (∑' tbl, tblPMF tbl * ∑' keys, keysPMF keys *
        (VoleVitH.idealPVFull (redeemRelBool p prefixOfKey tbl.toVoleOracles) (toVolePrefixSim sim)
          (def2PVProg p prefixOfKey tbl.toVoleOracles keys vithVerify A)).toOuterMeasure
          {r | PrefixHit r.2.validPrefixes r.2.guesses}) := by
  intro tblPMF keysPMF
  have hPt : ∀ (tbl : VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
      (keys : Fin B.qHon → Key),
      VoleVitH.realPVGame (redeemRelBool p prefixOfKey tbl.toVoleOracles)
          (fun x pw s => ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype HOut)
            ((p.vith tbl.toVoleOracles).prove x pw.2) s)
          (memoize fun _ => PMF.uniformOfFintype HOut) []
          (def2PVProg p prefixOfKey tbl.toVoleOracles keys vithVerify A) true ≤
        VoleVitH.idealPVGame (redeemRelBool p prefixOfKey tbl.toVoleOracles) (toVolePrefixSim sim)
          (def2PVProg p prefixOfKey tbl.toVoleOracles keys vithVerify A) true +
        (ε_zk : ℝ≥0∞) +
        (VoleVitH.idealPVFull (redeemRelBool p prefixOfKey tbl.toVoleOracles) (toVolePrefixSim sim)
          (def2PVProg p prefixOfKey tbl.toVoleOracles keys vithVerify A)).toOuterMeasure
          {r | PrefixHit r.2.validPrefixes r.2.guesses} := fun tbl keys => by
    let prog := def2PVProg p prefixOfKey tbl.toVoleOracles keys vithVerify A
    have ⟨hP, hH⟩ := def2PVProg_cost_bounds p vithVerify prefixOfKey tbl.toVoleOracles keys hqV A hB
    have hAdvNN : Game.advantage
        (VoleVitH.realPVGame (redeemRelBool p prefixOfKey tbl.toVoleOracles)
          (fun x pw s => ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype HOut)
            ((p.vith tbl.toVoleOracles).prove x pw.2) s)
          (memoize fun _ => PMF.uniformOfFintype HOut) [] prog)
        (VoleVitH.idealPVGame (redeemRelBool p prefixOfKey tbl.toVoleOracles)
          (toVolePrefixSim sim) prog) ≤
        ε_zk + ((VoleVitH.idealPVFull (redeemRelBool p prefixOfKey tbl.toVoleOracles)
          (toVolePrefixSim sim) prog).toOuterMeasure
          {r | PrefixHit r.2.validPrefixes r.2.guesses}).toNNReal := by
      rw [← NNReal.coe_le_coe]
      simpa only [NNReal.coe_add, ENNReal.coe_toNNReal_eq_toReal, VoleVitH.idealPVHitProb,
        toVolePrefixSim] using hZK tbl.toVoleOracles prog hP hH
    simpa only [Game.succProbability, ENNReal.coe_add,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
      ENNReal.coe_toNNReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _), add_assoc] using
      ENNReal.coe_le_coe.mpr (Game.succProbability_le_add_of_advantage_le hAdvNN)
  simp only [romDef2StrongGame, PMF.bind_apply]
  refine (tsum_le_tsum fun tbl => mul_le_mul_of_nonneg_left
    (tsum_le_tsum fun keys => mul_le_mul_of_nonneg_left (hPt tbl keys) zero_le) zero_le).trans_eq ?_
  simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rfl

private lemma def2G1_to_g2_injective_keys (hCap : p.maxShowsCap = some maxCtr) {ε_uov : ℝ≥0}
    (hUOV : ∀ kp ∈ (ProbComp.eval p.sys.keyGen).support, ∀ y,
      ProbComp.eval (p.sys.invert kp.2 y) none ≤ ε_uov ∧
      ∀ s, some s ∈ (ProbComp.eval (p.sys.invert kp.2 y)).support → p.sys.eval kp.1 s = y)
    (post₁ : List VTup × (VPVSt × IdealPVState SimState Prefix) → ℝ≥0∞)
    (post₂ : List VTup × VG2St → ℝ≥0∞) (hle1 : ∀ y, post₁ y ≤ 1)
    {keys : Fin B.qHon → Key} (hinj : Function.Injective keys)
    (hRel : ∀ outs pv idSt s₂, idSt.sim = s₂.simState → idSt.guesses = s₂.guesses →
      idSt.validPrefixes = g2ValidPrefixes prefixOfKey keys s₂.provedOwners →
      pv.keys = s₂.keys → pv.issued = s₂.issuedComs.map (fun r => ⟨r.2.1, r.2.2.1⟩) →
      pv.honestLog = s₂.honestLog → post₁ (outs, (pv, idSt)) ≤ post₂ (outs, s₂)) :
    let tblPMF :=
      ProbComp.eval (sampleVoleOracles Key ComDigest Salt Context Target Nullifier maxCtr)
    let nfPMF := PMF.uniformOfFintype (Fin B.qHon × Context × Fin maxCtr → Nullifier)
    (∑' tbl, tblPMF tbl * ∑' r, ProbOracleComp.runWith
        (idealPVHandler (redeemRelBool p prefixOfKey tbl.toVoleOracles) (toVolePrefixSim sim))
        ((ProbOracleComp.simulateState (def2PVStep p prefixOfKey tbl.toVoleOracles keys
          vithVerify) A).run ⟨[], [], [], []⟩) ⟨sim.init, [], []⟩ r *
        post₁ (r.1.1, (r.1.2, r.2))) ≤
      (∑' tA, tblPMF tA * ∑' nfHon, nfPMF nfHon *
        ((∑' x, ProbOracleComp.runWith (def2G2Handler p maxCtr B.qHon sim vithVerify
            tA.toVoleOracles nfHon) A ⟨sim.init, [], [], [], [], [], [], []⟩ x * post₂ x) +
          (ProbOracleComp.runWith (def2G2Handler p maxCtr B.qHon sim vithVerify
            tA.toVoleOracles nfHon) A ⟨sim.init, [], [], [], [], [], [], []⟩).toOuterMeasure
            {x | ∃ j : Fin B.qHon, keys j ∈ x.2.queriedDeriveKeys})) +
      (B.qHon : ℝ≥0∞) * (ε_uov : ℝ≥0∞) := by
  classical
  intro tblPMF nfPMF
  let g1 (O) := ProbOracleComp.runWith (def2G1Fused p sim vithVerify prefixOfKey O keys) A
    (⟨[], [], [], []⟩, ⟨sim.init, [], []⟩)
  let g2 (O nfHon) := ProbOracleComp.runWith
    (def2G2Handler p maxCtr B.qHon sim vithVerify O nfHon) A ⟨sim.init, [], [], [], [], [], [], []⟩
  let wFun (x : List VTup × VG2St) : ℝ≥0∞ :=
    post₂ x + Set.indicator {x | ∃ j : Fin B.qHon, keys j ∈ x.2.queriedDeriveKeys} 1 x
  let run1 (tbl : VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr) :=
    ProbOracleComp.runWith
      (idealPVHandler (redeemRelBool p prefixOfKey tbl.toVoleOracles) (toVolePrefixSim sim))
      ((ProbOracleComp.simulateState (def2PVStep p prefixOfKey tbl.toVoleOracles keys vithVerify)
        A).run ⟨[], [], [], []⟩) ⟨sim.init, [], []⟩
  have hFuse : ∀ tbl, (∑' r, run1 tbl r * post₁ (r.1.1, (r.1.2, r.2))) =
      ∑' x, g1 tbl.toVoleOracles x * post₁ x := fun tbl => by
    rw [show g1 tbl.toVoleOracles = (run1 tbl).map fun ((outs, pv'), id') => (outs, (pv', id')) by
      dsimp only [g1, run1]
      rw [ProbOracleComp.runWith_simulateState, PMF.map_comp]
      exact (PMF.map_id _).symm, tsum_map_mul]
  have hPt : ∀ tA tH,
      (∑' x, g1 (patchDeriveTables keys tA tH).toVoleOracles x * post₁ x) ≤
        (∑' y, g2 tA.toVoleOracles (fun (j, ctx, ctr) => tH.deriveFin (keys j, ctx, ctr)) y *
          wFun y) + (B.qHon : ℝ≥0∞) * (ε_uov : ℝ≥0∞) := fun tA tH => by
    let nfHon := fun (j, ctx, ctr) => tH.deriveFin (keys j, ctx, ctr)
    let bad₂ (s : VG2St) : Prop :=
      (∃ j : Fin B.qHon, keys j ∈ s.queriedDeriveKeys) ∨ B.qHon < s.honMeta.length
    have hBound := runWith_tsum_le_of_rel
      (def2G1Fused p sim vithVerify prefixOfKey (patchDeriveTables keys tA tH).toVoleOracles keys)
      (def2G2Handler p maxCtr B.qHon sim vithVerify tA.toVoleOracles nfHon)
      (fun s₁ s₂ => G1G2Rel p prefixOfKey (patchDeriveTables keys tA tH).toVoleOracles keys s₁.1
        s₁.2 s₂) bad₂ romDef2HonCost ε_uov
      (fun q s _ s' hb hsupp =>
        have hm := (def2G2Handler_step_bounds p sim vithVerify maxCtr B.qHon hqV tA.toVoleOracles
          nfHon q s hsupp).2.2.2.1
        hb.elim (fun ⟨j, hj⟩ => Or.inl ⟨j, hm.2 _ hj⟩) fun hlt => Or.inr (lt_of_lt_of_le hlt hm.1))
      (def2G1_to_g2_step p sim vithVerify prefixOfKey maxCtr hCap tA tH keys hUOV)
      hB.honBound (s₁ := (⟨[], [], [], []⟩, ⟨sim.init, [], []⟩))
      (s₂ := ⟨sim.init, [], [], [], [], [], [], []⟩)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim,
        fun _ hm => (List.not_mem_nil hm).elim, fun _ hi _ => (Nat.not_lt_zero _ hi).elim⟩
      post₁ post₂ hle1 (fun outs _ _ hG =>
        hRel outs _ _ _ hG.simEq hG.guessesEq hG.prefixesEq hG.keysEq hG.issuedEq hG.logEq)
    have hDrop : (g2 tA.toVoleOracles nfHon).toOuterMeasure {y | bad₂ y.2} ≤
        (g2 tA.toVoleOracles nfHon).toOuterMeasure
          {y | ∃ j : Fin B.qHon, keys j ∈ y.2.queriedDeriveKeys} :=
      toOuterMeasure_le_of_support fun x hx hbad =>
        hbad.elim id fun hlt => (not_lt_of_ge (def2G2Handler_support_bounds p sim vithVerify
          maxCtr B hqV tA.toVoleOracles nfHon A hB hx).2.2.2.1 hlt).elim
    refine hBound.trans (add_le_add ((add_le_add le_rfl hDrop).trans_eq (by
      simp only [g2, nfHon, wFun, mul_add, tsum_add,
        Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator])) le_rfl)
  let embD : (Fin B.qHon × Context × Fin maxCtr) ↪ (Key × Context × Fin maxCtr) :=
    ⟨fun x => (keys x.1, x.2), fun ⟨_, _, _⟩ ⟨_, _, _⟩ hab => by
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (hinj hab.1) (Prod.ext hab.2.1 hab.2.2)⟩
  have hDist : ∀ tA : VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr,
      (∑' tH, tblPMF tH * ∑' y, g2 tA.toVoleOracles (fun (j, ctx, ctr) =>
          tH.deriveFin (keys j, ctx, ctr)) y * wFun y) =
      ∑' nfHon, nfPMF nfHon * ∑' y, g2 tA.toVoleOracles nfHon y * wFun y := fun tA => by
    rw [show nfPMF = _ from
        (Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := Nullifier) embD).symm,
      tsum_map_mul]
    simp only [tblPMF, eval_sampleVoleOracles_eq, tsum_bind_mul, tsum_map_mul,
      ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rfl
  dsimp only [run1] at hFuse
  simp_rw [hFuse]
  rw [show (∑' tbl, tblPMF tbl * ∑' x, g1 tbl.toVoleOracles x * post₁ x) =
      ∑' tA, tblPMF tA * ∑' tH, tblPMF tH *
        ∑' x, g1 (patchDeriveTables keys tA tH).toVoleOracles x * post₁ x by
    conv_lhs =>
      dsimp only [tblPMF]
      rw [← eval_patchDeriveTables_eq keys maxCtr]
    rw [tsum_bind_mul]
    exact tsum_congr fun tA => congrArg (tblPMF tA * ·) (tsum_map_mul tblPMF _ _)]
  refine (tsum_le_tsum fun tA => mul_le_mul_of_nonneg_left
    (tsum_le_tsum fun tH => mul_le_mul_of_nonneg_left (hPt tA tH) zero_le) zero_le).trans_eq ?_
  simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp_rw [hDist]
  simp only [g2, wFun, mul_add, tsum_add,
    Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]

private noncomputable abbrev def2G1Run
    (tbl : VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
    (keys : Fin B.qHon → Key) :=
  ProbOracleComp.runWith
    (idealPVHandler (redeemRelBool p prefixOfKey tbl.toVoleOracles) (toVolePrefixSim sim))
    ((ProbOracleComp.simulateState (def2PVStep p prefixOfKey tbl.toVoleOracles keys vithVerify)
      A).run ⟨[], [], [], []⟩) ⟨sim.init, [], []⟩

private lemma def2G1_to_g2_post_le (hCap : p.maxShowsCap = some maxCtr) {ε_uov : ℝ≥0}
    (hUOV : ∀ kp ∈ (ProbComp.eval p.sys.keyGen).support, ∀ y,
      ProbComp.eval (p.sys.invert kp.2 y) none ≤ ε_uov ∧
      ∀ s, some s ∈ (ProbComp.eval (p.sys.invert kp.2 y)).support → p.sys.eval kp.1 s = y)
    (post₁ : List VTup × (VPVSt × IdealPVState SimState Prefix) → ℝ≥0∞)
    (post₂ : (Fin B.qHon → Key) → List VTup × VG2St → ℝ≥0∞) (hle1 : ∀ y, post₁ y ≤ 1)
    (hRel : ∀ keys outs pv idSt s₂, idSt.sim = s₂.simState → idSt.guesses = s₂.guesses →
      idSt.validPrefixes = g2ValidPrefixes prefixOfKey keys s₂.provedOwners →
      pv.keys = s₂.keys → pv.issued = s₂.issuedComs.map (fun r => ⟨r.2.1, r.2.2.1⟩) →
      pv.honestLog = s₂.honestLog → post₁ (outs, (pv, idSt)) ≤ post₂ keys (outs, s₂)) :
    let tblPMF :=
      ProbComp.eval (sampleVoleOracles Key ComDigest Salt Context Target Nullifier maxCtr)
    let keysPMF := PMF.uniformOfFintype (Fin B.qHon → Key)
    let nfPMF := PMF.uniformOfFintype (Fin B.qHon × Context × Fin maxCtr → Nullifier)
    (∑' tbl, tblPMF tbl * ∑' keys, keysPMF keys *
      ∑' r, def2G1Run p sim vithVerify prefixOfKey maxCtr B A tbl keys r *
          post₁ (r.1.1, (r.1.2, r.2))) ≤
      (∑' tA, tblPMF tA * ∑' nfHon, nfPMF nfHon *
        ∑' x, ProbOracleComp.runWith
            (def2G2Handler p maxCtr B.qHon sim vithVerify tA.toVoleOracles nfHon) A
            ⟨sim.init, [], [], [], [], [], [], []⟩ x *
            (∑' keys, keysPMF keys * post₂ keys x)) +
      (B.qHon : ℝ≥0∞) * (ε_uov : ℝ≥0∞) +
      ((B.qHon.choose 2 + B.qHon * B.qDerive : ℕ) : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹ := by
  classical
  intro tblPMF keysPMF nfPMF
  let μG1 := def2G1Run p sim vithVerify prefixOfKey maxCtr B A
  let μG2 (tA : VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr) nfHon :=
    ProbOracleComp.runWith (def2G2Handler p maxCtr B.qHon sim vithVerify tA.toVoleOracles nfHon) A
      ⟨sim.init, [], [], [], [], [], [], []⟩
  have hkeys : ∀ keys, keysPMF keys * (∑' tbl, tblPMF tbl * ∑' r, μG1 tbl keys r *
        post₁ (r.1.1, (r.1.2, r.2))) ≤
      Set.indicator {k : Fin B.qHon → Key | ¬ Function.Injective k} keysPMF keys +
      keysPMF keys * ((∑' tA, tblPMF tA * ∑' nfHon, nfPMF nfHon *
        ((∑' x, μG2 tA nfHon x * post₂ keys x) +
          (μG2 tA nfHon).toOuterMeasure {x | ∃ j : Fin B.qHon, keys j ∈ x.2.queriedDeriveKeys})) +
        (B.qHon : ℝ≥0∞) * (ε_uov : ℝ≥0∞)) := fun keys => by
    by_cases hinj : Function.Injective keys
    · rw [Set.indicator_of_notMem (not_not.mpr hinj), zero_add]
      exact mul_le_mul_of_nonneg_left (def2G1_to_g2_injective_keys p sim vithVerify prefixOfKey
        maxCtr B hqV A hB hCap hUOV post₁ (post₂ keys) hle1 hinj (hRel keys)) zero_le
    · rw [Set.indicator_of_mem (hinj : keys ∈ {k | ¬ Function.Injective k})]
      exact (mul_le_of_le_one_right zero_le (Cslib.Probability.PMF.tsum_mul_le_of_forall_le tblPMF
        fun tbl => Cslib.Probability.PMF.tsum_mul_le_of_forall_le (μG1 tbl keys)
          fun r => hle1 (r.1.1, (r.1.2, r.2)))).trans le_self_add
  have hDeriveHit : (∑' keys, keysPMF keys * ∑' tA, tblPMF tA * ∑' nfHon, nfPMF nfHon *
        (μG2 tA nfHon).toOuterMeasure {x | ∃ j : Fin B.qHon, keys j ∈ x.2.queriedDeriveKeys}) ≤
      ((B.qHon * B.qDerive : ℕ) : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹ := by
    simp_rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    rw [tsum_swap_outer3]
    refine Cslib.Probability.PMF.tsum_mul_le_of_forall_le tblPMF fun tA =>
      Cslib.Probability.PMF.tsum_mul_le_of_forall_le nfPMF fun nfHon =>
        Cslib.Probability.PMF.tsum_mul_le_of_support (μG2 tA nfHon) fun x hx => ?_
    have hdl := (def2G2Handler_support_bounds p sim vithVerify maxCtr B hqV
      tA.toVoleOracles nfHon A hB hx).2.2.1
    rw [show (∑' keys, keysPMF keys *
          Set.indicator {x | ∃ j : Fin B.qHon, keys j ∈ x.2.queriedDeriveKeys} 1 x) =
        keysPMF.toOuterMeasure {keys | ∃ j : Fin B.qHon, keys j ∈ x.2.queriedDeriveKeys} by
      rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      exact tsum_congr fun keys => by
        by_cases hD : ∃ j : Fin B.qHon, keys j ∈ x.2.queriedDeriveKeys <;> simp [hD]]
    refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_pi_exists_mem_le _).trans ?_
    simpa [div_eq_mul_inv, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdl) zero_le) zero_le
  rw [tsum_swap_outer1]
  have hSum := tsum_le_tsum hkeys
  rw [tsum_add, ← PMF.toOuterMeasure_apply] at hSum
  simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] at hSum
  rw [tsum_swap_outer3 keysPMF tblPMF nfPMF] at hSum
  refine (hSum.trans (add_le_add
    (by simpa only [Fintype.card_fin, div_eq_mul_inv] using
      Cslib.Probability.PMF.toOuterMeasure_not_injective_uniformOfFintype_le (Fin B.qHon) Key)
    (add_le_add (add_le_add le_rfl hDeriveHit) le_rfl))).trans_eq ?_
  simp only [Nat.cast_add, add_mul]
  ring

/-- Combined `G_0` to `G_2` reduction bound in canonical `Game.succProbability` / `ℝ≥0` form. -/
lemma def2G0_to_g2_le [DecidableEq HQ] [Fintype HOut] [Nonempty HOut] [Fintype Prefix]
    [Nonempty Prefix] (hCap : p.maxShowsCap = some maxCtr)
    (hPreBal : ∀ wHat : Prefix,
      (Finset.univ.filter fun k : Key => prefixOfKey k = wHat).card * Fintype.card Prefix ≤
        Fintype.card Key)
    {ε_zk ε_uov : ℝ≥0}
    (hZK : ∀ O,
      VoleVitH.SatisfiesPrefixUnpredictableZK (redeemRelBool p prefixOfKey O)
        (fun x pw s => ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype HOut)
          ((p.vith O).prove x pw.2) s)
        (memoize fun _ => PMF.uniformOfFintype HOut) []
        ⟨sim.init, fun x s => ProbComp.eval ((sim.simP x).run s),
          fun q s => ProbComp.eval ((sim.simH q).run s)⟩
        B.qRedeem (B.qH + (B.qRedeem + B.kMax) * qVerify) (ε_zk : ℝ))
    (hUOV : ∀ kp ∈ (ProbComp.eval p.sys.keyGen).support, ∀ y,
      ProbComp.eval (p.sys.invert kp.2 y) none ≤ ε_uov ∧
      ∀ s, some s ∈ (ProbComp.eval (p.sys.invert kp.2 y)).support → p.sys.eval kp.1 s = y) :
    Game.succProbability (romDef2StrongGame p prefixOfKey maxCtr B.qHon vithVerify A) ≤
      Game.succProbability (def2G2Game p maxCtr B.qHon sim vithVerify A) +
      ε_zk +
      ((B.qH + (B.qRedeem + B.kMax) * qVerify : ℕ) : ℝ≥0) * (Fintype.card Prefix : ℝ≥0)⁻¹ +
      2 * (B.qHon : ℝ≥0) * ε_uov +
      2 * ((B.qHon.choose 2 + B.qHon * B.qDerive : ℕ) : ℝ≥0) * (Fintype.card Key : ℝ≥0)⁻¹ := by
  classical
  let tblPMF :=
    ProbComp.eval (sampleVoleOracles Key ComDigest Salt Context Target Nullifier maxCtr)
  let keysPMF := PMF.uniformOfFintype (Fin B.qHon → Key)
  let qH' : ℕ := B.qH + (B.qRedeem + B.kMax) * qVerify
  let badKey : ℝ≥0∞ :=
    ((B.qHon.choose 2 + B.qHon * B.qDerive : ℕ) : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹
  let pvFull (tbl : VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
      (keys : Fin B.qHon → Key) :=
    VoleVitH.idealPVFull (redeemRelBool p prefixOfKey tbl.toVoleOracles) (toVolePrefixSim sim)
      (def2PVProg p prefixOfKey tbl.toVoleOracles keys vithVerify A)
  let run1 := def2G1Run p sim vithVerify prefixOfKey maxCtr B A
  let postWin₁ (x : List VTup × (VPVSt × IdealPVState SimState Prefix)) :=
    ((ProbComp.eval (evalVerifyOutputsSimH p sim vithVerify x.1 (x.2.2.sim, x.2.2.guesses))).map
      fun (allOk, _) => def2AcceptStrongList (x.2.1.keys.map IHAT.KeyPair.pk) x.2.1.issued
        x.2.1.honestLog x.1 allOk) true
  let postWin₂ (x : List VTup × VG2St) :=
    ((ProbComp.eval (evalVerifyOutputsSimH p sim vithVerify x.1 (x.2.simState, x.2.guesses))).map
      fun (allOk, _) => def2AcceptStrongList (x.2.keys.map IHAT.KeyPair.pk)
        (x.2.issuedComs.map fun r => ⟨r.2.1, r.2.2.1⟩) x.2.honestLog x.1 allOk) true
  let postHit₁ (x : List VTup × (VPVSt × IdealPVState SimState Prefix)) :=
    (ProbComp.eval (evalVerifyOutputsSimH p sim vithVerify x.1
      (x.2.2.sim, x.2.2.guesses))).toOuterMeasure {r | PrefixHit x.2.2.validPrefixes r.2.2}
  let postHit₂ (keys : Fin B.qHon → Key) (x : List VTup × VG2St) :=
    (ProbComp.eval (evalVerifyOutputsSimH p sim vithVerify x.1
      (x.2.simState, x.2.guesses))).toOuterMeasure
      {r | PrefixHit (g2ValidPrefixes prefixOfKey keys x.2.provedOwners) r.2.2}
  have hWinG2 : (∑' tbl, tblPMF tbl * ∑' keys, keysPMF keys *
        ((pvFull tbl keys).map Prod.fst) true) ≤
      def2G2Game p maxCtr B.qHon sim vithVerify A true +
        (B.qHon : ℝ≥0∞) * (ε_uov : ℝ≥0∞) + badKey := by
    simp_rw [show ∀ tbl keys, ((pvFull tbl keys).map Prod.fst) true =
        ∑' r, run1 tbl keys r * postWin₁ (r.1.1, (r.1.2, r.2)) from fun _ _ => by
      simp only [pvFull, run1, VoleVitH.idealPVFull, def2PVProg, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_pure, runWith_verifyOutputsPV_ideal, PMF.map, PMF.pure_bind,
        PMF.bind_bind, PMF.bind_apply, Function.comp_def]
      rfl]
    refine (def2G1_to_g2_post_le p sim vithVerify prefixOfKey maxCtr B hqV A hB hCap hUOV postWin₁
      (fun _ => postWin₂) (fun _ => PMF.coe_le_one _ _)
      (fun _ _ _ _ _ h1 h2 _ h4 h5 h6 => by simp [postWin₁, postWin₂, h1, h2, h4, h5, h6])).trans_eq
      (by
        congr 2
        simp only [def2G2Game, PMF.bind_apply, postWin₂, ENNReal.tsum_mul_right, PMF.tsum_coe,
          one_mul])
  have hHitG2 : (∑' tbl, tblPMF tbl * ∑' keys, keysPMF keys *
        (pvFull tbl keys).toOuterMeasure {r | PrefixHit r.2.validPrefixes r.2.guesses}) ≤
      (qH' : ℝ≥0∞) * (Fintype.card Prefix : ℝ≥0∞)⁻¹ +
        (B.qHon : ℝ≥0∞) * (ε_uov : ℝ≥0∞) + badKey := by
    simp_rw [show ∀ tbl keys,
        (pvFull tbl keys).toOuterMeasure {r | PrefixHit r.2.validPrefixes r.2.guesses} =
        ∑' r, run1 tbl keys r * postHit₁ (r.1.1, (r.1.2, r.2)) from fun _ _ => by
      simp only [pvFull, run1, VoleVitH.idealPVFull, def2PVProg, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_pure, runWith_verifyOutputsPV_ideal, PMF.bind_map,
        PMF.toOuterMeasure_bind_apply, postHit₁, Function.comp_def]
      refine tsum_congr fun ⟨⟨_, _⟩, id'⟩ => congrArg _ ?_
      rw [PMF.toOuterMeasure_apply]
      exact tsum_congr fun a => by
        rw [PMF.toOuterMeasure_pure_apply]
        by_cases hH : PrefixHit id'.validPrefixes a.2.2 <;> simp [hH]]
    refine (def2G1_to_g2_post_le p sim vithVerify prefixOfKey maxCtr B hqV A hB hCap hUOV postHit₁
      postHit₂ (fun _ => PMF.toOuterMeasure_le_one _ _)
      (fun _ _ _ _ _ h1 h2 h3 _ _ _ => by simp [postHit₁, postHit₂, h1, h2, h3])).trans
      (add_le_add (add_le_add ?_ le_rfl) le_rfl)
    exact Cslib.Probability.PMF.tsum_mul_le_of_forall_le tblPMF fun tA =>
      Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun nfHon =>
        Cslib.Probability.PMF.tsum_mul_le_of_support _ fun x hx =>
          def2G2_prefixHit_le p sim vithVerify prefixOfKey maxCtr B hqV tA.toVoleOracles
            nfHon A hB hPreBal hx
  have hTotal : romDef2StrongGame p prefixOfKey maxCtr B.qHon vithVerify A true ≤
      def2G2Game p maxCtr B.qHon sim vithVerify A true + (ε_zk : ℝ≥0∞) +
        (qH' : ℝ≥0∞) * (Fintype.card Prefix : ℝ≥0∞)⁻¹ + 2 * (B.qHon : ℝ≥0∞) * (ε_uov : ℝ≥0∞) +
        2 * ((B.qHon.choose 2 + B.qHon * B.qDerive : ℕ) : ℝ≥0∞) *
          (Fintype.card Key : ℝ≥0∞)⁻¹ := by
    refine ((def2G0_to_g1_le p sim vithVerify prefixOfKey maxCtr B hqV A hB hZK).trans
      (add_le_add (add_le_add hWinG2 le_rfl) hHitG2)).trans_eq ?_
    dsimp only [badKey]
    ring
  ennreal_to_nnreal [Game.succProbability, qH'] using hTotal

end MainReduction
end WithParams
end G0ToG2Proofs

end Cslib.Crypto.AnonymousToken.VoleIHAT.Internal
