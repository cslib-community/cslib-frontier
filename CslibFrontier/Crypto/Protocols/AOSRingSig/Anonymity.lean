/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.AOSRingSig.CDSAnonymity
public import CslibFrontier.Crypto.Protocols.AOSRingSig.AOSAnonymityCore
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.Negligible

/-!
# Word-Level ROM Games and Signer Anonymity of CDS-Style and AOS Ring Signatures

This module defines the word-level ROM EUF-CMA (`RingEUFCMA`) and adaptive full-key-exposure
signer anonymity (`RingAnonymous`) security games for `cdsRingSign`/`cdsRingVerify` and
`aosRingSign`/`aosRingVerify`, together with shared ideal-signing / game helpers and unconditional
adaptive signer anonymity proofs (`cdsRingAnonymous` and `aosRingAnonymous`).

## Scope

This module models **fixed-ring** ROM unforgeability (`RingEUFCMA`) and adaptive full-key-exposure
signer anonymity (`RingAnonymous`) over an honestly generated homogeneous Schnorr ring `ringKeyGen`:
no `Corrupt` oracle is exposed in `ringEufCmaGame`, and neither game models chosen subrings,
adversarially generated public keys, or heterogeneous RSA/discrete-log rings (in contrast to
Abe–Ohkubo–Suzuki, ASIACRYPT 2002, and Bender–Katz–Morselli 2006).

## Main definitions

* `Cslib.Crypto.Protocols.AOSRingSig.ringEufCmaGame`,
  `Cslib.Crypto.Protocols.AOSRingSig.RingEUFCMA`: word-level ROM existential unforgeability game
  and asymptotic security predicate.
* `Cslib.Crypto.Protocols.AOSRingSig.ringAnonGame`,
  `Cslib.Crypto.Protocols.AOSRingSig.RingAnonymous`: word-level full-key-exposure ROM signer
  anonymity game and asymptotic indistinguishability predicate.

## Main results

* `Cslib.Crypto.Protocols.AOSRingSig.cdsRingAnonymous`: CDS-style word-ROM signer anonymity.
* `Cslib.Crypto.Protocols.AOSRingSig.aosRingAnonymous`: homogeneous Schnorr AOS word-ROM signer
  anonymity.
-/

public section

namespace Cslib.Crypto.Protocols.AOSRingSig

open Turing.MultiTapeTM
open Cslib.Crypto
open Cslib.Crypto.Game
open Cslib.Crypto.Protocols.ROMSignature
open Cslib.OracleComp
open Cslib.Probability
open Cslib.RandomOracle
open scoped NNReal

section AOSSimulator

variable (F : PrimeOrderGroupFamily)

private lemma uniform_pi_toOuterMeasure_le_inv {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty β] [DecidableEq α] (i : α) (P : (α → β) → Prop)
    (hinj : ∀ f₁ f₂ : α → β, P f₁ → P f₂ →
      Function.update f₁ i (Classical.arbitrary β) =
        Function.update f₂ i (Classical.arbitrary β) → f₁ = f₂) :
    (PMF.uniformOfFintype (α → β)).toOuterMeasure {f | P f} ≤ (Fintype.card β : ENNReal)⁻¹ := by
  classical
  let b₀ : β := Classical.arbitrary β
  let S₀ : Finset (α → β) := Finset.univ.filter fun f => f i = b₀
  have heq : (β × {f : α → β // f ∈ S₀}) ≃ (α → β) :=
    { toFun := fun ⟨b, f, _⟩ => Function.update f i b
      invFun := fun f => (f i, ⟨Function.update f i b₀, by simp [S₀]⟩)
      left_inv := fun ⟨b, f, hf⟩ => Prod.ext (by simp) (Subtype.ext (by
        have hfi : f i = b₀ := (Finset.mem_filter.mp hf).2
        ext j; by_cases hj : j = i <;> simp [hj, hfi]))
      right_inv := fun f => by ext j; by_cases hj : j = i <;> simp [hj] }
  have hcardEq : Fintype.card (α → β) = Fintype.card β * S₀.card := by
    simpa [Fintype.card_prod, Fintype.card_coe] using (Fintype.card_congr heq).symm
  have hcardLe : (Finset.univ.filter P).card ≤ S₀.card :=
    Finset.card_le_card_of_injOn (fun f => Function.update f i b₀)
      (fun f _ => by simp [S₀])
      (fun f₁ h₁ f₂ h₂ h => hinj f₁ f₂ (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 h)
  have hS0pos : 0 < S₀.card := Finset.card_pos.mpr ⟨fun _ => b₀, by simp [S₀]⟩
  rw [PMF.toOuterMeasure_apply]
  have hsum : (∑' f : α → β, ({f : α → β | P f}.indicator (PMF.uniformOfFintype (α → β))) f) =
      ((Finset.univ.filter P).card : ENNReal) * (Fintype.card (α → β) : ENNReal)⁻¹ := by
    rw [tsum_fintype]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, PMF.uniformOfFintype_apply]
    simp [Finset.sum_ite, nsmul_eq_mul]
  rw [hsum, hcardEq, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inr (Nat.cast_ne_zero.mpr hS0pos.ne'))]
  calc
    ((Finset.univ.filter P).card : ENNReal) *
        ((Fintype.card β : ENNReal)⁻¹ * (S₀.card : ENNReal)⁻¹)
      = ((Fintype.card β : ENNReal)⁻¹) *
          (((Finset.univ.filter P).card : ENNReal) * (S₀.card : ENNReal)⁻¹) := by ring
    _ ≤ (Fintype.card β : ENNReal)⁻¹ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        rw [ENNReal.mul_inv_le_iff (Nat.cast_ne_zero.mpr hS0pos.ne') (ENNReal.natCast_ne_top _)]
        simpa using (Nat.cast_le (α := ENNReal)).mpr hcardLe
    _ = (Fintype.card β : ENNReal)⁻¹ := mul_one _

private lemma aosSimPt_coord_inj {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d) (msg : List Bool)
    (hs : Fin m → BitString w) (i : Fin m) {ss₁ ss₂ : Fin m → ZMod (F.order d)}
    (h : aosSimPt F d ringW ringElems msg hs ss₁ i =
      aosSimPt F d ringW ringElems msg hs ss₂ i) : ss₁ i = ss₂ i := by
  have h1 := congrArg RingHashInput.point (encRingHashInput.injective h)
  have h2 := F.encode_injective d h1
  exact F.smul_generator_injective d (sub_left_injective h2)

private lemma aosSimTbl_bad_per_hs_pairs {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d) (msg : List Bool)
    (hs : Fin m → BitString w) :
    (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).toOuterMeasure
        {ss | ∃ i ∈ Finset.univ, ∃ j ∈ Finset.univ, i ≠ j ∧
          aosSimPt F d ringW ringElems msg hs ss i =
            aosSimPt F d ringW ringElems msg hs ss j} ≤
      (m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  simpa using PMF.toOuterMeasure_exists_pair_le
    (PMF.uniformOfFintype (Fin m → ZMod (F.order d))) (Finset.univ : Finset (Fin m))
    (fun ss i j => aosSimPt F d ringW ringElems msg hs ss i =
      aosSimPt F d ringW ringElems msg hs ss j)
    (fun _ _ _ h => h.symm) fun i _ j _ hne =>
      (uniform_pi_toOuterMeasure_le_inv i
        (fun ss => aosSimPt F d ringW ringElems msg hs ss i =
          aosSimPt F d ringW ringElems msg hs ss j) fun ss₁ ss₂ h₁ h₂ hup => by
          have hj : ss₁ j = ss₂ j := by simpa [hne.symm] using congrFun hup j
          have hptj : aosSimPt F d ringW ringElems msg hs ss₁ j =
              aosSimPt F d ringW ringElems msg hs ss₂ j := by simp [aosSimPt, hj]
          have hi : ss₁ i = ss₂ i :=
            aosSimPt_coord_inj F ringW ringElems msg hs i ((h₁.trans hptj).trans h₂.symm)
          ext k; by_cases hk : k = i
          · subst hk; exact hi
          · exact by simpa [hk] using congrFun hup k).trans_eq (by simp [ZMod.card])

lemma aosSimTbl_bad_per_hs {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d) (msg : List Bool)
    (st0 : AOSTblState w) (hs : Fin m → BitString w) :
    (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).toOuterMeasure
        {ss | aosSimBad st0 (aosSimPt F d ringW ringElems msg hs ss) = true} ≤
      (m * st0.val.2.card + m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let uSS := PMF.uniformOfFintype (Fin m → ZMod (F.order d))
  have hsub : {ss | aosSimBad st0 (aosSimPt F d ringW ringElems msg hs ss) = true} ⊆
      (⋃ i : Fin m, {ss | aosSimPt F d ringW ringElems msg hs ss i ∈ st0.val.2.toList}) ∪
        {ss | ∃ i ∈ Finset.univ, ∃ j ∈ Finset.univ, i ≠ j ∧
          aosSimPt F d ringW ringElems msg hs ss i =
            aosSimPt F d ringW ringElems msg hs ss j} := by
    intro ss hss
    simp only [aosSimBad, Bool.or_eq_true, decide_eq_true_eq, Set.mem_ofPred_eq] at hss
    rcases hss with ⟨i, hi⟩ | ⟨i, j, hne, heq⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, Finset.mem_toList.mpr (st0.property _ hi)⟩)
    · exact Or.inr ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, hne, heq⟩
  have hpoint : ∀ (i : Fin m) (pt : List Bool),
      uSS.toOuterMeasure {ss | aosSimPt F d ringW ringElems msg hs ss i = pt} ≤
        (F.order d : ENNReal)⁻¹ := fun i pt =>
    (uniform_pi_toOuterMeasure_le_inv i (fun ss => aosSimPt F d ringW ringElems msg hs ss i = pt)
      fun ss₁ ss₂ h₁ h₂ hup => by
        ext k; by_cases hk : k = i
        · subst hk; exact aosSimPt_coord_inj F ringW ringElems msg hs k (h₁.trans h₂.symm)
        · exact by simpa [hk] using congrFun hup k).trans_eq (by simp [ZMod.card])
  have h1 : uSS.toOuterMeasure
      (⋃ i : Fin m, {ss | aosSimPt F d ringW ringElems msg hs ss i ∈ st0.val.2.toList}) ≤
      (m * st0.val.2.card : ℕ) * (F.order d : ENNReal)⁻¹ := by
    refine (MeasureTheory.measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    calc ∑ i : Fin m, uSS.toOuterMeasure
          {ss | aosSimPt F d ringW ringElems msg hs ss i ∈ st0.val.2.toList}
        ≤ ∑ _i : Fin m, (st0.val.2.toList.length : ENNReal) * (F.order d : ENNReal)⁻¹ :=
          Finset.sum_le_sum fun i _ => PMF.toOuterMeasure_mem_list_le uSS _ (hpoint i) _
      _ = (m * st0.val.2.card : ℕ) * (F.order d : ENNReal)⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  calc uSS.toOuterMeasure _
      ≤ uSS.toOuterMeasure
          ((⋃ i : Fin m, {ss | aosSimPt F d ringW ringElems msg hs ss i ∈ st0.val.2.toList}) ∪
            {ss | ∃ i ∈ Finset.univ, ∃ j ∈ Finset.univ, i ≠ j ∧
              aosSimPt F d ringW ringElems msg hs ss i =
                aosSimPt F d ringW ringElems msg hs ss j}) := uSS.toOuterMeasure.mono hsub
    _ ≤ _ + _ := MeasureTheory.measure_union_le _ _
    _ ≤ (m * st0.val.2.card : ℕ) * (F.order d : ENNReal)⁻¹ +
          (m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ :=
        add_le_add h1 (aosSimTbl_bad_per_hs_pairs F ringW ringElems msg hs)
    _ = (m * st0.val.2.card + m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ := by
        rw [← add_mul, Nat.cast_add]

private lemma aosSimTbl_bad_step_true {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (word : List Bool) (st0 : AOSTblState w) :
    (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems) (true, word)
        (st0, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} = 0 := by
  rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
  rintro ⟨a1, st1, b1⟩
  cases b1 with
  | false => simp [OracleComp.FlagBad]
  | true =>
    simp only [OracleComp.FlagBad, Set.mem_ofPred_eq, ↓reduceIte, Set.indicator_of_mem,
      PMF.apply_eq_zero_iff, OracleComp.withBadFlag, aosSimTblKernel, PMF.mem_support_map_iff]
    rintro ⟨⟨_, _, _⟩, hx1, -, _, hfl⟩
    cases hlk : st0.val.1 word <;> simp_all

lemma aosSimTbl_bad_bind_true_le {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (msg : List Bool) (st0 : AOSTblState w) :
    ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun ss =>
      (PMF.uniformOfFintype (Fin m → BitString w)).map fun hs =>
        aosSimBad st0 (aosSimPt F d ringW ringElems msg hs ss)) true ≤
      (m * st0.val.2.card + m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ := by
  let uHS := PMF.uniformOfFintype (Fin m → BitString w)
  simp_rw [← PMF.bind_pure_comp, Function.comp_def]
  rw [PMF.bind_comm]
  simp only [PMF.bind_apply]
  have hsum : (∑' hs : Fin m → BitString w, uHS hs *
      (∑' ss : Fin m → ZMod (F.order d),
        PMF.uniformOfFintype (Fin m → ZMod (F.order d)) ss *
          PMF.pure (aosSimBad st0 (aosSimPt F d ringW ringElems msg hs ss)) true)) =
      ∑' hs : Fin m → BitString w, uHS hs *
        (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).toOuterMeasure
          {ss | aosSimBad st0 (aosSimPt F d ringW ringElems msg hs ss) = true} := by
    refine tsum_congr fun hs => congrArg (uHS hs * ·) ?_
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun ss => ?_
    by_cases h : aosSimBad st0 (aosSimPt F d ringW ringElems msg hs ss) = true <;>
      simp [PMF.pure_apply, h]
  rw [hsum]
  calc ∑' hs, uHS hs * _
      ≤ ∑' hs, uHS hs * ((m * st0.val.2.card + m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹) :=
        tsum_le_tsum fun hs => mul_le_mul_of_nonneg_left
          (aosSimTbl_bad_per_hs F ringW ringElems msg st0 hs) bot_le
    _ = (m * st0.val.2.card + m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ := by
        rw [ENNReal.tsum_mul_right, uHS.tsum_coe, one_mul]

private lemma aosSimTbl_bad_step_false_valid {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (word : List Bool) (st0 : AOSTblState w)
    (hcond : ((encRingAnonQuery (decoderRingAnonQuery.decode word) == word) &&
      ((decoderRingAnonQuery.decode word).i0 < ringW.length) &&
      ((decoderRingAnonQuery.decode word).i1 < ringW.length)) = true) :
    (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems) (false, word)
        (st0, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤
      (m * st0.val.2.card + m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ := by
  set q := decoderRingAnonQuery.decode word
  have hmap : (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems)
      (false, word) (st0, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} =
      ((OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems)
        (false, word) (st0, false)).map fun x => x.2.2) true := by
    rw [PMF.toOuterMeasure_apply, PMF.map_apply]
    exact tsum_congr fun x => by by_cases hx : x.2.2 = true <;> simp [OracleComp.FlagBad, hx]
  rw [hmap]
  simp only [OracleComp.withBadFlag, aosSimTblKernel, Bool.false_eq_true, ↓reduceIte,
    Bool.false_or]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
  simp only [PMF.map_comp, Function.comp_def, PMF.map_bind]
  exact aosSimTbl_bad_bind_true_le F ringW ringElems q.msg st0

private lemma aosSimTbl_bad_step_le {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (req : Bool × List Bool) (st : AOSTblState w × Bool) (hst : ¬OracleComp.FlagBad st) :
    (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems) req st).toOuterMeasure
        {x | OracleComp.FlagBad x.2} ≤
      ((if req.1 then 0 else m) * st.1.val.2.card + (if req.1 then 0 else m).choose 2 : ℕ) *
        (F.order d : ENNReal)⁻¹ := by
  rcases st with ⟨st0, b0⟩
  have hb0 : b0 = false := by cases b0 <;> simp_all [OracleComp.FlagBad]
  subst hb0
  rcases req with ⟨op, word⟩
  cases op with
  | true => rw [aosSimTbl_bad_step_true]; exact bot_le
  | false =>
    dsimp only
    by_cases hcond : ((encRingAnonQuery (decoderRingAnonQuery.decode word) == word) &&
        ((decoderRingAnonQuery.decode word).i0 < ringW.length) &&
        ((decoderRingAnonQuery.decode word).i1 < ringW.length)) = true
    · exact aosSimTbl_bad_step_false_valid F ringW ringElems word st0 hcond
    · have hz : (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems) (false, word)
          (st0, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} = 0 := by
        rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
        intro x
        simp only [OracleComp.withBadFlag, aosSimTblKernel, Bool.false_eq_true, ↓reduceIte,
          Bool.false_or]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
        by_cases hx : OracleComp.FlagBad x.2
        · have hne : x ≠ ([], st0, false) := fun heq => by
            rw [heq] at hx; exact absurd hx (by simp [OracleComp.FlagBad])
          simp [hne]
        · simp [hx]
      rw [hz]; exact bot_le

lemma isCostBounded_scale_elim {ι : Type} {spec : ι → Type} {α : Type}
    {prog : ProbOracleComp spec α} {B : ℕ} (hb : ProbOracleComp.IsQueryBounded prog B)
    (c : ℕ) (cost : ι → ℕ) (hc : ∀ q, cost q ≤ c) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) prog (B * c) := by
  have hmul : ∀ {n : ℕ} {p : ProbOracleComp spec α},
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) p n →
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => c)) p (n * c) := by
    intro n p hp
    induction hp with
    | pure a n => exact OracleComp.IsCostBounded.pure a _
    | liftBind q cont n hcont ih =>
      cases q with
      | inl s => simpa using OracleComp.IsCostBounded.liftBind (Sum.inl s) cont (n * c) ih
      | inr q => simpa [add_mul] using OracleComp.IsCostBounded.liftBind (Sum.inr q) cont (n * c) ih
  exact (hmul hb).of_le fun q => by cases q <;> simp [hc]

lemma runWith_map_snd {Query : Type} {spec : Query → Type} {σ₁ σ₂ α : Type}
    (h₁ : (q : Query) → StateT σ₁ PMF (spec q))
    (h₂ : (q : Query) → StateT σ₂ PMF (spec q))
    (f : σ₁ → σ₂) (hf : ∀ q s, (h₁ q s).map (Prod.map id f) = h₂ q (f s))
    {prog : ProbOracleComp spec α} {B : ℕ} (hb : ProbOracleComp.IsQueryBounded prog B) (s : σ₁) :
    (ProbOracleComp.runWith h₁ prog s).map (Prod.map id f) =
      ProbOracleComp.runWith h₂ prog (f s) := by
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  induction hb generalizing s with
  | pure a _ => simp
  | liftBind q _ _ _ ih =>
    simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      OracleComp.sumHandler, Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    rcases q with k | q
    · dsimp only [StateT.lift]
      simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
        PMF.bind_bind, PMF.pure_bind]
      exact congrArg (PMF.bind (ProbComp.unifOracle k)) (funext fun r => ih r s)
    · dsimp only; rw [← hf q s, PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun p => ih p.1 p.2)

private lemma aosAnon_real_to_ideal {n : ℕ} {d : F.Desc} {w m B : ℕ}
    (dist : (List (List Bool) × List (List Bool)) → FunctionOracleComp Bool Bool)
    (hb : ∀ keys, ProbOracleComp.IsQueryBounded (dist keys) B) :
    Game.advantage
      ((ringIdealKeyGen F d m).bind fun keys => (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith (ringAnonStep F (aosRingSign F) n d w keys.1 keys.2 b)
          (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b)))
      ((ringIdealKeyGen F d m).bind fun keys => (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith
          (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w keys.1 keys.2 b)
          (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b))) ≤
      (B : ℝ≥0) * (((m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
  refine Game.advantage_bind_le_of_support _ _ _ fun keys hk =>
    Game.advantage_bind_le_of_support _ _ _ fun b _ => ?_
  obtain ⟨hlen, _, _⟩ := mem_support_ringIdealKeyGen F hk
  have hstep : ∀ q s, CloseTo
      (ringAnonStep F (aosRingSign F) n d w keys.1 keys.2 b q s)
      (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w keys.1 keys.2 b q s)
      (((m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := fun q s => by
    rcases q with ⟨op, word⟩
    cases op with
    | true => exact (CloseTo.refl _).mono (bot_le : (0 : ENNReal) ≤ _)
    | false =>
      simp only [ringAnonStep, Bool.false_eq_true, ↓reduceIte]
      by_cases hq : ((encRingAnonQuery (decoderRingAnonQuery.decode word) == word) &&
          ((decoderRingAnonQuery.decode word).i0 < keys.1.length) &&
          ((decoderRingAnonQuery.decode word).i1 < keys.1.length)) = true
      · simp only [hq, ↓reduceIte]
        simpa [hlen] using closeTo_wordCacheRunWith_aosRingSign F n d w keys.1 _ _ _ s
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        exact (CloseTo.refl _).mono bot_le
  exact Game.advantage_bind_le_of_closeTo
    (closeTo_runWith_of_probQueryBounded _ _ hstep (hb keys) []) _

private lemma aosAnon_sim_eq_uniform {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (prog : FunctionOracleComp Bool Bool) :
    ((PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith
        (fun req st => (aosSimTblKernel F d w ringW ringElems req st).map (Prod.map id Prod.fst))
        prog (toAOSTbl w [])).bind fun (g, _) => PMF.pure (decide (g = b))) =
      PMF.uniformOfFintype Bool := by
  let ν : PMF Bool := (ProbOracleComp.runWith
    (fun req st => (aosSimTblKernel F d w ringW ringElems req st).map (Prod.map id Prod.fst))
    prog (toAOSTbl w [])).map Prod.fst
  have hinner : ((PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith
        (fun req st => (aosSimTblKernel F d w ringW ringElems req st).map (Prod.map id Prod.fst))
        prog (toAOSTbl w [])).bind fun (g, _) => PMF.pure (decide (g = b))) =
      (PMF.uniformOfFintype Bool).bind fun b => ν.map fun g => decide (g = b) := by
    refine congrArg (PMF.bind _) (funext fun b => ?_)
    simp [ν, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind]
  rw [hinner]
  exact pmf_bind_uniform_decide_eq_uniform ν

private lemma aosSimTbl_bad_run_le {d : F.Desc} {w m B : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (prog : FunctionOracleComp Bool Bool) (hb : ProbOracleComp.IsQueryBounded prog B) :
    (ProbOracleComp.runWith
      (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems))
      prog (toAOSTbl w [], false)).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤
      ((B * m * B + (B * m).choose 2 : ℕ) : ENNReal) * (F.order d : ENNReal)⁻¹ := by
  have hgrow : ∀ req (st : AOSTblState w × Bool), ¬OracleComp.FlagBad st →
      ∀ x ∈ (OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems) req st).support,
        ¬OracleComp.FlagBad x.2 → x.2.1.val.2.card ≤
          st.1.val.2.card + (if req.1 then 0 else m) + (if req.1 then 1 else 0) := by
    rintro ⟨op, word⟩ ⟨st0, b0⟩ hst ⟨a, st', b'⟩ hx hgood
    have hb0 : b0 = false := by cases b0 <;> simp_all [OracleComp.FlagBad]
    subst hb0
    cases op with
    | true =>
      simp only [OracleComp.withBadFlag, aosSimTblKernel, ↓reduceIte, Bool.false_or,
        PMF.mem_support_map_iff] at hx
      rcases hx with ⟨⟨_, st1, _⟩, hx1, hx2⟩
      simp only [Prod.map_apply, id_eq] at hx2
      rcases Prod.mk.inj hx2 with ⟨rfl, hx3⟩; rcases Prod.mk.inj hx3 with ⟨rfl, rfl⟩
      cases hlk : st0.val.1 word <;> simp only [hlk, PMF.mem_support_pure_iff,
        PMF.mem_support_map_iff, Prod.mk.injEq] at hx1
      · rcases hx1 with ⟨ans, -, rfl, rfl, _⟩
        simp only [↓reduceIte, add_zero]
        exact aosTblInsert_card_le st0 word ans
      · rcases hx1 with ⟨-, rfl, -⟩; simp only [↓reduceIte, add_zero]; omega
    | false =>
      simp only [OracleComp.withBadFlag, aosSimTblKernel, Bool.false_eq_true, ↓reduceIte,
        Bool.false_or, PMF.mem_support_map_iff] at hx
      rcases hx with ⟨⟨_, st1, _⟩, hx1, hx2⟩
      simp only [Prod.map_apply, id_eq] at hx2
      rcases Prod.mk.inj hx2 with ⟨rfl, hx3⟩; rcases Prod.mk.inj hx3 with ⟨rfl, rfl⟩
      by_cases hcond : ((encRingAnonQuery (decoderRingAnonQuery.decode word) == word) &&
          ((decoderRingAnonQuery.decode word).i0 < ringW.length) &&
          ((decoderRingAnonQuery.decode word).i1 < ringW.length)) = true
      · simp only [hcond, ↓reduceIte, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hx1
        rcases hx1 with ⟨ss, _, hs, _, _, rfl, _⟩
        have hfold : ∀ (l : List (Fin m)) (s : AOSTblState w),
            (l.foldl (fun acc i => aosTblInsert acc
              (aosSimPt F d ringW ringElems (decoderRingAnonQuery.decode word).msg hs ss i)
              (hs i)) s).val.2.card ≤ s.val.2.card + l.length := fun l s => by
          induction l generalizing s with
          | nil => simp
          | cons i is ih =>
            have hadd := Nat.add_le_add_right
              (aosTblInsert_card_le s
                (aosSimPt F d ringW ringElems (decoderRingAnonQuery.decode word).msg hs ss i)
                (hs i)) is.length
            exact (ih _).trans (by
              simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 is.length] using hadd)
        simpa [Bool.false_eq_true, ↓reduceIte, add_zero] using
          (hfold (List.finRange m) st0).trans (by simp)
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hx1
        rcases hx1 with ⟨-, rfl, -⟩; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
  have hle := ProbOracleComp.toOuterMeasure_bad_choose_two_cost_le
    (handler := OracleComp.withBadFlag (aosSimTblKernel F d w ringW ringElems))
    (bad := fun x : AOSTblState w × Bool => OracleComp.FlagBad x)
    (fun req => if req.1 then 0 else m) (fun req => if req.1 then 1 else 0)
    (fun s => s.1.val.2.card) (F.order d : ENNReal)⁻¹
    (aosSimTbl_bad_step_le F ringW ringElems) hgrow
    (isCostBounded_scale_elim hb m _ (fun q => by cases q.1 <;> simp))
    (by simpa [mul_one] using isCostBounded_scale_elim hb 1 _ (fun q => by cases q.1 <;> simp))
    (s := (toAOSTbl w [], false)) (by simp [OracleComp.FlagBad])
  simpa [toAOSTbl] using hle

private lemma aosAnon_ideal_to_sim_key_bit {n : ℕ} {d : F.Desc} {w m B : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d)
    (b : Bool) (prog : FunctionOracleComp Bool Bool) (hb : ProbOracleComp.IsQueryBounded prog B) :
    Game.advantage
      ((ProbOracleComp.runWith
        (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w
          (List.ofFn fun i => F.encode d (ringElems i))
          (List.ofFn fun i => F.encScalar d (sks i)) b) prog []).bind
          fun (g, _) => PMF.pure (decide (g = b)))
      ((ProbOracleComp.runWith
        (fun req st => (aosSimTblKernel F d w
          (List.ofFn fun i => F.encode d (ringElems i)) ringElems req st).map
            (Prod.map id Prod.fst)) prog (toAOSTbl w [])).bind
          fun (g, _) => PMF.pure (decide (g = b))) ≤
      ((B * m * B + (B * m).choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0) := by
  have hL : (ProbOracleComp.runWith
      (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w
        (List.ofFn fun i => F.encode d (ringElems i))
        (List.ofFn fun i => F.encScalar d (sks i)) b) prog []).bind
        (fun (g, _) => PMF.pure (decide (g = b))) =
      (ProbOracleComp.runWith
        (OracleComp.withBadFlag (aosIdealTblKernel F d w
          (List.ofFn fun i => F.encode d (ringElems i))
          (List.ofFn fun i => F.encScalar d (sks i)) b))
        prog (toAOSTbl w [], false)).bind fun (g, _) => PMF.pure (decide (g = b)) := by
    have hm := runWith_map_snd
      (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w
        (List.ofFn fun i => F.encode d (ringElems i))
        (List.ofFn fun i => F.encScalar d (sks i)) b)
      (fun req st => (aosIdealTblKernel F d w
        (List.ofFn fun i => F.encode d (ringElems i))
        (List.ofFn fun i => F.encScalar d (sks i)) b req st).map (Prod.map id Prod.fst))
      (toAOSTbl w) (aosIdealTblKernel_map_fst F n d w
        (List.ofFn fun i => F.encode d (ringElems i))
        (List.ofFn fun i => F.encScalar d (sks i)) b) hb []
    rw [← ProbOracleComp.runWith_withBadFlag_map_fst
      (aosIdealTblKernel F d w (List.ofFn fun i => F.encode d (ringElems i))
        (List.ofFn fun i => F.encScalar d (sks i)) b)
      _ (fun _ _ => rfl) prog (toAOSTbl w []) false] at hm
    simp only [← PMF.bind_pure_comp, Function.comp_def] at hm
    have hm1 := congrArg (fun p => p.bind fun (g, _) => PMF.pure (decide (g = b))) hm
    simpa [PMF.bind_bind] using hm1
  have hR : (ProbOracleComp.runWith
      (fun req st => (aosSimTblKernel F d w (List.ofFn fun i => F.encode d (ringElems i))
        ringElems req st).map (Prod.map id Prod.fst)) prog (toAOSTbl w [])).bind
        (fun (g, _) => PMF.pure (decide (g = b))) =
      (ProbOracleComp.runWith
        (OracleComp.withBadFlag (aosSimTblKernel F d w
          (List.ofFn fun i => F.encode d (ringElems i)) ringElems))
        prog (toAOSTbl w [], false)).bind fun (g, _) => PMF.pure (decide (g = b)) := by
    rw [← ProbOracleComp.runWith_withBadFlag_map_fst
      (aosSimTblKernel F d w (List.ofFn fun i => F.encode d (ringElems i)) ringElems)
      _ (fun _ _ => rfl) prog (toAOSTbl w []) false, PMF.bind_map]
    simp [Function.comp_def]
  rw [hL, hR]
  have hIU := ProbOracleComp.identicalUntilBad_withBadFlag
    (aosIdealTblKernel F d w (List.ofFn fun i => F.encode d (ringElems i))
      (List.ofFn fun i => F.encScalar d (sks i)) b)
    (aosSimTblKernel F d w (List.ofFn fun i => F.encode d (ringElems i)) ringElems)
    (fun req st aOut stOut =>
      aosIdealTblKernel_eq_sim_good F ringElems sks hkeys b req st aOut stOut)
  have hc := Game.closeTo_iff_coe_advantage_le.mp
    (hIU.closeTo_bind prog (toAOSTbl w [], false) (fun (g, _) => PMF.pure (decide (g = b))))
  rw [hIU.bad_eq] at hc
  refine ENNReal.coe_le_coe.mp (hc.trans ((aosSimTbl_bad_run_le F
    (List.ofFn fun i => F.encode d (ringElems i)) ringElems prog hb).trans_eq ?_))
  simp [one_div]

private lemma aosAnon_ideal_to_sim_key {n : ℕ} {d : F.Desc} {w m B : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d)
    (ringW skWords : List (List Bool))
    (hrW : ringW = List.ofFn fun i => F.encode d (ringElems i))
    (hskW : skWords = List.ofFn fun i => F.encScalar d (sks i))
    (prog : FunctionOracleComp Bool Bool) (hb : ProbOracleComp.IsQueryBounded prog B) :
    Game.advantage
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith
          (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w ringW skWords b)
          prog []).bind fun (g, _) => PMF.pure (decide (g = b)))
      (PMF.uniformOfFintype Bool) ≤
      ((B * m * B + (B * m).choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0) := by
  subst hrW; subst hskW
  have hU := aosAnon_sim_eq_uniform F (w := w)
    (List.ofFn fun i => F.encode d (ringElems i)) ringElems prog
  conv => lhs; rhs; rw [← hU]
  exact Game.advantage_bind_le_of_support _ _ _ fun b _ =>
    aosAnon_ideal_to_sim_key_bit F ringElems sks hkeys b prog hb

private lemma aosAnon_ideal_to_sim {n : ℕ} {d : F.Desc} {w m B : ℕ} [NeZero m]
    (dist : (List (List Bool) × List (List Bool)) → FunctionOracleComp Bool Bool)
    (hb : ∀ keys, ProbOracleComp.IsQueryBounded (dist keys) B) :
    Game.advantage
      ((ringIdealKeyGen F d m).bind fun keys => (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith
          (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w keys.1 keys.2 b)
          (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b)))
      (PMF.uniformOfFintype Bool) ≤
      ((B * m * B + (B * m).choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0) := by
  conv => lhs; rhs; rw [← PMF.bind_const (ringIdealKeyGen F d m) (PMF.uniformOfFintype Bool)]
  refine Game.advantage_bind_le_of_support _ _ _ fun keys hk => ?_
  obtain ⟨hlen, hlen2, hmem⟩ := mem_support_ringIdealKeyGen F hk
  let sks : Fin m → ZMod (F.order d) := fun i => Classical.choose (hmem i)
  have hrW : keys.1 = List.ofFn fun i => F.encode d (sks i • F.generator d) := by
    refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
    have hsp : keys.1[i]? = some (F.encode d (sks ⟨i, hlen ▸ hi⟩ • F.generator d)) :=
      (Classical.choose_spec (hmem ⟨i, hlen ▸ hi⟩)).1
    exact Option.some.inj (by simpa [List.getElem?_eq_getElem hi] using hsp)
  have hskW : keys.2 = List.ofFn fun i => F.encScalar d (sks i) := by
    refine List.ext_getElem (by simp [hlen2]) fun i hi _ => ?_
    have hsp : keys.2[i]? = some (F.encScalar d (sks ⟨i, hlen2 ▸ hi⟩)) :=
      (Classical.choose_spec (hmem ⟨i, hlen2 ▸ hi⟩)).2
    exact Option.some.inj (by simpa [List.getElem?_eq_getElem hi] using hsp)
  exact aosAnon_ideal_to_sim_key F (fun i => sks i • F.generator d) sks (fun _ => rfl)
    keys.1 keys.2 hrW hskW (dist keys) (hb keys)

private lemma aosAnonGame_bound_of_bounded {n : ℕ} {d : F.Desc} {w m B : ℕ} [NeZero m]
    (dist : (List (List Bool) × List (List Bool)) → FunctionOracleComp Bool Bool)
    (hb : ∀ keys, ProbOracleComp.IsQueryBounded (dist keys) B) :
    Game.advantage
      (do
        let keys ← ProbComp.eval (ringKeyGen F n d m)
        let b ← PMF.uniformOfFintype Bool
        let (guess, _) ← ProbOracleComp.runWith
          (ringAnonStep F (aosRingSign F) n d w keys.1 keys.2 b) (dist keys) []
        return decide (guess = b))
      (PMF.uniformOfFintype Bool) ≤
      (m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
        (B : ℝ≥0) * (((m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
        ((B * m * B + (B * m).choose 2 : ℕ) : ℝ≥0) * (1 / F.order d : ℝ≥0) := by
  let g0 : Game := (ProbComp.eval (ringKeyGen F n d m)).bind fun keys =>
    (PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith (ringAnonStep F (aosRingSign F) n d w keys.1 keys.2 b)
        (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b))
  let g1 : Game := (ringIdealKeyGen F d m).bind fun keys =>
    (PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith (ringAnonStep F (aosRingSign F) n d w keys.1 keys.2 b)
        (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b))
  let g2 : Game := (ringIdealKeyGen F d m).bind fun keys =>
    (PMF.uniformOfFintype Bool).bind fun b =>
      (ProbOracleComp.runWith
        (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w keys.1 keys.2 b)
        (dist keys) []).bind fun (g, _) => PMF.pure (decide (g = b))
  have h1 : Game.advantage g0 g1 ≤ (m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) :=
    Game.closeTo_iff_advantage_le.mp
      (Game.closeTo_iff_advantage_le.mpr
        (Game.advantage_bind_le_of_closeTo (closeTo_ringKeyGen F n d m) _)).symm
  have hc1 := Game.closeTo_iff_advantage_le.mpr h1
  have hc2 := Game.closeTo_iff_advantage_le.mpr
    (aosAnon_real_to_ideal F (n := n) (d := d) (w := w) (m := m) dist hb)
  have hc3 := Game.closeTo_iff_advantage_le.mpr
    (aosAnon_ideal_to_sim F (n := n) (d := d) (w := w) (m := m) dist hb)
  simpa only [g0, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, add_assoc] using
    Game.closeTo_iff_advantage_le.mp ((hc1.trans hc2).trans hc3)

private lemma aosAnon_replay_bound {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {dist : ℕ → List Bool → FunctionOracleComp Bool Bool}
    (hclk : ∀ n pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e ≤
        savedCoinBudget c e keyC keyD n)
    (hreplay : ∀ n pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encBool <$> dist n pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind
            fun coins => ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                (encProd encUnary encBits (n, pk))) s)
    (n : ℕ) (d : F.Desc) (w m : ℕ) [NeZero m] (hwq : 2 ^ w ≤ F.order d)
    (hlen : ∀ keys ∈ (ProbComp.eval (ringKeyGen F n d m)).support,
      (encProd F.encDesc (encProd (encList encBits) (encList encBits))
        (d, keys.1, keys.2)).length ≤ keyC * (n + 1) ^ keyD) :
    let budget := savedCoinBudget c e keyC keyD
    Game.advantage (do
      let keys ← ProbComp.eval (ringKeyGen F n d m)
      let b ← PMF.uniformOfFintype Bool
      let (g, _) ← ProbOracleComp.runWith
        (ringAnonStep F (aosRingSign F) n d w keys.1 keys.2 b)
        (dist n (encProd F.encDesc (encProd (encList encBits) (encList encBits))
          (d, keys.1, keys.2))) []
      return decide (g = b)) (PMF.uniformOfFintype Bool) ≤
      ((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
        (budget n : ℝ≥0) * (((m + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
        ((budget n * m * budget n + (budget n * m).choose 2 : ℕ) : ℝ≥0) * (1 / 2 ^ w : ℝ≥0)) :=
  ringAnon_replay_bound F machine c e keyC keyD (aosRingSign F) hclk hreplay n d w m hlen _
    fun rdist hrb => (aosAnonGame_bound_of_bounded F rdist hrb).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (by positivity : (0 : ℝ≥0) < 2 ^ w) (by exact_mod_cast hwq))
        bot_le))

/-- **Unconditional adaptive fixed-ring word-ROM signer anonymity of homogeneous Schnorr AOS ring
signatures**: even when given all secret keys `(d, ringW, skWords)` of the honestly sampled ring
and adaptive challenge signing oracle `(i0, i1, msg)`, no uniform oracle-PPT distinguisher can gain
non-negligible advantage over `1/2`, bridging `AOSRingSig.aosSignDist_eq` through the adaptive lazy
random oracle via `UntilBad.Flag`. -/
theorem aosRingAnonymous {setup : ℕ → ProbComp F.Desc}
    (hsetup : ∃ c₀ e₀, ∀ n d, d ∈ (ProbComp.eval (setup n)).support →
      (F.encDesc d).length ≤ c₀ * (n + 1) ^ e₀)
    {w ringSize : ℕ → ℕ}
    (hwq : ∀ n d, d ∈ (ProbComp.eval (setup n)).support → 2 ^ w n ≤ F.order d)
    (hchallenge : Negligible fun n => (1 / 2 ^ w n : ℝ≥0))
    (hringPos : ∀ n, 0 < ringSize n) (hringPoly : PolynomiallyBounded ringSize) :
    RingAnonymous F (aosRingSign F) setup w ringSize := by
  intro dist hdist
  obtain ⟨keyC, keyD, hkeyLen⟩ := exists_poly_length_ringKeyGen F hsetup hringPoly
  obtain ⟨k, Control, hfinite, machine, c, e, -, hclk, hreplay⟩ :=
    hdist.exists_savedCoins_of_length_le keyC keyD
  let budget := savedCoinBudget c e keyC keyD
  have hbound : ∀ n, (Game.advantage (ringAnonGame F (aosRingSign F) setup w ringSize dist n)
      (PMF.uniformOfFintype Bool) : ℝ) ≤
      (ringSize n : ℝ) * (1 / 2 ^ n : ℝ) +
        (budget n : ℝ) * (((ringSize n + 1 : ℕ) : ℝ) * (1 / 2 ^ n : ℝ)) +
        ((budget n * ringSize n * budget n + (budget n * ringSize n).choose 2 : ℕ) : ℝ) *
          (1 / 2 ^ w n : ℝ) := fun n => by
    have : NeZero (ringSize n) := ⟨(hringPos n).ne'⟩
    have hadv := Game.advantage_bind_le_of_support (ProbComp.eval (setup n)) _ _ fun d hd =>
      aosAnon_replay_bound F machine c e keyC keyD hclk hreplay n d (w n)
        (ringSize n) (hwq n d hd) fun keys hk => (hkeyLen n d keys hd hk).2
    have hadv' : Game.advantage (ringAnonGame F (aosRingSign F) setup w ringSize dist n)
        (PMF.uniformOfFintype Bool) ≤
        ((ringSize n : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
          (budget n : ℝ≥0) * (((ringSize n + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) +
          ((budget n * ringSize n * budget n + (budget n * ringSize n).choose 2 : ℕ) : ℝ≥0) *
            (1 / 2 ^ w n : ℝ≥0)) := by
      simpa only [ringAnonGame, PMF.bind_const, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure] using hadv
    exact (NNReal.coe_le_coe.mpr hadv').trans_eq (by push_cast; rfl)
  negligible using hbound

end AOSSimulator

end Cslib.Crypto.Protocols.AOSRingSig
