/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.QueryBounds
import CslibFrontier.Languages.Probabilistic.Oracle.RunLogAgree
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Uniform

/-!
# Internal Slice-Resampling Helpers for Salted Key-Insulated PKE

Internal proof scaffolding shared by `CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.BFROM`
and not re-exported by the umbrella module.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Truncation, Fixed-Pad Body, and Domain-Partition Helpers -/

private theorem uniform_bind_add_truncBits {β : Type} {mLen kLen : ℕ} (hm : mLen ≤ kLen)
    (c : BitString mLen) (cont : BitString mLen → PMF β) :
    (PMF.uniformOfFintype (BitString kLen)).bind (fun pad => cont (c + truncBits hm pad)) =
      (PMF.uniformOfFintype (BitString mLen)).bind cont := by
  have hmap : (PMF.uniformOfFintype (BitString kLen)).map (truncBits hm) =
      PMF.uniformOfFintype (BitString mLen) :=
    Probability.PMF.uniformOfFintype_pi_map_comp_embedding (Fin.castLEEmb hm)
  calc (PMF.uniformOfFintype (BitString kLen)).bind (fun pad => cont (c + truncBits hm pad))
      = ((PMF.uniformOfFintype (BitString kLen)).map (truncBits hm)).bind
          (fun v => cont (c + v)) := by rw [PMF.bind_map]; rfl
    _ = (PMF.uniformOfFintype (BitString mLen)).bind (fun v => cont (c + v)) := by rw [hmap]
    _ = (PMF.uniformOfFintype (BitString mLen)).bind cont :=
        Probability.PMF.uniformOfFintype_bind_add_left c cont

/-- Variant of `kiRealBody` taking the challenge pad from a pure lookup function `padOf`,
leaving total oracle query count `(q + 2) * T`. -/
public noncomputable def kiFixedPadBody {Salt K Period PKt R C State Req : Type} {kLen mLen : ℕ}
    [DecidableEq Period]
    (f : PKt → R → C) (hm : mLen ≤ kLen) (sel : Req → BitString mLen)
    (padOf : Period → PKt → BitString kLen) (g : Period → BitString kLen)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (q : ℕ) (a : Salt) (pk : Period → PKt) (r : R) :
    ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) Bool := do
  match ← kiPreLoop (fun t => pure (g t)) B a pk q ∅ none with
  | Sum.inl b => pure b
  | Sum.inr (qRem, tStar, req, st) =>
    let ct : KICiphertext Period C mLen :=
      ⟨tStar, f (pk tStar) r, sel req + truncBits hm (padOf tStar (pk tStar))⟩
    kiPostLoop (fun t => pure (g t)) B a pk tStar qRem (some (st, Sum.inr ct))

/-- `kiFixedPadBody` makes at most `(q + 2) * T` oracle queries. -/
public theorem isQueryBounded_kiFixedPadBody {Salt K Period PKt R C State Req : Type}
    {kLen mLen T : ℕ} [DecidableEq Period]
    (f : PKt → R → C) (hm : mLen ≤ kLen) (sel : Req → BitString mLen)
    (padOf : Period → PKt → BitString kLen) (g : Period → BitString kLen)
    {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T)
    (q : ℕ) (a : Salt) (pk : Period → PKt) (r : R) :
    (kiFixedPadBody f hm sel padOf g B q a pk r).IsQueryBounded ((q + 2) * T) := by
  have haux : ∀ (n : ℕ) (corr : Finset Period)
      (last : Option (State × (Option (BitString kLen) ⊕ KICiphertext Period C mLen))),
      IsQueryBounded ((kiPreLoop (fun t => pure (g t)) B a pk n corr last).bind fun res =>
        match res with
        | Sum.inl b => pure b
        | Sum.inr (qRem, tStar, req, st) =>
          kiPostLoop (fun t => pure (g t)) B a pk tStar qRem
            (some (st, Sum.inr
              ⟨tStar, f (pk tStar) r, sel req + truncBits hm (padOf tStar (pk tStar))⟩)))
        ((n + 2) * T) := by
    intro n
    induction n with
    | zero =>
      intro corr last
      change IsQueryBounded (kiPreLoop (fun t => pure (g t)) B a pk 0 corr last >>= _) _
      rw [kiPreLoop, bind_assoc]
      refine ((hB _).bind (m := T) fun act => ?_).mono (by omega)
      cases act with
      | guess _ => exact .pure _ _
      | corrupt _ _ => exact .pure _ _
      | challenge tStar _ _ =>
        dsimp only
        split_ifs
        · exact .pure _ _
        · simpa using isQueryBounded_kiPostLoop (fun _ => .pure _ 0) hB a pk tStar 0 _
    | succ n' ih =>
      intro corr last
      change IsQueryBounded (kiPreLoop (fun t => pure (g t)) B a pk (n' + 1) corr last >>= _) _
      rw [kiPreLoop, bind_assoc]
      refine ((hB _).bind (m := (n' + 2) * T) fun act => ?_).mono (by ring_nf; omega)
      cases act with
      | guess _ => exact .pure _ _
      | challenge tStar _ _ =>
        dsimp only
        split_ifs
        · exact .pure _ _
        · exact (isQueryBounded_kiPostLoop (fun _ => .pure _ 0) hB a pk tStar (n' + 1) _).mono
            (by ring_nf; omega)
      | corrupt t st =>
        dsimp only
        rw [pure_bind]
        exact (ih (insert t corr) (some (st, Sum.inl (some (g t))))).mono (by omega)
  exact haux q ∅ none

private theorem run_kiRealBody_eq_fixedPad {Salt K Period PKt R C State Req : Type}
    {kLen mLen : ℕ} [DecidableEq Period]
    (f : PKt → R → C) (hm : mLen ≤ kLen) (sel : Req → BitString mLen)
    (g : Period → BitString kLen)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (q : ℕ) (a : Salt) (pk : Period → PKt) (r : R)
    (H : KIDomain Salt K Period PKt R → BitString kLen) :
    (kiRealBody f hm sel (fun t => pure (g t)) B q a pk r).run (fun x => pure (H x)) =
      (kiFixedPadBody f hm sel (fun t pk' => H (Sum.inr (a, t, pk', r))) g B q a pk r).run
        (fun x => pure (H x)) := by
  simp only [kiRealBody, kiFixedPadBody, run_bind]
  refine congrArg (_ >>= ·) (funext fun res => by
    cases res with
    | inl _ => rfl
    | inr p => rcases p with ⟨qRem, tStar, req, st⟩; simp [run_query])

/-- Project a `Sum.inl (a', sk, _)` query with `a' = a` to `some sk`. -/
@[expose] public def keyProj {Salt K Period PKt R : Type} [DecidableEq Salt] (a : Salt) :
    KIDomain Salt K Period PKt R → Option K
  | Sum.inl (a', sk, _) => if a' = a then some sk else none
  | Sum.inr _ => none

/-- Predicate matching the `(a, sk)` key-derivation slice. -/
@[expose] public def keyPred {Salt K Period PKt R : Type} [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (sk : K) : KIDomain Salt K Period PKt R → Bool :=
  fun x => decide (keyProj a x = some sk)

/-- Predicate matching all encryption-pad queries with salt `a` and seed `r`. -/
@[expose] public def padPred {Salt K Period PKt R : Type} [DecidableEq Salt] [DecidableEq R]
    (a : Salt) (r : R) : KIDomain Salt K Period PKt R → Bool
  | Sum.inl _ => false
  | Sum.inr (a', _, _, r') => decide (a' = a ∧ r' = r)

private noncomputable def plantKeyO {Salt K Period PKt R : Type} {kLen : ℕ}
    (a : Salt) (sk : K) (H : KIDomain Salt K Period PKt R → BitString kLen)
    (g : Period → BitString kLen) : KIDomain Salt K Period PKt R → BitString kLen :=
  Function.extend (fun t : Period => (Sum.inl (a, sk, t) : KIDomain Salt K Period PKt R)) g H

private noncomputable def plantPadO {Salt K Period PKt R : Type} {kLen : ℕ}
    (a : Salt) (r : R) (H : KIDomain Salt K Period PKt R → BitString kLen)
    (pads : Period × PKt → BitString kLen) : KIDomain Salt K Period PKt R → BitString kLen :=
  Function.extend
    (fun p : Period × PKt => (Sum.inr (a, p.1, p.2, r) : KIDomain Salt K Period PKt R)) pads H

private theorem plantKeyO_inl_self {Salt K Period PKt R : Type} {kLen : ℕ}
    (a : Salt) (sk : K) (H : KIDomain Salt K Period PKt R → BitString kLen)
    (g : Period → BitString kLen) (t : Period) :
    plantKeyO a sk H g (Sum.inl (a, sk, t)) = g t :=
  (show Function.Injective (fun t : Period =>
      (Sum.inl (a, sk, t) : KIDomain Salt K Period PKt R)) from
    fun _ _ h => by simpa using h).extend_apply g H t

private theorem plantKeyO_agree {Salt K Period PKt R : Type} {kLen : ℕ}
    [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (sk : K) (H : KIDomain Salt K Period PKt R → BitString kLen)
    (g : Period → BitString kLen) (x : KIDomain Salt K Period PKt R)
    (hx : keyPred a sk x = false) :
    plantKeyO a sk H g x = H x := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨t, rfl⟩
  simp [keyPred, keyProj] at hx

private theorem plantPadO_inr_self {Salt K Period PKt R : Type} {kLen : ℕ}
    (a : Salt) (r : R) (H : KIDomain Salt K Period PKt R → BitString kLen)
    (pads : Period × PKt → BitString kLen) (t : Period) (pk' : PKt) :
    plantPadO a r H pads (Sum.inr (a, t, pk', r)) = pads (t, pk') :=
  (show Function.Injective (fun p : Period × PKt =>
      (Sum.inr (a, p.1, p.2, r) : KIDomain Salt K Period PKt R)) from by
    rintro ⟨t₁, pk₁⟩ ⟨t₂, pk₂⟩ h
    simpa using h).extend_apply pads H (t, pk')

private theorem plantPadO_agree {Salt K Period PKt R : Type} {kLen : ℕ}
    [DecidableEq Salt] [DecidableEq R]
    (a : Salt) (r : R) (H : KIDomain Salt K Period PKt R → BitString kLen)
    (pads : Period × PKt → BitString kLen) (x : KIDomain Salt K Period PKt R)
    (hx : padPred a r x = false) :
    plantPadO a r H pads x = H x := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨⟨t, pk'⟩, rfl⟩
  simp [padPred] at hx

private theorem run_kiPreLoop_corruptM_eq {Salt K Period PKt R C State Req : Type}
    {kLen mLen : ℕ} [DecidableEq Period]
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (a : Salt) (sk : K) (pk : Period → PKt)
    (H : KIDomain Salt K Period PKt R → BitString kLen) (g : Period → BitString kLen) :
    ∀ (n : ℕ) (corr : Finset Period)
      (last : Option (State × (Option (BitString kLen) ⊕ KICiphertext Period C mLen))),
      (kiPreLoop (kiCorruptM a sk) B a pk n corr last).run (fun x => pure (plantKeyO a sk H g x)) =
        (kiPreLoop (fun t => pure (g t)) B a pk n corr last).run
          (fun x => pure (plantKeyO a sk H g x))
  | 0, _, _ => by simp only [kiPreLoop, run_bind]
  | n' + 1, corr, last => by
    rw [kiPreLoop, kiPreLoop, run_bind, run_bind]
    refine congrArg (_ >>= ·) (funext fun act => by
      cases act with
      | guess _ => rfl
      | challenge _ _ _ => rfl
      | corrupt t st =>
        simp only [kiCorruptM, run_bind, run_query, pure_bind, plantKeyO_inl_self]
        exact run_kiPreLoop_corruptM_eq B a sk pk H g n' (insert t corr) _)

private theorem run_kiPostLoop_corruptM_eq {Salt K Period PKt R C State Req : Type}
    {kLen mLen : ℕ} [DecidableEq Period]
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (a : Salt) (sk : K) (pk : Period → PKt) (tStar : Period)
    (H : KIDomain Salt K Period PKt R → BitString kLen) (g : Period → BitString kLen) :
    ∀ (n : ℕ) (last : Option (State × (Option (BitString kLen) ⊕ KICiphertext Period C mLen))),
      (kiPostLoop (kiCorruptM a sk) B a pk tStar n last).run
        (fun x => pure (plantKeyO a sk H g x)) =
        (kiPostLoop (fun t => pure (g t)) B a pk tStar n last).run
          (fun x => pure (plantKeyO a sk H g x))
  | 0, _ => by simp only [kiPostLoop, run_bind]
  | n' + 1, last => by
    rw [kiPostLoop, kiPostLoop, run_bind, run_bind]
    refine congrArg (_ >>= ·) (funext fun act => by
      cases act with
      | guess _ => rfl
      | challenge _ _ _ => rfl
      | corrupt t st =>
        dsimp only
        split_ifs
        · exact run_kiPostLoop_corruptM_eq B a sk pk tStar H g n' _
        · simp only [kiCorruptM, run_bind, run_query, pure_bind, plantKeyO_inl_self]
          exact run_kiPostLoop_corruptM_eq B a sk pk tStar H g n' _)

private theorem run_kiRealBody_plantKeyO_eq {Salt K Period PKt R C State Req : Type}
    {kLen mLen : ℕ} [Fintype Period] [DecidableEq Period]
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (sel : Req → BitString mLen) (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (q : ℕ) (a : Salt) (sk : K) (r : R)
    (H : KIDomain Salt K Period PKt R → BitString kLen) (g : Period → BitString kLen) :
    (kiPublicKeyM derivePK a sk >>= fun pk =>
      kiRealBody f hm sel (kiCorruptM a sk) B q a pk r).run (fun x => pure (plantKeyO a sk H g x)) =
      (kiFixedPadBody f hm sel (fun t pk' => H (Sum.inr (a, t, pk', r))) g B q a
        (fun t => derivePK (g t)) r).run (fun x => pure (plantKeyO a sk H g x)) := by
  classical
  have hpk : kiPublicKey derivePK (plantKeyO a sk H g) a sk = fun t => derivePK (g t) :=
    funext fun t => by simp [kiPublicKey, kiEpochKey, plantKeyO_inl_self]
  have hpad (t : Period) (pk' : PKt) :
      plantKeyO a sk H g (Sum.inr (a, t, pk', r)) = H (Sum.inr (a, t, pk', r)) :=
    plantKeyO_agree a sk H g _ (by simp [keyPred, keyProj])
  simp only [run_bind, run_kiPublicKeyM, pure_bind, hpk, kiRealBody, kiFixedPadBody,
    run_kiPreLoop_corruptM_eq]
  refine congrArg (_ >>= ·) (funext fun res => by
    cases res with
    | inl _ => rfl
    | inr p =>
      rcases p with ⟨qRem, tStar, req, st⟩
      dsimp only
      rw [run_bind, run_query, pure_bind, hpad, run_kiPostLoop_corruptM_eq])

private def isKeyAtSalt {Salt K Period PKt R : Type} [DecidableEq Salt]
    (a : Salt) (x : KIDomain Salt K Period PKt R) : Bool :=
  match x with
  | Sum.inl (a', _, _) => decide (a' = a)
  | Sum.inr _ => false

private def isPadAtSalt {Salt K Period PKt R : Type} [DecidableEq Salt]
    (a : Salt) (x : KIDomain Salt K Period PKt R) : Bool :=
  match x with
  | Sum.inl _ => false
  | Sum.inr (a', _, _, _) => decide (a' = a)

/-- Master keys `sk` fixed by `O` in some `Sum.inl (a, sk, t)` coordinate. -/
public def badKeysOfO {Salt K Period PKt R : Type} {kLen P : ℕ}
    [DecidableEq Salt] [DecidableEq K]
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P) (a : Salt) : Finset K :=
  (O.fixed.filter fun x => isKeyAtSalt a x = true).biUnion fun x => match x with
    | Sum.inl (_, sk, _) => {sk}
    | Sum.inr _ => ∅

/-- Seeds `r` fixed by `O` in some `Sum.inr (a, t, pk', r)` coordinate. -/
public def badSeedsOfO {Salt K Period PKt R : Type} {kLen P : ℕ}
    [DecidableEq Salt] [DecidableEq R]
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P) (a : Salt) : Finset R :=
  (O.fixed.filter fun x => isPadAtSalt a x = true).biUnion fun x => match x with
    | Sum.inl _ => ∅
    | Sum.inr (_, _, _, r) => {r}

private theorem sum_card_salt_fiber_le {Salt K Period PKt R α : Type} {kLen P : ℕ}
    [Fintype Salt] [DecidableEq α]
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (keep : Salt → KIDomain Salt K Period PKt R → Bool)
    (proj : KIDomain Salt K Period PKt R → Finset α)
    (hcard : ∀ x, (proj x).card ≤ 1)
    (hsalt : ∀ a x, keep a x = true →
      (match x with | Sum.inl (a', _, _) => a' | Sum.inr (a', _, _, _) => a') = a) :
    ∑ a : Salt, ((O.fixed.filter fun x => keep a x = true).biUnion proj).card ≤ P := by
  classical
  let saltOf : KIDomain Salt K Period PKt R → Salt := fun
    | Sum.inl (a, _, _) => a
    | Sum.inr (a, _, _, _) => a
  refine (Finset.sum_le_sum fun a _ =>
    (Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun x _ => hcard x).trans_eq (by simp)).trans <|
      Finset.card_le_card (s := O.fixed.filter fun x => keep a x = true)
        (t := O.fixed.filter fun x => saltOf x = a) fun x hx => by
          simp only [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hsalt a x hx.2⟩).trans <|
    (Finset.card_eq_sum_card_fiberwise (f := saltOf) (s := O.fixed) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _).symm.trans_le O.card_le

/-- The total number of bad master keys across all salts is at most `P`. -/
public theorem sum_card_badKeys_le {Salt K Period PKt R : Type} {kLen P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [DecidableEq K]
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P) :
    ∑ a : Salt, (badKeysOfO O a).card ≤ P :=
  sum_card_salt_fiber_le O isKeyAtSalt
    (fun x => match x with | Sum.inl (_, sk, _) => {sk} | Sum.inr _ => ∅)
    (fun x => by cases x <;> simp)
    (fun a x hx => by cases x with | inl p => simpa [isKeyAtSalt] using hx | inr _ =>
      simp [isKeyAtSalt] at hx)

/-- The total number of bad encryption seeds across all salts is at most `P`. -/
public theorem sum_card_badSeeds_le {Salt K Period PKt R : Type} {kLen P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [DecidableEq R]
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P) :
    ∑ a : Salt, (badSeedsOfO O a).card ≤ P :=
  sum_card_salt_fiber_le O isPadAtSalt
    (fun x => match x with | Sum.inl _ => ∅ | Sum.inr (_, _, _, r) => {r})
    (fun x => by cases x <;> simp)
    (fun a x hx => by cases x with | inl _ => simp [isPadAtSalt] at hx | inr p =>
      simpa [isPadAtSalt] using hx)

private theorem not_mem_fixed_badKeys {Salt K Period PKt R : Type} {kLen P : ℕ}
    [DecidableEq Salt] [DecidableEq K]
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    {a : Salt} {sk : K} (h : sk ∉ badKeysOfO O a) (t : Period) :
    Sum.inl (a, sk, t) ∉ O.fixed := fun hx =>
  h <| Finset.mem_biUnion.mpr ⟨Sum.inl (a, sk, t),
    Finset.mem_filter.mpr ⟨hx, by simp [isKeyAtSalt]⟩, Finset.mem_singleton_self sk⟩

private theorem not_mem_fixed_badSeeds {Salt K Period PKt R : Type} {kLen P : ℕ}
    [DecidableEq Salt] [DecidableEq R]
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    {a : Salt} {r : R} (h : r ∉ badSeedsOfO O a) (t : Period) (pk' : PKt) :
    Sum.inr (a, t, pk', r) ∉ O.fixed := fun hx =>
  h <| Finset.mem_biUnion.mpr ⟨Sum.inr (a, t, pk', r),
    Finset.mem_filter.mpr ⟨hx, by simp [isPadAtSalt]⟩, Finset.mem_singleton_self r⟩

/-! ### Step 1 & Step 2 Pointwise Hybrid Lemmas -/

section Hybrids

variable {Salt K Period PKt R C State Req : Type} {kLen mLen : ℕ}
  [Fintype Salt] [DecidableEq Salt]
  [Fintype K] [DecidableEq K]
  [Fintype Period] [DecidableEq Period]
  [Fintype PKt] [DecidableEq PKt]
  [Fintype R] [DecidableEq R]

private theorem bind_uniform_extend_eq {N : Type} [Fintype N] [DecidableEq N] {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    {e : N → KIDomain Salt K Period PKt R} (he : Function.Injective e)
    (hfree : ∀ x : N, e x ∉ O.fixed)
    (φ : (KIDomain Salt K Period PKt R → BitString kLen) → ℝ) :
    ∑ H, (O.toPMF H).toReal * φ H =
      ∑ H, (O.toPMF H).toReal *
        ∑ v : N → BitString kLen, (PMF.uniformOfFintype (N → BitString kLen) v).toReal *
          φ (Function.extend e v H) := by
  have hpmf : (O.toPMF.bind fun H =>
      (PMF.uniformOfFintype (N → BitString kLen)).map fun v => Function.extend e v H) =
      O.toPMF := by
    simpa only [PMF.map, Function.comp_def, PMF.bind_pure, AIROM.uniformOracle] using
      O.toPMF_bind_bind_extend he hfree PMF.pure
  conv_lhs => rw [← hpmf]
  rw [Probability.PMF.sum_bind_mul]
  exact Finset.sum_congr rfl fun H _ => by rw [Probability.PMF.sum_map_mul]

/-- Pointwise epoch-key isolation bound when `sk not in badKeysOfO O a`. -/
public theorem step1_pointwise_le {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (sel : Req → BitString mLen) (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (q : ℕ) (a : Salt) (sk : K) (r : R)
    (hfree : sk ∉ badKeysOfO O a) :
    |(∑ H, (O.toPMF H).toReal *
        Pr[(kiPublicKeyM derivePK a sk >>= fun pk =>
          kiRealBody f hm sel (kiCorruptM a sk) B q a pk r).run fun x => pure (H x)]) -
      ∑ H, (O.toPMF H).toReal *
        ∑ g : Period → BitString kLen, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
          Pr[(kiRealBody f hm sel (fun t => pure (g t)) B q a (fun t => derivePK (g t)) r).run
            fun x => pure (H x)]| ≤
      ∑ H, (O.toPMF H).toReal *
        ∑ g : Period → BitString kLen, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
          predHitProb H (keyPred a sk)
            (kiFixedPadBody f hm sel (fun t pk' => H (Sum.inr (a, t, pk', r))) g B q a
              (fun t => derivePK (g t)) r) := by
  have he : Function.Injective (fun t : Period =>
      (Sum.inl (a, sk, t) : KIDomain Salt K Period PKt R)) := fun _ _ h => by simpa using h
  rw [bind_uniform_extend_eq O he (not_mem_fixed_badKeys O hfree), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun g _ => ?_)) ENNReal.toReal_nonneg
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  change |Pr[(kiPublicKeyM derivePK a sk >>= fun pk =>
      kiRealBody f hm sel (kiCorruptM a sk) B q a pk r).run fun x => pure (plantKeyO a sk H g x)] -
    Pr[(kiRealBody f hm sel (fun t => pure (g t)) B q a (fun t => derivePK (g t)) r).run
      fun x => pure (H x)]| ≤ _
  rw [run_kiRealBody_plantKeyO_eq, run_kiRealBody_eq_fixedPad]
  exact abs_run_agree_sub_le (plantKeyO a sk H g) H (keyPred a sk) (plantKeyO_agree a sk H g) _

omit [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R] in
private theorem bind_uniform_fixedPad_runLog_eq_blind
    (f : PKt → R → C) (hm : mLen ≤ kLen) (sel : Req → BitString mLen)
    (g : Period → BitString kLen)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (q : ℕ) (a : Salt) (pk : Period → PKt) (r : R)
    (H : KIDomain Salt K Period PKt R → BitString kLen) :
    (PMF.uniformOfFintype (Period × PKt → BitString kLen)).bind (fun pads =>
      ProbComp.eval ((kiFixedPadBody f hm sel (fun t pk' => pads (t, pk')) g B q a pk r).runLog
        fun x => pure (H x))) =
    (PMF.uniformOfFintype (BitString mLen)).bind (fun u =>
      ProbComp.eval ((kiBlindBody f (fun t => pure (g t)) B q a pk r u).runLog
        fun x => pure (H x))) := by
  simp only [kiFixedPadBody, kiBlindBody, runLog, runState_bind, StateT.run_bind,
    ProbComp.eval_bind]
  rw [PMF.bind_comm, PMF.bind_comm (PMF.uniformOfFintype (BitString mLen))]
  refine congrArg (PMF.bind _) (funext fun z => ?_)
  cases z.1 with
  | inl b => simp [runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.bind_const]
  | inr w =>
    rcases w with ⟨qRem, tStar, req, st⟩
    have hm_ev := Probability.PMF.uniformOfFintype_pi_map_eval
      (π := fun _ : Period × PKt => BitString kLen) (tStar, pk tStar)
    rw [show (fun pads : Period × PKt → BitString kLen =>
        ProbComp.eval (((kiPostLoop (fun t => pure (g t)) B a pk tStar qRem
          (some (st, Sum.inr ⟨tStar, f (pk tStar) r,
            sel req + truncBits hm (pads (tStar, pk tStar))⟩))).runState _).run z.2)) =
        (fun pad => ProbComp.eval (((kiPostLoop (fun t => pure (g t)) B a pk tStar qRem
          (some (st, Sum.inr ⟨tStar, f (pk tStar) r,
            sel req + truncBits hm pad⟩))).runState _).run z.2)) ∘
          fun pads => pads (tStar, pk tStar) from rfl,
      ← PMF.bind_map, hm_ev]
    exact uniform_bind_add_truncBits hm (sel req) fun u =>
      ProbComp.eval (((kiPostLoop (fun t => pure (g t)) B a pk tStar qRem
        (some (st, Sum.inr ⟨tStar, f (pk tStar) r, u⟩))).runState _).run z.2)

omit [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K] [Fintype Period]
  [DecidableEq Period] [Fintype PKt] [DecidableEq PKt] [Fintype R] [DecidableEq R] in
private theorem predHitProb_eq_runLog_toReal
    (H : KIDomain Salt K Period PKt R → BitString kLen)
    (pred : KIDomain Salt K Period PKt R → Bool)
    (prog : ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) Bool) :
    predHitProb H pred prog =
      (((ProbComp.eval (prog.runLog fun x => pure (H x))).map
        fun z => z.2.any fun e => pred e.1) true).toReal := by
  have hlog := runWith_latchHandler_eq_eval_runLog (fun x => (pure (H x) : ProbComp _))
    (fun x _ => pred x) prog
  simp only [ProbComp.eval_pure] at hlog
  rw [predHitProb, hlog, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.map_apply]
  refine congrArg ENNReal.toReal (tsum_congr fun z => ?_)
  by_cases h : (z.2.any fun e => pred e.1) = true
  · rw [Set.indicator_of_mem (by simpa [Set.mem_preimage] using h), ite_eq_left h.symm]
  · rw [Set.indicator_of_notMem (by simpa [Set.mem_preimage] using h), ite_eq_right (Ne.symm h)]

/-- Pointwise encryption-pad isolation bound when `r not in badSeedsOfO O a`. -/
public theorem step2_pointwise_le {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (sel : Req → BitString mLen)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (q : ℕ) (a : Salt) (g : Period → BitString kLen) (r : R)
    (hfree : r ∉ badSeedsOfO O a) :
    |(∑ H, (O.toPMF H).toReal *
        Pr[(kiRealBody f hm sel (fun t => pure (g t)) B q a (fun t => derivePK (g t)) r).run
          fun x => pure (H x)]) -
      ∑ H, (O.toPMF H).toReal * ∑ u : BitString mLen,
        (PMF.uniformOfFintype (BitString mLen) u).toReal *
          Pr[(kiBlindBody f (fun t => pure (g t)) B q a (fun t => derivePK (g t)) r u).run
            fun x => pure (H x)]| ≤
      ∑ H, (O.toPMF H).toReal * ∑ u : BitString mLen,
        (PMF.uniformOfFintype (BitString mLen) u).toReal *
          (((ProbComp.eval ((kiBlindBody f (fun t => pure (g t)) B q a (fun t => derivePK (g t))
            r u).runLog fun x => pure (H x))).map fun z => z.2.any fun e => padPred a r e.1)
              true).toReal := by
  have he : Function.Injective (fun p : Period × PKt =>
      (Sum.inr (a, p.1, p.2, r) : KIDomain Salt K Period PKt R)) := by
    rintro ⟨t₁, pk₁⟩ ⟨t₂, pk₂⟩ h; simpa using h
  rw [bind_uniform_extend_eq O he (fun p => not_mem_fixed_badSeeds O hfree p.1 p.2),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  let pk : Period → PKt := fun t => derivePK (g t)
  have hlog := bind_uniform_fixedPad_runLog_eq_blind f hm sel g B q a pk r H
  have hrun := congrArg (fun ν => (ν.map Prod.fst true).toReal) hlog
  simp only [PMF.map_bind, map_fst_eval_runLog, Probability.PMF.bind_apply_toReal] at hrun
  have hhit := congrArg (fun ν =>
    ((ν.map fun z => z.2.any fun e => padPred a r e.1) true).toReal) hlog
  simp only [PMF.map_bind, Probability.PMF.bind_apply_toReal] at hhit
  have hrew : (∑ v : Period × PKt → BitString kLen,
      (PMF.uniformOfFintype (Period × PKt → BitString kLen) v).toReal *
        Pr[(kiRealBody f hm sel (fun t => pure (g t)) B q a pk r).run
          fun x => pure (Function.extend (fun p : Period × PKt =>
            (Sum.inr (a, p.1, p.2, r) : KIDomain Salt K Period PKt R)) v H x)]) =
      ∑ pads, (PMF.uniformOfFintype (Period × PKt → BitString kLen) pads).toReal *
        Pr[(kiFixedPadBody f hm sel (fun t pk' => pads (t, pk')) g B q a pk r).run
          fun x => pure (plantPadO a r H pads x)] :=
    Finset.sum_congr rfl fun pads _ => by
      congr 1
      change Pr[(kiRealBody f hm sel (fun t => pure (g t)) B q a pk r).run
          fun x => pure (plantPadO a r H pads x)] = _
      simp only [run_kiRealBody_eq_fixedPad, plantPadO_inr_self]
  rw [hrew, ← hrun, ← hhit, ← Finset.sum_sub_distrib]
  simp_rw [← predHitProb_eq_runLog_toReal H (padPred a r)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun pads _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left
    (abs_run_agree_sub_le (plantPadO a r H pads) H (padPred a r) (plantPadO_agree a r H pads) _)
    ENNReal.toReal_nonneg

/-- Rewrite `bfromGame O (kiRealSelExp ...) B` success probability as an explicit average. -/
public theorem prob_kiRealSel_eq_avg [Nonempty Salt] [Nonempty K] [Nonempty R] {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (sel : Req → BitString mLen) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen) :
    (Game.succProbability (bfromGame O (kiRealSelExp derivePK f hm sel q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ sk : K,
        (Fintype.card R : ℝ)⁻¹ * ∑ r : R, ∑ H, (O.toPMF H).toReal *
          Pr[(kiPublicKeyM derivePK a sk >>= fun pk =>
            kiRealBody f hm sel (kiCorruptM a sk) B q a pk r).run fun x => pure (H x)] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle,
    Probability.PMF.bind_apply_toReal]
  have hrun (H : KIDomain Salt K Period PKt R → BitString kLen) :
      Pr[(kiRealSelExp derivePK f hm sel q B).run fun x => pure (H x)] =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ sk : K,
          (Fintype.card R : ℝ)⁻¹ * ∑ r : R,
            Pr[(kiPublicKeyM derivePK a sk >>= fun pk =>
              kiRealBody f hm sel (kiCorruptM a sk) B q a pk r).run fun x => pure (H x)] := by
    rw [kiRealSelExp]
    rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
    congr 1; refine Finset.sum_congr rfl fun a _ => ?_
    rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
    congr 1; refine Finset.sum_congr rfl fun sk _ => ?_
    rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
  simp_rw [hrun, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)))

/-- Rewrite `bfromGame O (kiIdealExp ...) B` success probability as an explicit average. -/
public theorem prob_kiIdeal_eq_avg [Nonempty Salt] [Nonempty R] {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen) :
    (Game.succProbability (bfromGame O (kiIdealExp derivePK f q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ g : Period → BitString kLen, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
          (Fintype.card R : ℝ)⁻¹ * ∑ r : R, ∑ H, (O.toPMF H).toReal *
            ∑ u : BitString mLen, (PMF.uniformOfFintype (BitString mLen) u).toReal *
              Pr[(kiBlindBody f (fun t => pure (g t)) B q a (fun t => derivePK (g t)) r u).run
                fun x => pure (H x)] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, kiIdealExp,
    Probability.PMF.bind_apply_toReal]
  simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
    PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring)))

/-- Rewrite `bfromGame O (kiSeedHitExp ...) B` success probability as an explicit average. -/
public theorem prob_kiSeedHit_eq_avg [Nonempty Salt] [Nonempty R] {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen) :
    (Game.succProbability (bfromGame O (kiSeedHitExp derivePK f q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ g : Period → BitString kLen, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
          (Fintype.card R : ℝ)⁻¹ * ∑ r : R, ∑ H, (O.toPMF H).toReal *
            ∑ u : BitString mLen, (PMF.uniformOfFintype (BitString mLen) u).toReal *
              (((ProbComp.eval ((kiBlindBody f (fun t => pure (g t)) B q a
                (fun t => derivePK (g t)) r u).runLog fun x => pure (H x))).map
                fun z => z.2.any fun e => padPred a r e.1) true).toReal := by
  have hrun (H : KIDomain Salt K Period PKt R → BitString kLen) :
      ((ProbComp.eval ((kiSeedHitExp derivePK f q B).run fun x => pure (H x))) true).toReal =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
          ∑ g : Period → BitString kLen, (PMF.uniformOfFintype (Period → BitString kLen) g).toReal *
            (Fintype.card R : ℝ)⁻¹ * ∑ r : R, ∑ u : BitString mLen,
              (PMF.uniformOfFintype (BitString mLen) u).toReal *
                (((ProbComp.eval ((kiBlindBody f (fun t => pure (g t)) B q a
                  (fun t => derivePK (g t)) r u).runLog fun x => pure (H x))).map
                  fun z => z.2.any fun e => padPred a r e.1) true).toReal := by
    rw [kiSeedHitExp]
    simp only [run_bind, run_sample, run_pure, run_simulateState_log, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    simp only [Probability.PMF.bind_apply_toReal, PMF.uniformOfFintype_apply_toReal,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => ?_
    have hpmf : ∀ (p : ProbComp (Bool × List (KIDomain Salt K Period PKt R × BitString kLen)))
        (d : ∀ (a' : Salt) (r' : R), Decidable (a' = a ∧ r' = r)),
        ((ProbComp.eval p).bind fun z => PMF.pure (z.2.any fun e => match e.1 with
          | Sum.inr (a', _, _, r') => @decide (a' = a ∧ r' = r) (d a' r')
          | Sum.inl _ => false)) =
        (ProbComp.eval p).map fun z => z.2.any fun e => padPred a r e.1 := fun p d => by
      rw [PMF.map]
      refine congrArg (PMF.bind _) (funext fun z => congrArg PMF.pure ?_)
      refine congrArg (fun p => z.2.any p) (funext fun e => ?_)
      cases e.1 with
      | inl _ => rfl
      | inr _ => dsimp only [padPred]; congr 1
    simp only [mul_assoc]
    congr 4
    exact congrArg (fun ν : PMF Bool => Pr[ν]) (hpmf _ _)
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [hrun, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring)))

end Hybrids

end Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE
