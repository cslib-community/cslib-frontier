/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.OmInv
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Positivity

/-!
# Cylinder Coupling for Tag-Isolated Salted Partially Blind Signatures

Proves the two uniform-slice cylinder couplings used by `Reduction.lean`:
* `expected_saltedPbsUnqueriedLoop_le`: over uniform `h : Info x M -> G`, the first unqueried
  forgery item passes verification with probability at most `1 / |G|`.
* `expected_saltedPbsAllQueried_eq_omInvLoop`: over uniform `h : Info x M -> G`, the all-queried
  tag-isolated forgery probability equals the exact `saltedPbsOmInvLoop` success probability over a
  uniform challenge vector `y : Fin ((q + 1) * T) -> G`.
-/

namespace Cslib.Crypto.AIROM.SaltedPartBlindSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Planted-Salt Tracking Loops -/

/-- Replace the salt-`a` slice of `H0` with `h : Info x M -> G`. -/
@[expose] public def plantSalt {Salt Info M G : Type} [DecidableEq Salt]
    (a : Salt) (H0 : SaltedPBSDomain Salt Info M → G) (h : Info × M → G) :
    SaltedPBSDomain Salt Info M → G :=
  fun q => if q.salt = a then h (q.info, q.msg) else H0 q

/-- Winning forgery record produced by `saltedPbsTrackLoop`. -/
public structure SaltedPBSTrackWin (Salt Info M G : Type) where
  /-- Forged target public info tag. -/
  info : Info
  /-- Winning forgery items. -/
  items : List (SaltedPBSForgeItem M Salt Info G)
  /-- Distinct salt-`a` RO queries recorded before `.forge`. -/
  roList : List (Info × M)

/-- Recording RO handler for a planted salt-`a` slice `h`. -/
@[expose] public def saltedPbsTrackOracle {Salt Info M G : Type}
    [DecidableEq Salt] [DecidableEq Info] [DecidableEq M]
    (a : Salt) (H0 : SaltedPBSDomain Salt Info M → G) (h : Info × M → G) :
    SaltedPBSDomain Salt Info M → StateT (List (Info × M)) ProbComp G :=
  fun q roList =>
    if q.salt ≠ a then pure (H0 q, roList)
    else if (q.info, q.msg) ∈ roList then pure (h (q.info, q.msg), roList)
    else pure (h (q.info, q.msg), roList ++ [(q.info, q.msg)])

/-- Instrumented OMUF loop recording distinct salt-`a` RO queries and returning a winning record. -/
@[expose] public def saltedPbsTrackLoop {PK Salt Info M G State : Type}
    [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq M] [DecidableEq G]
    (fwd inv : PK → Info → G → G) (pk : PK) (a : Salt)
    (H0 : SaltedPBSDomain Salt Info M → G) (h : Info × M → G)
    (B : SaltedPBSOnline PK Salt Info M G State) :
    ℕ → List Info → List (Info × M) → Option (State × G) →
      ProbComp (Option (SaltedPBSTrackWin Salt Info M G))
  | rem, signedTags, roList, st => do
    let (resp, roList') ←
      (ProbOracleComp.runState (B ⟨pk, a, st⟩) (saltedPbsTrackOracle a H0 h)).run roList
    match resp with
    | .forge info items =>
      if items.length = signedTags.count info + 1 ∧ (items.map SaltedPBSForgeItem.msg).Nodup ∧
          items.all (fun item => decide (item.sig.salt = a ∧ item.sig.info = info ∧
            fwd pk info item.sig.elem = h (info, item.msg))) then
        return some ⟨info, items, roList'⟩
      else return none
    | .sign info blinded st' => match rem with
      | 0 => return none
      | rem' + 1 =>
        saltedPbsTrackLoop fwd inv pk a H0 h B rem' (info :: signedTags) roList'
          (some (st', inv pk info blinded))

/-- Unqueried-forgery loop testing the first unqueried forgery item against `h`. -/
@[expose] public def saltedPbsUnqueriedLoop {PK Salt Info M G State : Type}
    [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq M] [DecidableEq G]
    (fwd inv : PK → Info → G → G) (pk : PK) (a : Salt)
    (H0 : SaltedPBSDomain Salt Info M → G) (h : Info × M → G)
    (B : SaltedPBSOnline PK Salt Info M G State) :
    ℕ → List (Info × M) → Option (State × G) → ProbComp Bool
  | rem, roList, st => do
    let (resp, roList') ←
      (ProbOracleComp.runState (B ⟨pk, a, st⟩) (saltedPbsTrackOracle a H0 h)).run roList
    match resp with
    | .forge info items =>
      match items.find? fun item => decide ((info, item.msg) ∉ roList') with
      | none => return false
      | some item => return decide (fwd pk info item.sig.elem = h (info, item.msg))
    | .sign info blinded st' => match rem with
      | 0 => return false
      | rem' + 1 =>
        saltedPbsUnqueriedLoop fwd inv pk a H0 h B rem' roList' (some (st', inv pk info blinded))

/-- All-queried acceptance predicate on a planted salt-`a` slice `h`. -/
@[expose] public def saltedPbsAllQueriedCheck {PK Salt Info M G : Type}
    [DecidableEq Salt] [DecidableEq Info] [DecidableEq M] [DecidableEq G]
    (fwd : PK → Info → G → G) (pk : PK) (a : Salt) (h : Info × M → G)
    (signedTags : List Info) (roList : List (Info × M))
    (info : Info) (items : List (SaltedPBSForgeItem M Salt Info G)) : Bool :=
  decide (items.length = signedTags.count info + 1 ∧ (items.map SaltedPBSForgeItem.msg).Nodup) &&
    items.all fun item =>
      decide ((info, item.msg) ∈ roList ∧ item.sig.salt = a ∧ item.sig.info = info ∧
        fwd pk info item.sig.elem = h (info, item.msg))

/-- All-queried forgery loop accepting iff `saltedPbsAllQueriedCheck` passes. -/
@[expose] public def saltedPbsAllQueriedLoop {PK Salt Info M G State : Type}
    [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq M] [DecidableEq G]
    (fwd inv : PK → Info → G → G) (pk : PK) (a : Salt)
    (H0 : SaltedPBSDomain Salt Info M → G) (h : Info × M → G)
    (B : SaltedPBSOnline PK Salt Info M G State) :
    ℕ → List Info → List (Info × M) → Option (State × G) → ProbComp Bool
  | rem, signedTags, roList, st => do
    let (resp, roList') ←
      (ProbOracleComp.runState (B ⟨pk, a, st⟩) (saltedPbsTrackOracle a H0 h)).run roList
    match resp with
    | .forge info items =>
      return saltedPbsAllQueriedCheck fwd pk a h signedTags roList' info items
    | .sign info blinded st' => match rem with
      | 0 => return false
      | rem' + 1 =>
        saltedPbsAllQueriedLoop fwd inv pk a H0 h B rem' (info :: signedTags) roList'
          (some (st', inv pk info blinded))

/-! ### Normalized Conditional Cylinder Expectation -/

section CondCyl

variable {α G : Type} [Fintype α] [DecidableEq α] [Fintype G] [Nonempty G]

private noncomputable def condCyl (J : Finset α) (z : α → G) (g : (α → G) → ℝ) : ℝ :=
  open scoped Classical in
  (Fintype.card G : ℝ) ^ J.card *
    ∑ f : α → G, if ∀ x ∈ J, f x = z x then (uniformOracle α G f).toReal * g f else 0

private theorem condCyl_empty (z : α → G) (g : (α → G) → ℝ) :
    condCyl ∅ z g = ∑ f : α → G, (uniformOracle α G f).toReal * g f := by
  simp [condCyl]

private theorem condCyl_congr (J : Finset α) (z : α → G) {g₁ g₂ : (α → G) → ℝ}
    (h : ∀ f, (∀ x ∈ J, f x = z x) → g₁ f = g₂ f) :
    condCyl J z g₁ = condCyl J z g₂ := by
  classical
  unfold condCyl
  refine congrArg _ (Finset.sum_congr rfl fun f _ => ?_)
  by_cases hf : ∀ x ∈ J, f x = z x
  · rw [ite_eq_left hf, ite_eq_left hf, h f hf]
  · rw [ite_eq_right hf, ite_eq_right hf]

private theorem condCyl_le (J : Finset α) (z : α → G) {g₁ g₂ : (α → G) → ℝ}
    (h : ∀ f, (∀ x ∈ J, f x = z x) → g₁ f ≤ g₂ f) :
    condCyl J z g₁ ≤ condCyl J z g₂ := by
  classical
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => ?_) (by positivity)
  by_cases hf : ∀ x ∈ J, f x = z x
  · rw [ite_eq_left hf, ite_eq_left hf]
    exact mul_le_mul_of_nonneg_left (h f hf) ENNReal.toReal_nonneg
  · rw [ite_eq_right hf, ite_eq_right hf]

private theorem condCyl_const (J : Finset α) (z : α → G) (c : ℝ) :
    condCyl J z (fun _ => c) = c := by
  classical
  unfold condCyl
  have hcyl := uniformOracle_cylinder_toReal (D := α) (R := G) J z
  rw [Probability.PMF.toOuterMeasure_apply_toReal] at hcyl
  have hsum : (∑ f : α → G, if ∀ x ∈ J, f x = z x then
      (uniformOracle α G f).toReal * c else 0) =
      (1 / (Fintype.card G : ℝ) ^ J.card) * c := by
    rw [← hcyl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : ∀ x ∈ J, f x = z x
    · rw [ite_eq_left hf, ite_eq_left (show f ∈ {h : α → G | ∀ x ∈ J, h x = z x} from hf)]
    · rw [ite_eq_right hf, ite_eq_right (show f ∉ {h : α → G | ∀ x ∈ J, h x = z x} from hf),
        zero_mul]
  have hpos : (0 : ℝ) < (Fintype.card G : ℝ) ^ J.card := by positivity
  rw [hsum, ← mul_assoc, mul_one_div_cancel hpos.ne', one_mul]

private theorem condCyl_const_mul (J : Finset α) (z : α → G) (c : ℝ) (g : (α → G) → ℝ) :
    condCyl J z (fun f => c * g f) = c * condCyl J z g := by
  classical
  unfold condCyl
  rw [mul_left_comm]
  refine congrArg _ (Eq.trans ?_ (Finset.mul_sum _ _ _).symm)
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : ∀ x ∈ J, f x = z x
  · rw [ite_eq_left hf, ite_eq_left hf]
    ring
  · rw [ite_eq_right hf, ite_eq_right hf, mul_zero]

private theorem condCyl_fin_sum {ι : Type*} [Fintype ι] (J : Finset α) (z : α → G)
    (g : ι → (α → G) → ℝ) :
    condCyl J z (fun f => ∑ i : ι, g i f) = ∑ i : ι, condCyl J z (g i) := by
  classical
  unfold condCyl
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun f _ => ?_)
  by_cases hf : ∀ x ∈ J, f x = z x
  · rw [ite_eq_left hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (ite_eq_left hf).symm
  · rw [ite_eq_right hf]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right hf).symm

private theorem condCyl_split (J : Finset α) (z : α → G) {x : α} (hx : x ∉ J)
    (g : (α → G) → ℝ) :
    condCyl J z g =
      (Fintype.card G : ℝ)⁻¹ * ∑ v : G, condCyl (insert x J) (Function.update z x v) g := by
  classical
  have hG : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := G)
  unfold condCyl
  simp_rw [Finset.card_insert_of_notMem hx, pow_succ, ← Finset.mul_sum]
  rw [← mul_assoc, mul_left_comm (Fintype.card G : ℝ)⁻¹, inv_mul_cancel₀ hG, mul_one]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : ∀ u ∈ J, f u = z u
  · rw [ite_eq_left hf, Finset.sum_eq_single (f x)]
    · rw [ite_eq_left fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | huJ
        · simp
        · simp [show u ≠ x from fun h => hx (h ▸ huJ), hf u huJ]]
    · intro v _ hne
      rw [ite_eq_right fun h => hne (by simpa using (h x (Finset.mem_insert_self x J)).symm)]
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hf]
    exact (Finset.sum_eq_zero fun v _ => ite_eq_right fun h =>
      hf fun u huJ => by
        simpa [show u ≠ x from fun h' => hx (h' ▸ huJ)] using
          h u (Finset.mem_insert_of_mem huJ)).symm

private theorem prob_runState_inl {D R σ α : Type} (O : D → StateT σ ProbComp R)
    (n : ℕ) (cont : Fin (n + 1) → ProbOracleComp (fun _ : D => R) α) (s : σ)
    (next : α × σ → ProbComp Bool) :
    Pr[(ProbOracleComp.runState (OracleComp.query (Sum.inl n) >>= cont) O).run s >>= next] =
      ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ c : Fin (n + 1), Pr[(ProbOracleComp.runState (cont c) O).run s >>= next] := by
  have heq : (ProbOracleComp.runState (OracleComp.query (Sum.inl n) >>= cont) O).run s >>= next =
      ProbComp.unifFin n >>= fun c => (ProbOracleComp.runState (cont c) O).run s >>= next := by
    rw [runState_bind]
    rfl
  rw [heq, ProbComp.probability_bind]
  simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin]
  rw [← Finset.mul_sum]

private theorem runState_inr_eq {D R σ α : Type} (O : D → StateT σ ProbComp R)
    (q : D) (cont : R → ProbOracleComp (fun _ : D => R) α) (s : σ)
    (next : α × σ → ProbComp Bool) :
    (ProbOracleComp.runState (OracleComp.query (Sum.inr q) >>= cont) O).run s >>= next =
      O q s >>= fun rs => (ProbOracleComp.runState (cont rs.1) O).run rs.2 >>= next := by
  change (ProbOracleComp.runState
    (ProbOracleComp.query (spec := fun _ : D => R) q >>= cont) O).run s >>= next = _
  rw [runState_bind, runState_query, StateT.run_bind, bind_assoc]
  rfl

end CondCyl

/-! ### Unqueried Forgery Bound -/

section Unqueried

variable {PK Salt Info M G State : Type}
  [DecidableEq Salt] [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [Fintype G]

private theorem condCyl_unqueriedStep_le {α : Type} (a : Salt)
    (H0 : SaltedPBSDomain Salt Info M → G)
    (p : ProbOracleComp (fun _ : SaltedPBSDomain Salt Info M => G) α)
    (next : (Info × M → G) → α × List (Info × M) → ProbComp Bool)
    (hnext : ∀ (v : α) (roList : List (Info × M)) (z : Info × M → G),
      condCyl roList.toFinset z (fun h => Pr[next h (v, roList)]) ≤ (Fintype.card G : ℝ)⁻¹) :
    ∀ (roList : List (Info × M)) (z : Info × M → G),
      condCyl roList.toFinset z (fun h =>
        Pr[(ProbOracleComp.runState p (saltedPbsTrackOracle a H0 h)).run roList >>= next h]) ≤
        (Fintype.card G : ℝ)⁻¹ := by
  induction p using OracleComp.induction with
  | pure v =>
    intro roList z
    simpa [runState_pure, StateT.run_pure, pure_bind] using hnext v roList z
  | query_bind q cont ih =>
    intro roList z
    cases q with
    | inl n =>
      change condCyl roList.toFinset z (fun h =>
        Pr[(ProbOracleComp.runState (OracleComp.query (Sum.inl n) >>= cont)
          (saltedPbsTrackOracle a H0 h)).run roList >>= next h]) ≤ _
      rw [condCyl_congr roList.toFinset z fun h _ => prob_runState_inl _ n cont roList (next h),
        condCyl_const_mul, condCyl_fin_sum]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c roList z)
        (by positivity)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ (by positivity) _
    | inr q =>
      change condCyl roList.toFinset z (fun h =>
        Pr[(ProbOracleComp.runState (OracleComp.query (Sum.inr q) >>= cont)
          (saltedPbsTrackOracle a H0 h)).run roList >>= next h]) ≤ _
      rw [condCyl_congr roList.toFinset z fun h _ =>
        congrArg (Pr[·]) (runState_inr_eq _ q cont roList (next h))]
      dsimp only [saltedPbsTrackOracle]
      by_cases ha : q.salt ≠ a
      · refine (condCyl_congr roList.toFinset z fun h _ => by
          rw [ite_eq_left ha, pure_bind]).trans_le (ih (H0 q) roList z)
      · by_cases hm : (q.info, q.msg) ∈ roList
        · refine (condCyl_congr roList.toFinset z fun h hr => by
            simp only [ha, hm, ↓reduceIte, pure_bind,
              hr (q.info, q.msg) (List.mem_toFinset.mpr hm)]).trans_le
            (ih (z (q.info, q.msg)) roList z)
        · have hm' : (q.info, q.msg) ∉ roList.toFinset := fun h => hm (List.mem_toFinset.mp h)
          rw [condCyl_split roList.toFinset z hm']
          refine (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (g := fun _ => (Fintype.card G : ℝ)⁻¹) fun v _ => ?_)
            (by positivity)).trans_eq ?_
          · have hfin : (roList ++ [(q.info, q.msg)]).toFinset =
                insert (q.info, q.msg) roList.toFinset := by
              ext u
              simp [or_comm]
            have hrec := ih v (roList ++ [(q.info, q.msg)]) (Function.update z (q.info, q.msg) v)
            rw [hfin] at hrec
            exact (condCyl_congr _ _ fun h hr => by
              simp only [ha, hm, ↓reduceIte, pure_bind,
                show h (q.info, q.msg) = v by
                  simpa using hr (q.info, q.msg) (Finset.mem_insert_self _ _)]).trans_le hrec
          · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            exact inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero (α := G)) _

omit [DecidableEq Salt] in
private theorem condCyl_unqueriedForge_le [DecidableEq G] (fwd : PK → Info → G → G) (pk : PK)
    (info : Info) (items : List (SaltedPBSForgeItem M Salt Info G))
    (roList : List (Info × M)) (z : Info × M → G) :
    condCyl roList.toFinset z (fun h =>
      Pr[match items.find? (fun item => decide ((info, item.msg) ∉ roList)) with
        | none => pure false
        | some item => pure (decide (fwd pk info item.sig.elem = h (info, item.msg)))]) ≤
      (Fintype.card G : ℝ)⁻¹ := by
  cases hfind : items.find? (fun item => decide ((info, item.msg) ∉ roList)) with
  | none =>
    simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toReal_zero, condCyl_const]
    positivity
  | some item =>
    have hm' : (info, item.msg) ∉ roList.toFinset := by
      simpa using List.find?_some hfind
    rw [condCyl_split roList.toFinset z hm', Finset.sum_eq_single (fwd pk info item.sig.elem)]
    · refine (mul_le_mul_of_nonneg_left (condCyl_le _ _ fun h _ =>
        Probability.PMF.toReal_apply_le_one _ _) (by positivity)).trans_eq ?_
      rw [condCyl_const, mul_one]
    · intro v _ hne
      refine (condCyl_congr _ _ (g₂ := fun _ => 0) fun h hr => ?_).trans (condCyl_const _ _ 0)
      have hv : h (info, item.msg) = v := by
        simpa using hr (info, item.msg) (Finset.mem_insert_self _ _)
      simp [hv, Ne.symm hne]
    · exact fun h => absurd (Finset.mem_univ _) h

private theorem condCyl_unqueriedLoop_le [DecidableEq G] (fwd inv : PK → Info → G → G) (pk : PK)
    (a : Salt) (H0 : SaltedPBSDomain Salt Info M → G) (B : SaltedPBSOnline PK Salt Info M G State) :
    ∀ (rem : ℕ) (roList : List (Info × M)) (st : Option (State × G)) (z : Info × M → G),
      condCyl roList.toFinset z
        (fun h => Pr[saltedPbsUnqueriedLoop fwd inv pk a H0 h B rem roList st]) ≤
        (Fintype.card G : ℝ)⁻¹
  | rem, roList, st, z => by
    conv_lhs =>
      arg 3
      ext h
      rw [saltedPbsUnqueriedLoop]
    refine condCyl_unqueriedStep_le a H0 (B ⟨pk, a, st⟩) _ (fun resp roList' z' => ?_) roList z
    cases resp with
    | forge info items => exact condCyl_unqueriedForge_le fwd pk info items roList' z'
    | sign info blinded st' =>
      dsimp only
      cases rem with
      | zero =>
        simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
          ENNReal.toReal_zero, condCyl_const]
        positivity
      | succ rem' =>
        exact condCyl_unqueriedLoop_le fwd inv pk a H0 B rem' roList'
          (some (st', inv pk info blinded)) z'

/-- Expected probability of an unqueried forgery over uniform `h : Info x M -> G` is at most
`1 / |G|`. -/
public theorem expected_saltedPbsUnqueriedLoop_le [DecidableEq G] (fwd inv : PK → Info → G → G)
    (pk : PK) (a : Salt) (H0 : SaltedPBSDomain Salt Info M → G) (q : ℕ)
    (B : SaltedPBSOnline PK Salt Info M G State) :
    ∑ h : Info × M → G, (uniformOracle (Info × M) G h).toReal *
        Pr[saltedPbsUnqueriedLoop fwd inv pk a H0 h B q [] none] ≤
      1 / (Fintype.card G : ℝ) := by
  have hz := condCyl_unqueriedLoop_le fwd inv pk a H0 B q [] none (fun _ => 0)
  simpa only [List.toFinset_nil, condCyl_empty, one_div] using hz

end Unqueried

/-! ### Exact Lazy Challenge-Vector Coupling -/

section LazyHelpers

private def prefixFinset (N L : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j => j.val < L

private theorem prefixFinset_zero (N : ℕ) : prefixFinset N 0 = ∅ :=
  Finset.ext fun _ => by simp [prefixFinset]

private theorem notMem_prefixFinset {N L : ℕ} (hL : L < N) :
    (⟨L, hL⟩ : Fin N) ∉ prefixFinset N L := by simp [prefixFinset]

private theorem prefixFinset_succ {N L : ℕ} (hL : L < N) :
    prefixFinset N (L + 1) = insert ⟨L, hL⟩ (prefixFinset N L) := by
  ext j
  simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]
  omega

private def TablesAgree {Info M G : Type} {N : ℕ} (roList : List (Info × M))
    (z : Info × M → G) (w : Fin N → G) : Prop :=
  roList.Nodup ∧
    ∀ (j : ℕ) (hj : j < roList.length) (hN : j < N), z (roList[j]'hj) = w ⟨j, hN⟩

private theorem tablesAgree_append {Info M G : Type} [DecidableEq Info] [DecidableEq M]
    {N : ℕ} {roList : List (Info × M)} {z : Info × M → G} {w : Fin N → G} {key : Info × M}
    (hkey : key ∉ roList) (hL : roList.length < N) (v : G) (hag : TablesAgree roList z w) :
    TablesAgree (roList ++ [key]) (Function.update z key v)
      (Function.update w ⟨roList.length, hL⟩ v) := by
  refine ⟨List.nodup_append.mpr ⟨hag.1, List.nodup_singleton key, fun x hx y hy hxy =>
      hkey (List.mem_singleton.mp hy ▸ hxy ▸ hx)⟩, fun j hj hN => ?_⟩
  simp only [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < roList.length
  · rw [List.getElem_append_left hlt,
      Function.update_of_ne (show roList[j]'hlt ≠ key from fun heq =>
        hkey (heq ▸ List.getElem_mem hlt)),
      Function.update_of_ne (show (⟨j, hN⟩ : Fin N) ≠ ⟨roList.length, hL⟩ from fun heq =>
        Nat.ne_of_lt hlt (congrArg Fin.val heq))]
    exact hag.2 j hlt hN
  · obtain rfl : j = roList.length := by omega
    simp [List.getElem_append_right (le_refl _)]

end LazyHelpers

section LazyCoupling

variable {PK Salt Info M G State : Type}
  [DecidableEq Salt] [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [Fintype G]

private theorem condCyl_allQueriedStep_inr_eq {α : Type} {N m extra : ℕ} (a : Salt)
    (H0 : SaltedPBSDomain Salt Info M → G) (q : SaltedPBSDomain Salt Info M)
    (cont : G → ProbOracleComp (fun _ : SaltedPBSDomain Salt Info M => G) α)
    (n₁ : (Info × M → G) → α × List (Info × M) → ProbComp Bool)
    (n₂ : (Fin N → G) → α × List (Info × M) → ProbComp Bool)
    (ih : ∀ (r : G) (roList : List (Info × M)) (z : Info × M → G) (w : Fin N → G),
      TablesAgree roList z w → roList.length + m + extra ≤ N →
      condCyl roList.toFinset z (fun h =>
        Pr[(ProbOracleComp.runState (cont r) (saltedPbsTrackOracle a H0 h)).run roList >>= n₁ h]) =
      condCyl (prefixFinset N roList.length) w (fun y =>
        Pr[(ProbOracleComp.runState (cont r) (saltedPbsOmInvOracle a H0 y)).run roList >>= n₂ y]))
    (roList : List (Info × M)) (z : Info × M → G) (w : Fin N → G)
    (hag : TablesAgree roList z w) (hlen : roList.length + (m + 1) + extra ≤ N) :
    condCyl roList.toFinset z (fun h =>
      Pr[(ProbOracleComp.runState (OracleComp.query (Sum.inr q) >>= cont)
        (saltedPbsTrackOracle a H0 h)).run roList >>= n₁ h]) =
    condCyl (prefixFinset N roList.length) w (fun y =>
      Pr[(ProbOracleComp.runState (OracleComp.query (Sum.inr q) >>= cont)
        (saltedPbsOmInvOracle a H0 y)).run roList >>= n₂ y]) := by
  rw [condCyl_congr roList.toFinset z fun h _ =>
      congrArg (Pr[·]) (runState_inr_eq _ q cont roList (n₁ h)),
    condCyl_congr (prefixFinset N roList.length) w fun y _ =>
      congrArg (Pr[·]) (runState_inr_eq _ q cont roList (n₂ y))]
  dsimp only [saltedPbsTrackOracle, saltedPbsOmInvOracle]
  by_cases ha : q.salt ≠ a
  · refine (condCyl_congr roList.toFinset z fun h _ => by rw [ite_eq_left ha, pure_bind]).trans
      ((ih (H0 q) roList z w hag (by omega)).trans
        (condCyl_congr (prefixFinset N roList.length) w fun y _ => by
          rw [ite_eq_left ha, pure_bind]).symm)
  · by_cases hm : (q.info, q.msg) ∈ roList
    · have hidx_lt := List.idxOf_lt_length_iff.mpr hm
      have hidx_N : roList.idxOf (q.info, q.msg) < N := by omega
      have hzw : z (q.info, q.msg) = w ⟨roList.idxOf (q.info, q.msg), hidx_N⟩ := by
        simpa only [List.getElem_idxOf hidx_lt] using hag.2 _ hidx_lt hidx_N
      refine (condCyl_congr roList.toFinset z fun h hr => by
          simp only [ha, hm, ↓reduceIte, pure_bind,
            hr (q.info, q.msg) (List.mem_toFinset.mpr hm)]).trans
        ((ih (z (q.info, q.msg)) roList z w hag (by omega)).trans
          (condCyl_congr (prefixFinset N roList.length) w fun y hy => by
            simp only [ha, hm, ↓reduceIte, hidx_N, ↓reduceDIte, pure_bind,
              hy ⟨_, hidx_N⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_lt⟩), ← hzw]).symm)
    · have hL : roList.length < N := by omega
      have hm' : (q.info, q.msg) ∉ roList.toFinset := fun h => hm (List.mem_toFinset.mp h)
      have hfin : (roList ++ [(q.info, q.msg)]).toFinset =
          insert (q.info, q.msg) roList.toFinset := Finset.ext fun u => by simp [or_comm]
      rw [condCyl_split roList.toFinset z hm',
        condCyl_split (prefixFinset N roList.length) w (notMem_prefixFinset hL)]
      refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
      have hrec := ih v (roList ++ [(q.info, q.msg)]) (Function.update z (q.info, q.msg) v)
        (Function.update w ⟨roList.length, hL⟩ v) (tablesAgree_append hm hL v hag)
        (by rw [List.length_append, List.length_singleton]
            omega)
      rw [hfin, List.length_append, List.length_singleton, prefixFinset_succ hL] at hrec
      refine (condCyl_congr _ _ fun h hr => by
          simp only [ha, hm, ↓reduceIte, pure_bind,
            show h (q.info, q.msg) = v by
              simpa using hr (q.info, q.msg) (Finset.mem_insert_self _ _)]).trans
        (hrec.trans (condCyl_congr _ _ fun y hy => by
          simp only [ha, hm, ↓reduceIte, hL, ↓reduceDIte, pure_bind,
            show y ⟨roList.length, hL⟩ = v by
              simpa using hy ⟨roList.length, hL⟩ (Finset.mem_insert_self _ _)]).symm)

private theorem condCyl_allQueriedStep_eq {α : Type} {N extra : ℕ} (a : Salt)
    (H0 : SaltedPBSDomain Salt Info M → G)
    {p : ProbOracleComp (fun _ : SaltedPBSDomain Salt Info M => G) α} {k : ℕ}
    (hp : p.IsQueryBounded k)
    (n₁ : (Info × M → G) → α × List (Info × M) → ProbComp Bool)
    (n₂ : (Fin N → G) → α × List (Info × M) → ProbComp Bool)
    (hnext : ∀ (v : α) (roList : List (Info × M)) (z : Info × M → G) (w : Fin N → G),
      TablesAgree roList z w → roList.length + extra ≤ N →
      condCyl roList.toFinset z (fun h => Pr[n₁ h (v, roList)]) =
        condCyl (prefixFinset N roList.length) w (fun y => Pr[n₂ y (v, roList)])) :
    ∀ (roList : List (Info × M)) (z : Info × M → G) (w : Fin N → G),
      TablesAgree roList z w → roList.length + k + extra ≤ N →
      condCyl roList.toFinset z (fun h =>
        Pr[(ProbOracleComp.runState p (saltedPbsTrackOracle a H0 h)).run roList >>= n₁ h]) =
      condCyl (prefixFinset N roList.length) w (fun y =>
        Pr[(ProbOracleComp.runState p (saltedPbsOmInvOracle a H0 y)).run roList >>= n₂ y]) := by
  induction hp with
  | pure v m =>
    exact fun roList z w hag hlen => by
      simpa [runState_pure, StateT.run_pure, pure_bind] using hnext v roList z w hag (by omega)
  | liftBind q cont m _ ih =>
    intro roList z w hag hlen
    cases q with
    | inl d =>
      rw [condCyl_congr roList.toFinset z fun h _ => prob_runState_inl _ d cont roList (n₁ h),
        condCyl_congr (prefixFinset N roList.length) w fun y _ =>
          prob_runState_inl _ d cont roList (n₂ y),
        condCyl_const_mul, condCyl_const_mul, condCyl_fin_sum, condCyl_fin_sum]
      exact congrArg _ (Finset.sum_congr rfl fun c _ => ih c roList z w hag (by simpa using hlen))
    | inr q => exact condCyl_allQueriedStep_inr_eq a H0 q cont n₁ n₂ ih roList z w hag hlen

omit [Fintype Info] [Fintype M] [AddCommGroup G] [Fintype G] in
private theorem allQueriedCheck_eq_omInvCheck [DecidableEq G] {N : ℕ}
    (fwd : PK → Info → G → G) (pk : PK) (a : Salt)
    (signedTags : List Info) (roList : List (Info × M)) (info : Info)
    (items : List (SaltedPBSForgeItem M Salt Info G))
    (z : Info × M → G) (w : Fin N → G) (hag : TablesAgree roList z w) (hlen : roList.length ≤ N)
    (h : Info × M → G) (hh : ∀ x ∈ roList.toFinset, h x = z x)
    (y : Fin N → G) (hy : ∀ j ∈ prefixFinset N roList.length, y j = w j) :
    saltedPbsAllQueriedCheck fwd pk a h signedTags roList info items =
      saltedPbsOmInvCheck fwd pk a y signedTags roList info items := by
  unfold saltedPbsAllQueriedCheck saltedPbsOmInvCheck
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  refine forall_congr' fun item => imp_congr_right fun _ => ?_
  by_cases hm : (info, item.msg) ∈ roList
  · have hidx_lt : roList.idxOf (info, item.msg) < roList.length :=
      List.idxOf_lt_length_iff.mpr hm
    have hidx_N : roList.idxOf (info, item.msg) < N := lt_of_lt_of_le hidx_lt hlen
    have hh_eq : h (info, item.msg) = z (info, item.msg) := hh _ (List.mem_toFinset.mpr hm)
    have hzw : z (info, item.msg) = w ⟨roList.idxOf (info, item.msg), hidx_N⟩ := by
      simpa only [List.getElem_idxOf hidx_lt] using
        hag.2 (roList.idxOf (info, item.msg)) hidx_lt hidx_N
    have hy_eq : y ⟨roList.idxOf (info, item.msg), hidx_N⟩ =
        w ⟨roList.idxOf (info, item.msg), hidx_N⟩ :=
      hy _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_lt⟩)
    simp only [hm, true_and, ↓reduceIte, hidx_N, ↓reduceDIte, hh_eq, hzw, hy_eq]
  · simp [hm]

private theorem condCyl_allQueriedLoop_eq [DecidableEq G] {T N : ℕ}
    (fwd inv : PK → Info → G → G) (pk : PK) (a : Salt) (H0 : SaltedPBSDomain Salt Info M → G)
    {B : SaltedPBSOnline PK Salt Info M G State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (signedTags : List Info) (roList : List (Info × M)) (st : Option (State × G))
      (z : Info × M → G) (w : Fin N → G),
      TablesAgree roList z w → roList.length + (rem + 1) * T ≤ N →
      condCyl roList.toFinset z
        (fun h => Pr[saltedPbsAllQueriedLoop fwd inv pk a H0 h B rem signedTags roList st]) =
      condCyl (prefixFinset N roList.length) w
        (fun y => Pr[saltedPbsOmInvLoop fwd inv pk a H0 y B rem signedTags roList st])
  | rem, signedTags, roList, st, z, w, hag, hlen => by
    conv_lhs =>
      arg 3
      ext h
      rw [saltedPbsAllQueriedLoop]
    conv_rhs =>
      arg 3
      ext y
      rw [saltedPbsOmInvLoop]
    refine condCyl_allQueriedStep_eq (extra := rem * T) a H0 (hB ⟨pk, a, st⟩) _ _
      (fun resp roList' z' w' hag' hlen' => ?_) roList z w hag (by nlinarith)
    cases resp with
    | forge info items =>
      dsimp only
      have hc := allQueriedCheck_eq_omInvCheck fwd pk a signedTags roList' info items z' w' hag'
        (by omega)
      have h1 := (condCyl_congr roList'.toFinset z'
        (g₁ := fun h =>
          Pr[pure (saltedPbsAllQueriedCheck fwd pk a h signedTags roList' info items)])
        (g₂ := fun _ =>
          Pr[pure (saltedPbsAllQueriedCheck fwd pk a z' signedTags roList' info items)])
        fun h hh => by rw [hc h hh w' (fun _ _ => rfl), ← hc z' (fun _ _ => rfl) w'
          (fun _ _ => rfl)]).trans (condCyl_const _ _ _)
      have h2 := (condCyl_congr (prefixFinset N roList'.length) w'
        (g₁ := fun y => Pr[pure (saltedPbsOmInvCheck fwd pk a y signedTags roList' info items)])
        (g₂ := fun _ =>
          Pr[pure (saltedPbsAllQueriedCheck fwd pk a z' signedTags roList' info items)])
        fun y hy => by rw [← hc z' (fun _ _ => rfl) y hy]).trans (condCyl_const _ _ _)
      exact h1.trans h2.symm
    | sign info blinded st' =>
      dsimp only
      cases rem with
      | zero =>
        dsimp only
        rw [condCyl_const, condCyl_const]
      | succ rem' =>
        exact condCyl_allQueriedLoop_eq fwd inv pk a H0 hB rem' (info :: signedTags) roList'
          (some (st', inv pk info blinded)) z' w' hag' hlen'

/-- **Exact Lazy Challenge-Vector Coupling.** Over a uniform salt-`a` slice `h : Info x M -> G`,
the expected all-queried tag-isolated forgery probability equals the exact expected success
probability of `saltedPbsOmInvLoop` over a uniform challenge vector `y : Fin ((q + 1) * T) -> G`.
-/
public theorem expected_saltedPbsAllQueried_eq_omInvLoop [DecidableEq G] {q T : ℕ}
    (fwd inv : PK → Info → G → G) (pk : PK) (a : Salt)
    (H0 : SaltedPBSDomain Salt Info M → G)
    {B : SaltedPBSOnline PK Salt Info M G State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∑ h : Info × M → G, (uniformOracle (Info × M) G h).toReal *
        Pr[saltedPbsAllQueriedLoop fwd inv pk a H0 h B q [] [] none] =
      ∑ y : Fin ((q + 1) * T) → G, (uniformOracle (Fin ((q + 1) * T)) G y).toReal *
        Pr[saltedPbsOmInvLoop fwd inv pk a H0 y B q [] [] none] := by
  have h := condCyl_allQueriedLoop_eq (N := (q + 1) * T) fwd inv pk a H0 hB q [] [] none
    (fun _ => 0) (fun _ => 0) ⟨List.nodup_nil, fun _ hj => absurd hj (by simp)⟩ (by simp)
  simpa only [List.toFinset_nil, List.length_nil, prefixFinset_zero, condCyl_empty] using h

end LazyCoupling

end Cslib.Crypto.AIROM.SaltedPartBlindSig
