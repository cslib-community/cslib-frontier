/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedMD.LazyOracle
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Support and Collision Bounds for Deferred Salted Merkle-Damgard Runs

Internal proof module defining `badDraw`, `DomEq`, and the support cardinality and monotonicity
bounds for `runAdvDef`, `evalPrefDef`, `evalMsgDef`, and `defLoop`.
-/

namespace Cslib.Crypto.AIROM.SaltedMD

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section DeferredBounds

variable {Salt CV B State : Type} {L : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype CV] [Nonempty CV] [DecidableEq CV]
  [Fintype B] [DecidableEq B]

/-- Draws `n` independent uniform chaining values and reports any repeat or hit in `adv`. -/
@[expose] public noncomputable def badDraw (n : ℕ) (seen : List CV) (adv : Finset CV) :
    ProbComp Bool :=
  match n with
  | 0 => pure (decide (¬ seen.Nodup ∨ ∃ v ∈ seen, v ∈ adv))
  | k + 1 => ProbComp.uniform CV >>= fun v => badDraw k (v :: seen) adv

/-- Union bound on the probability that `badDraw` collides with `seen`, `adv`, or itself. -/
public theorem prob_badDraw_le :
    ∀ (n : ℕ) (seen : List CV) (adv : Finset CV),
      seen.Nodup → (∀ v ∈ seen, v ∉ adv) →
      Pr[badDraw n seen adv] ≤
        ((n * (seen.length + adv.card) + n.choose 2 : ℕ) : ℝ) / (Fintype.card CV : ℝ)
  | 0, seen, adv, hnd, hdis => by
    have hne : ¬ ∃ v ∈ seen, v ∈ adv := fun ⟨v, hv, ha⟩ => hdis v hv ha
    simp [badDraw, hnd, hne]
  | k + 1, seen, adv, hnd, hdis => by
    have hN : (0 : ℝ) < Fintype.card CV := by exact_mod_cast Fintype.card_pos (α := CV)
    let badSet : Finset CV := seen.toFinset ∪ adv
    have hbadCard : badSet.card ≤ seen.length + adv.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right seen.toFinset_card_le _)
    unfold badDraw
    rw [ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div]
    have hterm (v : CV) : Pr[badDraw k (v :: seen) adv] ≤
        (if v ∈ badSet then (1 : ℝ) else 0) +
          ((k * (seen.length + 1 + adv.card) + k.choose 2 : ℕ) : ℝ) / (Fintype.card CV : ℝ) := by
      by_cases hv : v ∈ badSet
      · rw [ite_eq_left hv]
        exact (Probability.PMF.toReal_apply_le_one _ _).trans
          (le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_right hv, zero_add]
        have hvn : v ∉ seen := fun h => hv (Finset.mem_union_left _ (List.mem_toFinset.mpr h))
        have hva : v ∉ adv := fun h => hv (Finset.mem_union_right _ h)
        exact prob_badDraw_le k (v :: seen) adv (List.nodup_cons.mpr ⟨hvn, hnd⟩) fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hva
          · exact hdis w hw'
    have hch : (k + 1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => hterm v) hN.le).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      add_div, mul_div_cancel_left₀ _ hN.ne', ← add_div]
    refine div_le_div_of_nonneg_right ?_ hN.le
    exact_mod_cast (Nat.add_le_add_right hbadCard _).trans_eq (by rw [hch]; ring)

/-- States that the defined domain of `dataTbl` equals the finite set `dom`. -/
@[expose] public def DomEq (dataTbl : List B → Option CV) (dom : Finset (List B)) : Prop :=
  ∀ p, (dataTbl p).isSome ↔ p ∈ dom

omit [Fintype Salt] [Nonempty Salt] [Fintype B] in
/-- Bounds the change to `dom` and `advCVs` during a `T`-query-bounded `runAdvDef` execution. -/
public theorem runAdvDef_card_le (a : Salt) {α : Type} {T : ℕ}
    {p : ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α} (hp : p.IsQueryBounded T) :
    ∀ (d : DefSt Salt CV B L) (z : α × DefSt Salt CV B L),
      z ∈ (ProbComp.eval (runAdvDef a p d)).support →
      z.2.dom = d.dom ∧ z.2.advCVs.card ≤ d.advCVs.card + T := by
  induction hp with
  | pure x _ =>
    intro d z hz
    rw [runAdvDef_pure, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, Nat.le_add_right _ _⟩
  | liftBind q kcont _ _ ih =>
    intro d z hz
    cases q with
    | inl m =>
      change z ∈ (ProbComp.eval
        (runAdvDef a (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) kcont) d)).support at hz
      rw [runAdvDef_query_inl, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
      obtain ⟨i, _, hi⟩ := hz
      exact ih i d z hi
    | inr q =>
      change z ∈ (ProbComp.eval
        (runAdvDef a (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) kcont) d)).support at hz
      rw [runAdvDef_query_inr] at hz
      dsimp only at hz
      have hcard : (updAdv a q d.advCVs).card ≤ d.advCVs.card + 1 := by
        unfold updAdv
        rcases q with ⟨qa, qcv, blk⟩
        dsimp only
        split_ifs
        · exact Finset.card_insert_le _ _
        · exact Nat.le_succ _
      cases hq : d.advTbl q with
      | some v =>
        rw [hq] at hz
        dsimp only at hz
        obtain ⟨hd, hc⟩ := ih v { d with advCVs := updAdv a q d.advCVs } z hz
        dsimp only at hd hc
        exact ⟨hd, hc.trans (by simp only [Sum.elim_inr]; omega)⟩
      | none =>
        rw [hq] at hz
        dsimp only at hz
        rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
        obtain ⟨v, _, hv⟩ := hz
        obtain ⟨hd, hc⟩ := ih v { d with
          advTbl := Function.update d.advTbl q (some v)
          advCVs := updAdv a q d.advCVs } z hv
        dsimp only at hd hc
        exact ⟨hd, hc.trans (by simp only [Sum.elim_inr]; omega)⟩

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype CV] [Nonempty CV] [DecidableEq CV]
  [Fintype B] in
/-- Monotonicity and cardinality growth bound for `evalPrefDef`. -/
public theorem evalPrefDef_subset :
    ∀ (bs p : List B) (dom : Finset (List B)),
      dom ⊆ evalPrefDef p bs dom ∧ (evalPrefDef p bs dom).card ≤ dom.card + bs.length
  | [], _, dom => ⟨Finset.Subset.rfl, by simp [evalPrefDef]⟩
  | b :: bs, p, dom => by
    obtain ⟨hsub, hcard⟩ := evalPrefDef_subset bs (p ++ [b]) (insert (p ++ [b]) dom)
    exact ⟨(Finset.subset_insert _ _).trans hsub,
      hcard.trans (by have := Finset.card_insert_le (p ++ [b]) dom; simp; omega)⟩

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq CV] [Fintype B] in
/-- `evalMsgDef` updates `dom` by `evalPrefDef [] m.val d.dom` and preserves `advCVs`. -/
public theorem evalMsgDef_dom_adv_eq (m : MDMsg B L) (d : DefSt Salt CV B L)
    (z : CV × DefSt Salt CV B L) (hz : z ∈ (ProbComp.eval (evalMsgDef m d)).support) :
    z.2.dom = evalPrefDef [] m.val d.dom ∧ z.2.advCVs = d.advCVs := by
  unfold evalMsgDef at hz
  dsimp only at hz
  cases ho : d.outTbl m with
  | some _ =>
    rw [ho] at hz
    dsimp only at hz
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hz
    rw [(Prod.mk.inj hz).2]
    exact ⟨rfl, rfl⟩
  | none =>
    rw [ho] at hz
    dsimp only at hz
    simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff,
      ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, hv⟩ := hz
    rw [(Prod.mk.inj hv).2]
    exact ⟨rfl, rfl⟩

omit [Fintype Salt] [Nonempty Salt] [Fintype B] in
/-- Monotonicity and cardinality bounds on the final domain and adversary CV set of `defLoop`. -/
public theorem defLoop_bounds (a : Salt) {T : ℕ}
    {B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool)}
    (hB : ∀ c, (B' c).IsQueryBounded T) :
    ∀ (rem : ℕ) (st : Option (State × CV)) (d : DefSt Salt CV B L)
      (z : Finset (List B) × Finset CV),
      z ∈ (ProbComp.eval (defLoop a B' rem st d)).support →
      d.dom ⊆ z.1 ∧ z.1.card ≤ d.dom.card + rem * L ∧ z.2.card ≤ d.advCVs.card + (rem + 1) * T
  | rem, st, d, z, hz => by
    rw [defLoop_eq, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
    obtain ⟨⟨resp, d₁⟩, h1, h2⟩ := hz
    obtain ⟨hdom1, hadv1⟩ := runAdvDef_card_le a (hB (a, st)) d (resp, d₁) h1
    cases resp with
    | inr _ =>
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h2
      subst h2
      exact ⟨hdom1.symm.subset, by rw [hdom1]; exact Nat.le_add_right _ _, by nlinarith⟩
    | inl p =>
      cases rem with
      | zero =>
        simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h2
        subst h2
        exact ⟨hdom1.symm.subset, by rw [hdom1]; exact Nat.le_add_right _ _, by nlinarith⟩
      | succ rem' =>
        rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at h2
        obtain ⟨⟨y, d₂⟩, hy, h3⟩ := h2
        obtain ⟨hsubP, hcardP⟩ := evalPrefDef_subset p.1.val [] d₁.dom
        obtain ⟨hdom2, hadv2⟩ := evalMsgDef_dom_adv_eq p.1 d₁ (y, d₂) hy
        obtain ⟨hsub3, hcard3, hadv3⟩ := defLoop_bounds a hB rem' (some (p.2, y)) d₂ z h3
        refine ⟨hdom1.symm.subset.trans (hsubP.trans (hdom2 ▸ hsub3)), ?_, ?_⟩
        · have hm : p.1.val.length ≤ L := p.1.property
          have h1' : z.1.card ≤ d₁.dom.card + p.1.val.length + rem' * L := by
            rw [hdom2] at hcard3
            exact hcard3.trans (Nat.add_le_add_right hcardP _)
          rw [hdom1] at h1'
          exact h1'.trans (by rw [Nat.succ_mul]; omega)
        · rw [hadv2] at hadv3
          nlinarith

omit [Fintype Salt] [Nonempty Salt] [Fintype B] in
/-- `runAdvDef` leaves `dom` unchanged. -/
public theorem runAdvDef_dom_eq (a : Salt) {α : Type}
    (p : ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α) :
    ∀ (d : DefSt Salt CV B L) (z : α × DefSt Salt CV B L),
      z ∈ (ProbComp.eval (runAdvDef a p d)).support → z.2.dom = d.dom := by
  induction p using OracleComp.induction with
  | pure _ =>
    intro d z hz
    rw [runAdvDef_pure, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl
  | query_bind q kcont ih =>
    intro d z hz
    cases q with
    | inl m =>
      rw [runAdvDef_query_inl, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
      obtain ⟨i, _, hi⟩ := hz; exact ih i d z hi
    | inr q =>
      rw [runAdvDef_query_inr] at hz
      dsimp only at hz
      cases hq : d.advTbl q with
      | some v =>
        rw [hq] at hz; dsimp only at hz
        exact ih v { d with advCVs := updAdv a q d.advCVs } z hz
      | none =>
        rw [hq] at hz; dsimp only at hz
        rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
        obtain ⟨v, _, hv⟩ := hz
        exact ih v { d with
          advTbl := Function.update d.advTbl q (some v)
          advCVs := updAdv a q d.advCVs } z hv

omit [Fintype Salt] [Nonempty Salt] [Fintype B] in
/-- The final domain of `defLoop` contains the initial domain `d.dom`. -/
public theorem defLoop_dom_subset (a : Salt)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool)) :
    ∀ (rem : ℕ) (st : Option (State × CV)) (d : DefSt Salt CV B L)
      (z : Finset (List B) × Finset CV),
      z ∈ (ProbComp.eval (defLoop a B' rem st d)).support → d.dom ⊆ z.1
  | rem, st, d, z, hz => by
    rw [defLoop_eq] at hz
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
    obtain ⟨⟨resp, d₁⟩, h1, h2⟩ := hz
    have hdom1 := runAdvDef_dom_eq a (B' (a, st)) d (resp, d₁) h1
    cases resp with
    | inr _ =>
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h2
      subst h2; exact hdom1.symm.subset
    | inl p =>
      cases rem with
      | zero =>
        simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h2
        subst h2; exact hdom1.symm.subset
      | succ rem' =>
        rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at h2
        obtain ⟨⟨y, d₂⟩, hy, h3⟩ := h2
        have hdom2 := (evalMsgDef_dom_adv_eq p.1 d₁ (y, d₂) hy).1
        exact hdom1.symm.subset.trans ((evalPrefDef_subset p.1.val [] d₁.dom).1.trans
          (hdom2 ▸ defLoop_dom_subset a B' rem' (some (p.2, y)) d₂ z h3))

omit [Fintype Salt] [Nonempty Salt] [Fintype B] in
/-- Variant of `defLoop_eq` with an unsplit continuation binder. -/
public theorem defLoop_eq' (a : Salt)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (rem : ℕ) (st : Option (State × CV)) (d : DefSt Salt CV B L) :
    defLoop a B' rem st d =
      runAdvDef a (B' (a, st)) d >>= fun z =>
        match z.1, rem with
        | Sum.inr _, _ => pure (z.2.dom, z.2.advCVs)
        | Sum.inl _, 0 => pure (z.2.dom, z.2.advCVs)
        | Sum.inl (m, st'), rem' + 1 =>
          evalMsgDef m z.2 >>= fun w => defLoop a B' rem' (some (st', w.1)) w.2 := by
  rw [defLoop_eq]
  congr 1

end DeferredBounds

end Cslib.Crypto.AIROM.SaltedMD
