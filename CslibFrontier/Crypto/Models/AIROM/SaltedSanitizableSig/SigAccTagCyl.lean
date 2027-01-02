/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.SigAccProg
public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.SliceCyl
import Mathlib.Tactic.Positivity

/-!
# Tag-Slice Planting, Bilinear Potential, and Simulation Lifting for Signer-Accountability

Internal proof scaffolding for `SigAccTagHit.lean` (not re-exported by the umbrella module).
Defines the `(a, .tag ...)` slice embedding `tagEmbed`, oracle planting `plantTag`, bilinear
potential `tagPot`, verification invariance `run_verify_plantTag`, query-bounded simulation lift
`tagCyl_simulateState_le`, and frame leaf bound `tagCyl_frame_progHit_le`.
-/

namespace Cslib.Crypto.AIROM.SaltedSanitizableSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section TagCyl

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R : Type}
  [AddCommGroup R] [Fintype R] [DecidableEq Salt] [DecidableEq FixMsg] [DecidableEq MutMsg]
  [DecidableEq Nonce] [DecidableEq R]

/-- Domain of the `(a, .tag ...)` oracle slice. -/
public abbrev TagDom (FixMsg MutMsg Nonce : Type) := Nonce × FixMsg × MutMsg

/-- Embedding of tag-query inputs into the `(a, .tag ...)` oracle slice. -/
@[expose] public def tagEmbed (a : Salt) : TagDom FixMsg MutMsg Nonce →
    Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R
  | (x, fm, mm) => (a, .tag x fm mm)

omit [AddCommGroup R] [Fintype R] [DecidableEq Salt] [DecidableEq FixMsg] [DecidableEq MutMsg]
  [DecidableEq Nonce] [DecidableEq R] in
/-- `tagEmbed a` is injective. -/
public theorem tagEmbed_injective (a : Salt) :
    Function.Injective (tagEmbed (SanPK := SanPK) (FixMsg := FixMsg) (MutMsg := MutMsg)
      (Nonce := Nonce) (R := R) a) := by
  rintro ⟨x1, fm1, mm1⟩ ⟨x2, fm2, mm2⟩ h
  simp only [tagEmbed, Prod.mk.injEq, SanitRoQuery.tag.injEq] at h
  rcases h with ⟨_, rfl, rfl, rfl⟩
  rfl

/-- Replaces the `(a, .tag ...)` slice of `H` with `hTag`. -/
@[expose] public def plantTag (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (hTag : TagDom FixMsg MutMsg Nonce → R) :
    Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R
  | (a', .tag x fm mm) => if a' = a then hTag (x, fm, mm) else H (a', .tag x fm mm)
  | q => H q

omit [AddCommGroup R] [Fintype R] [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq Nonce]
  [DecidableEq R] in
/-- `Function.extend (tagEmbed a) hTag H` coincides pointwise with `plantTag a H hTag`. -/
public theorem extend_eq_plantTag (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (hTag : TagDom FixMsg MutMsg Nonce → R) :
    Function.extend (tagEmbed a) hTag H = plantTag a H hTag := by
  funext ⟨a', q'⟩
  cases q' with
  | tag x fm mm =>
    by_cases ha : a' = a
    · rw [ha]
      simpa [tagEmbed, plantTag] using
        (tagEmbed_injective (SanPK := SanPK) (R := R) a).extend_apply hTag H (x, fm, mm)
    · have hnot : ¬ ∃ u0, tagEmbed (SanPK := SanPK) (R := R) a u0 = (a', .tag x fm mm) := by
        rintro ⟨_, h⟩
        exact ha (congrArg Prod.fst h).symm
      simp [plantTag, ha, Function.extend_apply' _ _ _ hnot]
  | cham u =>
    have hnot : ¬ ∃ u0 : TagDom FixMsg MutMsg Nonce,
        tagEmbed (SanPK := SanPK) (R := R) a u0 = (a', .cham u) := fun ⟨_, h0⟩ => by cases h0
    simp [plantTag, Function.extend_apply' _ _ _ hnot]
  | sig pkSan fm tc h =>
    have hnot : ¬ ∃ u0 : TagDom FixMsg MutMsg Nonce,
        tagEmbed (SanPK := SanPK) (R := R) a u0 = (a', .sig pkSan fm tc h) :=
      fun ⟨_, h0⟩ => by cases h0
    simp [plantTag, Function.extend_apply' _ _ _ hnot]
  | com x =>
    have hnot : ¬ ∃ u0 : TagDom FixMsg MutMsg Nonce,
        tagEmbed (SanPK := SanPK) (R := R) a u0 = (a', .com x) := fun ⟨_, h0⟩ => by cases h0
    simp [plantTag, Function.extend_apply' _ _ _ hnot]

/-- Invariant asserting no observed `.tag` coordinate hits any sanitizing tag in `sanTags`. -/
@[expose] public def TagNoHit (seenTags : List (TagDom FixMsg MutMsg Nonce))
    (h0 : TagDom FixMsg MutMsg Nonce → R) (sanTags : List R) : Prop :=
  ∀ u ∈ seenTags, h0 u ∉ sanTags

/-- Invariant asserting every programmed `.cham` entry carries a tag in `sanTags`. -/
@[expose] public def ProgTagInv (pst : SigAccProgState FixMsg MutMsg R) (sanTags : List R) : Prop :=
  ∀ u v, lookupProg u pst.prog = some v → u.tag ∈ sanTags

/-- Bilinear potential tracking remaining tag-collision budget
`(s + tRem + 1) * (k + rRem) - s * k`. -/
@[expose] public def tagPot (tRem rRem s k : ℕ) : ℕ :=
  (s + tRem + 1) * (k + rRem) - s * k

/-- Potential step when revealing one fresh `.tag` coordinate. -/
private theorem tagPot_fresh_tag (tRem rRem s k : ℕ) :
    k + tagPot tRem rRem (s + 1) k = tagPot (tRem + 1) rRem s k := by
  unfold tagPot
  have h1 : (s + 1) * k ≤ (s + 1 + tRem + 1) * (k + rRem) :=
    Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
  have h0 : s * k ≤ (s + (tRem + 1) + 1) * (k + rRem) :=
    Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
  zify [h1, h0]
  ring

/-- Potential step when sampling one fresh sanitizing tag. -/
public theorem tagPot_fresh_sanit (tRem rRem s k : ℕ) :
    s + tagPot tRem rRem s (k + 1) = tagPot tRem (rRem + 1) s k := by
  unfold tagPot
  have h1 : s * (k + 1) ≤ (s + tRem + 1) * (k + 1 + rRem) :=
    Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
  have h0 : s * k ≤ (s + tRem + 1) * (k + (rRem + 1)) :=
    Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
  zify [h1, h0]
  ring

/-- Monotonicity of `tagPot` in `tRem` and `rRem`. -/
public theorem tagPot_mono {t1 t2 r1 r2 s k : ℕ} (ht : t1 ≤ t2) (hr : r1 ≤ r2) :
    tagPot t1 r1 s k ≤ tagPot t2 r2 s k :=
  Nat.sub_le_sub_right (Nat.mul_le_mul (by omega) (by omega)) _

/-- Lower bound `1 <= tagPot` whenever at least one sanitizing tag exists (`1 <= k`). -/
private theorem one_le_tagPot_of_pos {tRem rRem s k : ℕ} (hk : 1 ≤ k) :
    1 ≤ tagPot tRem rRem s k := by
  unfold tagPot
  have h1 : (s + 1) * k ≤ (s + tRem + 1) * (k + rRem) :=
    Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
  have h2 : (s + 1) * k = s * k + k := by ring
  omega

omit [AddCommGroup R] [DecidableEq Salt] [DecidableEq FixMsg] [DecidableEq MutMsg]
  [DecidableEq Nonce] in
/-- List-membership indicator sum bound over `R`. -/
public theorem sum_ite_mem_list_div_le [Nonempty R] (l : List R) {c : ℝ} (hc : 0 ≤ c) :
    ∑ y : R, (if y ∈ l then (1 : ℝ) else c / (Fintype.card R : ℝ)) ≤ (l.length : ℝ) + c := by
  have hcard : ((Finset.univ.filter fun y : R => y ∈ l).card : ℝ) ≤ (l.length : ℝ) := by
    exact_mod_cast (Finset.card_le_card (s := Finset.univ.filter fun y : R => y ∈ l)
      (t := l.toFinset) fun y hy => List.mem_toFinset.mpr (Finset.mem_filter.mp hy).2).trans
      (List.toFinset_card_le _)
  calc ∑ y : R, (if y ∈ l then (1 : ℝ) else c / (Fintype.card R : ℝ))
      ≤ ∑ y : R, ((if y ∈ l then (1 : ℝ) else 0) + c / (Fintype.card R : ℝ)) :=
        Finset.sum_le_sum fun _ _ => by
          split_ifs <;> linarith [div_nonneg hc (Nat.cast_nonneg (α := ℝ) (Fintype.card R))]
    _ = ((Finset.univ.filter fun y : R => y ∈ l).card : ℝ) +
          (Fintype.card R : ℝ) * (c / (Fintype.card R : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ = ((Finset.univ.filter fun y : R => y ∈ l).card : ℝ) + c := by
        rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    _ ≤ (l.length : ℝ) + c := by linarith

omit [Fintype R] [DecidableEq Nonce] in
/-- `saltedSanitVerifyOracle` makes no `.tag` queries, so it ignores `plantTag`. -/
public theorem run_verify_plantTag
    (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (hTag : TagDom FixMsg MutMsg Nonce → R) (m : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R)
    (pst : SigAccProgState FixMsg MutMsg R) :
    ((ProbOracleComp.simulateState (sigAccProgHandler a)
        (saltedSanitVerifyOracle fwdSig fwdSan pkSig pkSan a m sig)).run pst).run
        (fun q => pure (plantTag a H hTag q)) =
      ((ProbOracleComp.simulateState (sigAccProgHandler a)
        (saltedSanitVerifyOracle fwdSig fwdSan pkSig pkSan a m sig)).run pst).run
        (fun q => pure (H q)) := by
  simp only [saltedSanitVerifyOracle, simulateState_bind, simulateState_query, simulateState_pure,
    StateT.run_bind, StateT.run_pure]
  have h1 : ((sigAccProgHandler a (a, .cham (sigChamInput m sig))).run pst).run
      (fun q => pure (plantTag a H hTag q)) =
      ((sigAccProgHandler a (a, .cham (sigChamInput m sig))).run pst).run
        (fun q => pure (H q)) := by
    cases hlu : lookupProg (sigChamInput m sig) pst.prog <;>
      simp [StateT.run, sigAccProgHandler, hlu, run_query, run_pure, plantTag]
  have h2 (d : R) (s : SigAccProgState FixMsg MutMsg R) :
      ((sigAccProgHandler a (a, .sig pkSan m.fixed sig.tagCom d)).run s).run
        (fun q => pure (plantTag a H hTag q)) =
      ((sigAccProgHandler a (a, .sig pkSan m.fixed sig.tagCom d)).run s).run
        (fun q => pure (H q)) := by
    simp [StateT.run, sigAccProgHandler, run_query, plantTag]
  simp only [run_bind, h1, h2, run_pure]

private theorem tagCyl_fresh_tag_step [Fintype FixMsg] [Fintype MutMsg] [Fintype Nonce]
    {seenTags : List (TagDom FixMsg MutMsg Nonce)} {u : TagDom FixMsg MutMsg Nonce}
    (hu : u ∉ seenTags) (h0 : TagDom FixMsg MutMsg Nonce → R) (sanTags : List R)
    (n tRest rRem : ℕ)
    (F : R → (TagDom FixMsg MutMsg Nonce → R) → ℝ)
    (hF1 : ∀ y h, F y h ≤ 1)
    (hIH : ∀ y, y ∉ sanTags →
      sliceCyl (u :: seenTags) (Function.update h0 u y) (F y) ≤
        ((tagPot (n + tRest) rRem (seenTags.length + 1) sanTags.length : ℕ) : ℝ) /
          (Fintype.card R : ℝ) * sliceCyl (u :: seenTags) (Function.update h0 u y) (fun _ => 1)) :
    sliceCyl seenTags h0 (fun h => F (h u) h) ≤
      ((tagPot (n + 1 + tRest) rRem seenTags.length sanTags.length : ℕ) : ℝ) /
        (Fintype.card R : ℝ) * sliceCyl seenTags h0 (fun _ => 1) := by
  rw [sliceCyl_split_fresh hu h0 F]
  let pot1 : ℝ := ((tagPot (n + tRest) rRem (seenTags.length + 1) sanTags.length : ℕ) : ℝ)
  have hstep (y : R) :
      sliceCyl (u :: seenTags) (Function.update h0 u y) (F y) ≤
        (if y ∈ sanTags then (1 : ℝ) else pot1 / (Fintype.card R : ℝ)) *
          ((Fintype.card R : ℝ)⁻¹ * sliceCyl seenTags h0 (fun _ => 1)) := by
    rw [← sliceCyl_coord_uniform hu h0 y]
    by_cases hy : y ∈ sanTags
    · simp only [hy, ↓reduceIte, one_mul]
      exact sliceCyl_le_one _ _ (hF1 y)
    · simp only [hy, ↓reduceIte, pot1]
      exact hIH y hy
  refine (Finset.sum_le_sum fun y _ => hstep y).trans ?_
  rw [← Finset.sum_mul]
  have hsum := sum_ite_mem_list_div_le sanTags (by positivity : (0 : ℝ) ≤ pot1)
  refine (mul_le_mul_of_nonneg_right hsum
    (mul_nonneg (by positivity) (sliceCyl_nonneg _ _ fun _ => zero_le_one))).trans_eq ?_
  have hpot : (sanTags.length : ℝ) + pot1 =
      ((tagPot (n + 1 + tRest) rRem seenTags.length sanTags.length : ℕ) : ℝ) := by
    have hnat := tagPot_fresh_tag (n + tRest) rRem seenTags.length sanTags.length
    rw [show n + tRest + 1 = n + 1 + tRest by omega] at hnat
    dsimp only [pot1]
    exact_mod_cast hnat
  rw [hpot, div_eq_mul_inv]
  ring

omit [AddCommGroup R] [Fintype R] [DecidableEq Nonce] in
private theorem run_sigAccProgHandler_nonTag (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (pst : SigAccProgState FixMsg MutMsg R) (a' : Salt)
    (q' : SanitRoQuery SanPK FixMsg MutMsg Nonce R)
    (hnt : ∀ x fm mm, (a', q') ≠ (a, .tag x fm mm)) :
    ∃ v pst1, pst1.prog = pst.prog ∧
      ∀ h : TagDom FixMsg MutMsg Nonce → R,
        ((sigAccProgHandler a (a', q')).run pst).run (fun q => pure (plantTag a H h q)) =
          pure (v, pst1) := by
  cases q' with
  | tag x fm mm =>
    have ha : a' ≠ a := fun h => hnt x fm mm (congrArg (·, SanitRoQuery.tag x fm mm) h)
    exact ⟨H (a', .tag x fm mm), pst, rfl, fun _ => by
      simp [StateT.run, sigAccProgHandler, run_query, plantTag, ha]⟩
  | cham u =>
    by_cases ha : a' = a
    · subst a'
      cases hlu : lookupProg u pst.prog with
      | some w => exact ⟨w, pst, rfl, fun _ => by
          simp [StateT.run, sigAccProgHandler, hlu, run_pure]⟩
      | none => exact ⟨H (a, .cham u), ⟨if u ∈ pst.seen then pst.seen else u :: pst.seen, pst.prog⟩,
          rfl, fun _ => by simp [StateT.run, sigAccProgHandler, hlu, run_query, plantTag]⟩
    · exact ⟨H (a', .cham u), pst, rfl, fun _ => by
        simp [StateT.run, sigAccProgHandler, ha, run_query, plantTag]⟩
  | sig pkSan fm tc h => exact ⟨H (a', .sig pkSan fm tc h), pst, rfl, fun _ => by
      simp [StateT.run, sigAccProgHandler, run_query, plantTag]⟩
  | com x => exact ⟨H (a', .com x), pst, rfl, fun _ => by
      simp [StateT.run, sigAccProgHandler, run_query, plantTag]⟩

/-- Query-bounded cylinder simulation lift for the `(a, .tag ...)` slice using the bilinear
potential `tagPot`. -/
public theorem tagCyl_simulateState_le [Fintype FixMsg] [Fintype MutMsg] [Fintype Nonce] (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) {α : Type}
    {p : ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) α}
    {n : ℕ} (hp : p.IsQueryBounded n) (tRest rRem : ℕ) (sanTags : List R)
    (k : α × SigAccProgState FixMsg MutMsg R → (TagDom FixMsg MutMsg Nonce → R) → ProbComp Bool) :
    ∀ (pst : SigAccProgState FixMsg MutMsg R) (seenTags : List (TagDom FixMsg MutMsg Nonce))
      (h0 : TagDom FixMsg MutMsg Nonce → R),
      TagNoHit seenTags h0 sanTags →
      (∀ (v : α) (pst' : SigAccProgState FixMsg MutMsg R)
          (seen' : List (TagDom FixMsg MutMsg Nonce)) (h0' : TagDom FixMsg MutMsg Nonce → R),
        pst'.prog = pst.prog → TagNoHit seen' h0' sanTags →
        sliceCyl seen' h0' (fun h => Pr[k (v, pst') h]) ≤
          ((tagPot tRest rRem seen'.length sanTags.length : ℕ) : ℝ) / (Fintype.card R : ℝ) *
            sliceCyl seen' h0' (fun _ => 1)) →
      sliceCyl seenTags h0 (fun h => Pr[(ProbOracleComp.run ((ProbOracleComp.simulateState
          (sigAccProgHandler a) p).run pst) fun q => pure (plantTag a H h q)) >>=
          fun x => k x h]) ≤
        ((tagPot (n + tRest) rRem seenTags.length sanTags.length : ℕ) : ℝ) /
          (Fintype.card R : ℝ) * sliceCyl seenTags h0 (fun _ => 1) := by
  induction hp with
  | pure v n =>
    intro pst seenTags h0 hnh hbase
    simpa [simulateState_pure, StateT.run_pure, run_pure] using (hbase v pst seenTags h0 rfl
      hnh).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (by exact_mod_cast tagPot_mono (Nat.le_add_left tRest n) le_rfl) (Nat.cast_nonneg _))
        (sliceCyl_nonneg _ _ fun _ => zero_le_one))
  | liftBind q cont n _ ih =>
    intro pst seenTags h0 hnh hbase
    rcases q with d | ⟨a', q'⟩
    · change sliceCyl seenTags h0 (fun h => Pr[(ProbOracleComp.run ((ProbOracleComp.simulateState
          (sigAccProgHandler a) (ProbOracleComp.sample (ProbComp.unifFin d) >>= cont)).run pst)
          fun q => pure (plantTag a H h q)) >>= fun x => k x h]) ≤ _
      simp_rw [prob_run_simulateState_sample, Sum.elim_inl, add_zero]
      simpa only [Finset.sum_const_zero, mul_zero, sliceCyl_zero, zero_add] using
        sliceCyl_unifFin_avg_le seenTags h0
          (fun c h => Pr[(ProbOracleComp.run ((ProbOracleComp.simulateState (sigAccProgHandler a)
            (cont c)).run pst) fun q => pure (plantTag a H h q)) >>= fun x => k x h])
          (fun _ _ => 0) fun c => (ih c pst seenTags h0 hnh hbase).trans_eq (by
            rw [sliceCyl_zero, zero_add])
    · change sliceCyl seenTags h0 (fun h => Pr[(ProbOracleComp.run ((ProbOracleComp.simulateState
          (sigAccProgHandler a) (ProbOracleComp.query (a', q') >>= cont)).run pst)
          fun q => pure (plantTag a H h q)) >>= fun x => k x h]) ≤ _
      simp only [simulateState_bind, simulateState_query, StateT.run_bind, run_bind, bind_assoc,
        Sum.elim_inr]
      have hmono (v : R) (pst1 : SigAccProgState FixMsg MutMsg R) (hp1 : pst1.prog = pst.prog) :
          sliceCyl seenTags h0 (fun h => Pr[(ProbOracleComp.run ((ProbOracleComp.simulateState
            (sigAccProgHandler a) (cont v)).run pst1) fun q => pure (plantTag a H h q)) >>=
            fun x => k x h]) ≤ ((tagPot (n + 1 + tRest) rRem seenTags.length sanTags.length : ℕ) :
              ℝ) / (Fintype.card R : ℝ) * sliceCyl seenTags h0 (fun _ => 1) :=
        (ih v pst1 seenTags h0 hnh fun w pst' s' h0' hpeq => hbase w pst' s' h0'
          (hpeq.trans hp1)).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (by exact_mod_cast tagPot_mono (by omega) le_rfl) (Nat.cast_nonneg _))
            (sliceCyl_nonneg _ _ fun _ => zero_le_one))
      by_cases htag : ∃ x fm mm, (a', q') = (a, .tag x fm mm)
      · rcases htag with ⟨x, fm, mm, heq⟩
        cases heq
        simp_rw [show ∀ h, ((sigAccProgHandler a (a, .tag x fm mm)).run pst).run
            (fun q => pure (plantTag a H h q)) = pure (h (x, fm, mm), pst) from
          fun _ => by simp [StateT.run, sigAccProgHandler, run_query, plantTag], pure_bind]
        by_cases hu : (x, fm, mm) ∈ seenTags
        · rw [sliceCyl_congr seenTags h0 fun h hc => by rw [hc _ hu]]
          exact hmono (h0 (x, fm, mm)) pst rfl
        · refine tagCyl_fresh_tag_step hu h0 sanTags n tRest rRem
            (fun y h => Pr[(ProbOracleComp.run ((ProbOracleComp.simulateState
              (sigAccProgHandler a) (cont y)).run pst) fun q => pure (plantTag a H h q)) >>=
              fun x => k x h])
            (fun _ _ => Probability.PMF.toReal_apply_le_one _ _) fun y hy =>
            ih y pst ((x, fm, mm) :: seenTags) (Function.update h0 (x, fm, mm) y) (fun w hw =>
              (List.mem_cons.mp hw).elim (fun h => by simpa [h] using hy) fun hws =>
                (Function.update_of_ne (fun (h : w = (x, fm, mm)) => hu (h ▸ hws)) y h0).symm ▸
                  hnh w hws) hbase
      · rcases run_sigAccProgHandler_nonTag a H pst a' q' (fun x fm mm h => htag ⟨x, fm, mm, h⟩)
          with ⟨v, pst1, hp1, hr⟩
        simp_rw [hr, pure_bind]
        exact hmono v pst1 hp1

omit [Fintype R] [DecidableEq Nonce] in
private theorem eval_frame_progHit_le_ind
    (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (sanLog : List (SanitMsg FixMsg MutMsg)) (pst' : SigAccProgState FixMsg MutMsg R)
    (pkSig : SigPK) (m : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R)
    (p : SanitProof MutMsg Nonce R) (hTag : TagDom FixMsg MutMsg Nonce → R) :
    Pr[((do
      let ((h1, ver), pst1) ← (ProbOracleComp.simulateState (sigAccProgHandler a)
        (saltedSanitVerifyOracle fwdSig fwdSan pkSig pkSan a m sig)).run pst'
      let (verdict, _) ← (ProbOracleComp.simulateState (sigAccProgHandler a)
        (saltedSanitJudgeGivenVerOracle fwdSan pkSan a m sig h1 ver (some p))).run pst1
      return decide (m ∉ sanLog ∧ verdict = AccountabilityVerdict.sanitizer ∧
        (lookupProg ⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩ pst'.prog).isSome)).run
          fun q => pure (plantTag a H hTag q))] ≤
      if hTag (p.nonce, m.fixed, p.origMutable) = p.origTag then (1 : ℝ) else 0 := by
  by_cases hhit : hTag (p.nonce, m.fixed, p.origMutable) = p.origTag
  · rw [ite_eq_left hhit]
    exact Probability.PMF.toReal_apply_le_one _ _
  · rw [ite_eq_right hhit]
    refine le_of_eq ?_
    rw [run_bind, ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum]
    refine (tsum_congr fun ⟨⟨h1, ver⟩, pst1⟩ => mul_eq_zero_of_right _ ?_).trans tsum_zero
    let u0 : ChamInput FixMsg MutMsg R := ⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩
    have hqCom (s : SigAccProgState FixMsg MutMsg R) :
        ((sigAccProgHandler a (a, .com p.nonce)).run s).run
          (fun q => pure (plantTag a H hTag q)) = pure (H (a, .com p.nonce), s) := by
      simp [StateT.run, sigAccProgHandler, run_query, plantTag]
    have hqTag (mm : MutMsg) (s : SigAccProgState FixMsg MutMsg R) :
        ((sigAccProgHandler a (a, .tag p.nonce m.fixed mm)).run s).run
          (fun q => pure (plantTag a H hTag q)) = pure (hTag (p.nonce, m.fixed, mm), s) := by
      simp [StateT.run, sigAccProgHandler, run_query, plantTag]
    rcases run_sigAccProgHandler_nonTag a H pst1 a (.cham u0) (by simp) with ⟨c, s1, _, hcham⟩
    simp only [saltedSanitJudgeGivenVerOracle, simulateState_bind, simulateState_query,
      StateT.run_bind, run_bind, bind_assoc]
    dsimp only [u0] at hcham
    rw [hcham hTag, pure_bind]
    simp only [hqCom, hqTag, pure_bind]
    simp [hhit, simulateState_pure, StateT.run_pure, run_pure]

/-- Leaf bound for the `.frame` branch of `sigAccProgModeLoop .progHit`: framing a proof whose
`u0` was programmed requires `hTag (p.nonce, m.fixed, p.origMutable) = p.origTag` in `sanTags`. -/
public theorem tagCyl_frame_progHit_le [Fintype FixMsg] [Fintype MutMsg] [Fintype Nonce]
    (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (sanLog : List (SanitMsg FixMsg MutMsg)) (sanTags : List R)
    (pst' : SigAccProgState FixMsg MutMsg R) (hpinv : ProgTagInv pst' sanTags)
    (seenTags : List (TagDom FixMsg MutMsg Nonce)) (h0 : TagDom FixMsg MutMsg Nonce → R)
    (hnh : TagNoHit seenTags h0 sanTags) (tRem rRem : ℕ)
    (pkSig : SigPK) (m : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R)
    (proof : Option (SanitProof MutMsg Nonce R)) :
    sliceCyl seenTags h0 (fun hTag => Pr[((do
      let ((h1, ver), pst1) ← (ProbOracleComp.simulateState (sigAccProgHandler a)
        (saltedSanitVerifyOracle fwdSig fwdSan pkSig pkSan a m sig)).run pst'
      let (verdict, _) ← (ProbOracleComp.simulateState (sigAccProgHandler a)
        (saltedSanitJudgeGivenVerOracle fwdSan pkSan a m sig h1 ver proof)).run pst1
      match proof with
      | none => return false
      | some p =>
        return decide (m ∉ sanLog ∧ verdict = AccountabilityVerdict.sanitizer ∧
          (lookupProg ⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩ pst'.prog).isSome)).run
        fun q => pure (plantTag a H hTag q))]) ≤
      ((tagPot tRem rRem seenTags.length sanTags.length : ℕ) : ℝ) / (Fintype.card R : ℝ) *
        sliceCyl seenTags h0 (fun _ => 1) := by
  have hnn : 0 ≤ ((tagPot tRem rRem seenTags.length sanTags.length : ℕ) : ℝ) /
      (Fintype.card R : ℝ) * sliceCyl seenTags h0 (fun _ => 1) :=
    mul_nonneg (by positivity) (sliceCyl_nonneg _ _ fun _ => zero_le_one)
  cases proof with
  | none =>
    have hz : ∀ hTag, Pr[((do
        let ((h1, ver), pst1) ← (ProbOracleComp.simulateState (sigAccProgHandler a)
          (saltedSanitVerifyOracle fwdSig fwdSan pkSig pkSan a m sig)).run pst'
        let (_, _) ← (ProbOracleComp.simulateState (sigAccProgHandler a)
          (saltedSanitJudgeGivenVerOracle fwdSan pkSan a m sig h1 ver none)).run pst1
        return false).run fun q => pure (plantTag a H hTag q))] = 0 := fun _ => by
      simp [run_bind, ProbComp.eval_bind]
    simpa [sliceCyl_zero, hz] using hnn
  | some p =>
    let u0 : ChamInput FixMsg MutMsg R := ⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩
    cases hlu : lookupProg u0 pst'.prog with
    | none =>
      have hz : ∀ hTag, Pr[((do
          let ((h1, ver), pst1) ← (ProbOracleComp.simulateState (sigAccProgHandler a)
            (saltedSanitVerifyOracle fwdSig fwdSan pkSig pkSan a m sig)).run pst'
          let (verdict, _) ← (ProbOracleComp.simulateState (sigAccProgHandler a)
            (saltedSanitJudgeGivenVerOracle fwdSan pkSan a m sig h1 ver (some p))).run pst1
          return decide (m ∉ sanLog ∧ verdict = AccountabilityVerdict.sanitizer ∧
            (lookupProg ⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩ pst'.prog).isSome)).run
              fun q => pure (plantTag a H hTag q))] = 0 := fun hTag => by
        have hlu' : lookupProg ⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩ pst'.prog = none :=
          hlu
        simp [hlu', run_bind, ProbComp.eval_bind]
      rw [sliceCyl_congr seenTags h0 fun hTag _ => hz hTag, sliceCyl_zero]
      exact hnn
    | some w =>
      have hmemSan : p.origTag ∈ sanTags := hpinv u0 w hlu
      let ut : TagDom FixMsg MutMsg Nonce := (p.nonce, m.fixed, p.origMutable)
      refine (sliceCyl_le_of_forall seenTags h0 fun hTag _ =>
        eval_frame_progHit_le_ind fwdSig fwdSan pkSan a H sanLog pst' pkSig m sig p hTag).trans ?_
      by_cases hut : ut ∈ seenTags
      · have hne : h0 ut ≠ p.origTag := fun heq => hnh ut hut (heq ▸ hmemSan)
        have hz : sliceCyl seenTags h0 (fun hTag => if hTag ut = p.origTag then (1 : ℝ) else 0) =
            0 := (sliceCyl_congr seenTags h0 fun hTag hc => by
          simp [hc ut hut, hne]).trans (sliceCyl_zero seenTags h0)
        rwa [hz]
      · rw [sliceCyl_split_fresh hut h0 (fun y _ => if y = p.origTag then (1 : ℝ) else 0),
          Finset.sum_eq_single p.origTag]
        · simp only [↓reduceIte, sliceCyl_coord_uniform hut h0 p.origTag, ← one_div]
          have h1 := one_le_tagPot_of_pos (tRem := tRem) (rRem := rRem) (s := seenTags.length)
            (List.length_pos_of_mem hmemSan)
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast h1)
            (Nat.cast_nonneg _)) (sliceCyl_nonneg _ _ fun _ => zero_le_one)
        · exact fun y _ hne => by simp [hne, sliceCyl_zero]
        · exact fun hm => absurd (Finset.mem_univ _) hm

end TagCyl

end Cslib.Crypto.AIROM.SaltedSanitizableSig
