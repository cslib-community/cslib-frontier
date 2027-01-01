/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSponge.Defs
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Sponge Preimage Resistance in the `BF-ROM` and `AI-ROM`

This module proves concrete `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` random-target preimage bounds
for the salted ideal-transformation sponge construction over rate `R`, capacity `C`, and public
salt `Salt`, with `k + 1` squeezing output blocks.

## Main results

* `Cslib.Crypto.AIROM.SaltedSponge.bfrom_saltedSpongePreimage_le`: unconditional concrete
  `(P, T)`-`BF-ROM` bound `P / (|Salt| * |R|) + (T + L) / |R|` (holding even for trivial `C`).
* `Cslib.Crypto.AIROM.SaltedSponge.airom_saltedSpongePreimage_le`: concrete `(S, T)`-`AI-ROM`
  presampling lift for arbitrary `slack : Real` and `1 <= P`.
* `Cslib.Crypto.AIROM.SaltedSponge.airom_saltedSpongePreimage_le_two`: specialization in the
  regime `(S + slack) * (T + (L + k)) <= P`, valid for arbitrary `slack : Real` and at
  `T = L = k = P = 0`.
* `Cslib.Crypto.AIROM.SaltedSponge.negligible_airom_saltedSpongePreimage`: asymptotic
  `Negligible` corollary with eventual hypotheses including
  `S lam * 2 ^ lam <= |Salt lam| * |R lam|`.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedSponge

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.Sponge
open scoped NNReal ENNReal Probability

section BFROM

variable {Salt R C M : Type}
  [Fintype Salt] [DecidableEq Salt]
  [AddGroup R] [Fintype R] [DecidableEq R]
  [Fintype C] [DecidableEq C]

/-- No salt-`a` point of cylinder `J` outputs rate `y0`. -/
private def NoHitRate (a : Salt) (y0 : R) (J : Finset (Salt × (R × C)))
    (z : Salt × (R × C) → R × C) : Prop :=
  ∀ u ∈ J, u.1 = a → (z u).1 ≠ y0

omit [Fintype Salt] [AddGroup R] [Fintype R] [Fintype C] in
private theorem noHitRate_insert {a : Salt} {y0 : R} {J : Finset (Salt × (R × C))}
    {z : Salt × (R × C) → R × C} (hz : NoHitRate a y0 J z) {q : Salt × (R × C)} (hqJ : q ∉ J)
    {rc : R × C} (hr : rc.1 ≠ y0) :
    NoHitRate a y0 (insert q J) (Function.update z q rc) := by
  have hne {w} (hw : w ∈ J) : w ≠ q := fun h => hqJ (h ▸ hw)
  intro u hu hua
  rcases Finset.mem_insert.mp hu with rfl | hu'
  · simpa using hr
  · simpa [Function.update_of_ne (hne hu')] using hz u hu' hua

private theorem cylinderAcc_query_noHitRate_le [Nonempty C] {P : ℕ}
    (O : BitFixingOracle (Salt × (R × C)) (R × C) P) {a : Salt} {y0 : R} {m : ℕ}
    {J : Finset (Salt × (R × C))} (hJI : Disjoint J O.fixed) {z : Salt × (R × C) → R × C}
    (hz : NoHitRate a y0 J z) {q : Salt × (R × C)} (hqI : q ∉ O.fixed)
    (f : R × C → ProbOracleComp (fun _ : Salt × (R × C) => R × C) Bool)
    (ih : ∀ rc, ∀ J' : Finset (Salt × (R × C)), Disjoint J' O.fixed →
      ∀ z', NoHitRate a y0 J' z' →
      J ⊆ J' → q ∈ J' → z' q = rc → (∀ u ∈ J, z' u = z u) →
      cylinderAcc O.toPMF J' z' (f rc) ≤
        ((m : ℝ) / (Fintype.card R : ℝ)) / (Fintype.card (R × C) : ℝ) ^ J'.card) :
    cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr q) >>= f) ≤
      (((m + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) / (Fintype.card (R × C) : ℝ) ^ J.card := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hC_pos : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos (α := C)
  have hRC_eq : (Fintype.card (R × C) : ℝ) = (Fintype.card R : ℝ) * (Fintype.card C : ℝ) := by
    simp
  have hRC_pos : (0 : ℝ) < Fintype.card (R × C) := by positivity
  by_cases hqJ : q ∈ J
  · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
    exact (ih (z q) J hJI z hz Finset.Subset.rfl hqJ rfl fun _ _ => rfl).trans
      (div_le_div_of_nonneg_right (by
        gcongr
        exact_mod_cast Nat.le_succ m) (by positivity))
  have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
  have hcard : (insert q J).card = J.card + 1 := Finset.card_insert_of_notMem hqJ
  set Bad : Finset (R × C) := {y0} ×ˢ Finset.univ
  have hBad_card : (Bad.card : ℝ) = (Fintype.card C : ℝ) := by simp [Bad]
  rw [cylinderAcc_split_coord O.toPMF z hqJ]
  have hterm (rc : R × C) :
      cylinderAcc O.toPMF (insert q J) (Function.update z q rc) (f rc) ≤
        (if rc ∈ Bad then 1 / (Fintype.card (R × C) : ℝ) ^ (J.card + 1) else 0) +
          ((m : ℝ) / (Fintype.card R : ℝ)) / (Fintype.card (R × C) : ℝ) ^ (J.card + 1) := by
    by_cases hrc : rc ∈ Bad
    · have h := cylinderAcc_le_cylinder O.toPMF (insert q J) (Function.update z q rc) (f rc)
      rw [O.toPMF_cylinder_toReal hJI', hcard] at h
      exact (ite_eq_left hrc).symm ▸ le_add_of_le_of_nonneg h (by positivity)
    · rw [ite_eq_right hrc, zero_add]
      have hr : rc.1 ≠ y0 := fun h => hrc (Finset.mem_product.mpr
        ⟨Finset.mem_singleton.mpr h, Finset.mem_univ _⟩)
      have h := ih rc (insert q J) hJI' _ (noHitRate_insert hz hqJ hr)
        (Finset.subset_insert _ _) (Finset.mem_insert_self _ _) (Function.update_self _ _ _)
        fun u hu => Function.update_of_ne (ne_of_mem_of_not_mem hu hqJ) _ _
      rwa [hcard] at h
  refine (Finset.sum_le_sum fun rc _ => hterm rc).trans ?_
  rw [Finset.sum_add_distrib, Fintype.sum_ite_mem_const, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_zero, add_zero, hBad_card, pow_succ (Fintype.card (R × C) : ℝ) J.card,
    hRC_eq]
  have hpow_ne : ((Fintype.card R : ℝ) * (Fintype.card C : ℝ)) ^ J.card ≠ 0 := by positivity
  field_simp [hR_pos.ne', hC_pos.ne', hpow_ne]
  exact le_of_eq (by push_cast; ring)

private theorem cylinderAcc_absorbFromM_noHitRate_le [Nonempty C] {P : ℕ}
    (O : BitFixingOracle (Salt × (R × C)) (R × C) P) (a : Salt) (y0 : R)
    (hfy : ∀ x ∈ O.fixed, x.1 = a → (O.vals x).1 ≠ y0) :
    ∀ (ms : List R) (st : R × C) (J : Finset (Salt × (R × C))),
      Disjoint J O.fixed → ∀ (z : Salt × (R × C) → R × C), NoHitRate a y0 J z →
      (ms = [] → st.1 ≠ y0) →
      cylinderAcc O.toPMF J z
        (absorbFromM a st ms >>= fun st' => pure (decide (st'.1 = y0))) ≤
        ((ms.length : ℝ) / (Fintype.card R : ℝ)) / (Fintype.card (R × C) : ℝ) ^ J.card
  | [], st, J, _, z, _, hne => by
    rw [absorbFromM, pure_bind, decide_eq_false (hne rfl), cylinderAcc_pure_false]
    simp
  | blk :: rest, st, J, hJI, z, hz, _ => by
    have heq : (absorbFromM a st (blk :: rest) >>= fun st' => pure (decide (st'.1 = y0))) =
        OracleComp.query (Sum.inr (a, (st.1 + blk, st.2))) >>=
          fun st1 => absorbFromM a st1 rest >>= fun st' => pure (decide (st'.1 = y0)) := by
      simp [absorbFromM, ProbOracleComp.query]
    rw [heq, List.length_cons]
    by_cases hqI : (a, (st.1 + blk, st.2)) ∈ O.fixed
    · have hs := fun H hH => (O.mem_support_toPMF_iff H).mp hH
      rw [cylinderAcc_query_inr_fixed O.toPMF J z hs hqI]
      refine (cylinderAcc_absorbFromM_noHitRate_le O a y0 hfy rest _ J hJI z hz
        (fun _ => hfy _ hqI rfl)).trans ?_
      gcongr
      exact_mod_cast Nat.le_succ rest.length
    · refine cylinderAcc_query_noHitRate_le O hJI hz hqI _
        fun st1 J1 hJ1 z1 hz1 _ h1m h1z _ => ?_
      refine cylinderAcc_absorbFromM_noHitRate_le O a y0 hfy rest st1 J1 hJ1 z1 hz1
        fun _ => ?_
      have := hz1 _ h1m rfl
      rwa [h1z] at this

private theorem cylinderAcc_spongePreimageCheck_le [Nonempty C] {P : ℕ}
    (O : BitFixingOracle (Salt × (R × C)) (R × C) P)
    {pad : M → List R} {L k : ℕ}
    (hpad_ne : ∀ m, pad m ≠ []) (hpad_len : ∀ m, (pad m).length ≤ L)
    (a : Salt) (c0 : C) (y : Fin (k + 1) → R)
    (hy0 : y 0 ∉ (O.fixed.filter fun x => x.1 = a).image fun x => (O.vals x).1)
    {p : ProbOracleComp (fun _ : Salt × (R × C) => R × C) M} {T : ℕ}
    (hp : p.IsQueryBounded T) :
    ∀ J : Finset (Salt × (R × C)), Disjoint J O.fixed →
      ∀ z : Salt × (R × C) → R × C, NoHitRate a (y 0) J z →
      cylinderAcc O.toPMF J z (spongePreimageCheck pad L k a c0 y p) ≤
        (((T + L : ℕ) : ℝ) / (Fintype.card R : ℝ)) / (Fintype.card (R × C) : ℝ) ^ J.card := by
  have hfy : ∀ x ∈ O.fixed, x.1 = a → (O.vals x).1 ≠ y 0 := fun x hx ha h =>
    hy0 (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, ha⟩, h⟩)
  have hbind {α : Type} (u : ProbOracleComp (fun _ : Salt × (R × C) => R × C) α)
      (g : α → ProbOracleComp (fun _ : Salt × (R × C) => R × C) M) :
      spongePreimageCheck pad L k a c0 y (u >>= g) =
        u >>= fun v => spongePreimageCheck pad L k a c0 y (g v) := by
    simp [spongePreimageCheck, bind_assoc]
  induction hp with
  | pure m n =>
    intro J hJI z hz
    unfold spongePreimageCheck
    simp only [pure_bind]
    split_ifs with hlen
    · have hle_first : cylinderAcc O.toPMF J z
          (saltedSpongeHashM a c0 pad (k + 1) m >>= fun y' => pure (decide (y' = List.ofFn y))) ≤
          cylinderAcc O.toPMF J z
            (absorbFromM a (0, c0) (pad m) >>= fun st' => pure (decide (st'.1 = y 0))) := by
        refine Finset.sum_le_sum fun H _ => ?_
        split_ifs
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          simp only [run_bind, run_saltedSpongeHashM, run_absorbFromM, run_pure, pure_bind,
            ProbComp.eval_pure, PMF.pure_apply]
          by_cases h : saltedSpongeHash H a c0 pad (k + 1) m = List.ofFn y
          · have hh := congrArg List.head? h
            rw [saltedSpongeHash, head?_squeeze, List.ofFn_succ, List.head?_cons,
              Option.some.injEq] at hh
            simp [h, hh]
          · simp only [h, decide_false, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero]
            exact ENNReal.toReal_nonneg
        · exact le_rfl
      refine hle_first.trans ((cylinderAcc_absorbFromM_noHitRate_le O a (y 0) hfy (pad m) (0, c0)
        J hJI z hz (fun h => absurd h (hpad_ne m))).trans ?_)
      have hm : (pad m).length ≤ n + L := (hpad_len m).trans (Nat.le_add_left L n)
      gcongr
    · rw [cylinderAcc_pure_false]
      positivity
  | liftBind q cont n _ ih =>
    intro J hJI z hz
    rw [hbind]
    cases q with
    | inl d =>
      rw [cylinderAcc_query_inl]
      simp only [Sum.elim_inl, add_zero]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ih i J hJI z hz)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    | inr q =>
      simp only [Sum.elim_inr]
      have hadd : n + 1 + L = (n + L) + 1 := by omega
      rw [hadd]
      by_cases hqI : q ∈ O.fixed
      · have hs := fun H hH => (O.mem_support_toPMF_iff H).mp hH
        rw [cylinderAcc_query_inr_fixed O.toPMF J z hs hqI]
        refine (ih _ J hJI z hz).trans (div_le_div_of_nonneg_right ?_ (by positivity))
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (n + L)) (by positivity)
      · exact cylinderAcc_query_noHitRate_le O hJI hz hqI _ fun _ J' hJ' z' hz' _ _ _ _ =>
          ih _ J' hJ' z' hz'

private theorem bfrom_saltedSpongePreimage_eq_avg [Nonempty Salt] [Nonempty C] {P : ℕ}
    (O : BitFixingOracle (Salt × (R × C)) (R × C) P)
    (pad : M → List R) (L k : ℕ)
    (B : Salt × C × (Fin (k + 1) → R) → ProbOracleComp (fun _ : Salt × (R × C) => R × C) M) :
    (Game.succProbability (bfromGame O (saltedSpongePreimageExp pad L k) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card C : ℝ)⁻¹ * ∑ c0 : C,
        (Fintype.card (Fin (k + 1) → R) : ℝ)⁻¹ * ∑ y : Fin (k + 1) → R,
          Pr[evalAgainstOracle O.toPMF (spongePreimageCheck pad L k a c0 y (B (a, c0, y)))] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  have hrun (H : Salt × (R × C) → R × C) :
      Pr[(saltedSpongePreimageExp pad L k B).run fun x => pure (H x)] =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card C : ℝ)⁻¹ * ∑ c0 : C,
          (Fintype.card (Fin (k + 1) → R) : ℝ)⁻¹ * ∑ y : Fin (k + 1) → R,
            Pr[(spongePreimageCheck pad L k a c0 y (B (a, c0, y))).run fun x => pure (H x)] := by
    unfold saltedSpongePreimageExp
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal]
    rw [← Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [← Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun c0 _ => ?_)
    rw [← Finset.mul_sum]
  simp_rw [hrun, evalAgainstOracle, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c0 _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun H _ => by ring

/-- **BF-ROM Salted Sponge Preimage Bound.** Against any `P`-bit-fixing oracle `O` on
`Salt x (R x C) -> R x C`, every `T`-query adversary finds a preimage of a uniform `(k + 1)`-block
target under uniform `(a, c0)` with probability at most `P / (|Salt| * |R|) + (T + L) / |R|`. -/
theorem bfrom_saltedSpongePreimage_le [Nonempty Salt] [Nonempty C]
    {P T L k : ℕ} (O : BitFixingOracle (Salt × (R × C)) (R × C) P)
    {pad : M → List R} (hpad_ne : ∀ m, pad m ≠ []) (hpad_len : ∀ m, (pad m).length ≤ L)
    (B : Salt × C × (Fin (k + 1) → R) → ProbOracleComp (fun _ : Salt × (R × C) => R × C) M)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedSpongePreimageExp pad L k) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        ((T + L : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have hS_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hC_pos : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos (α := C)
  have hbad_sum : ∑ a : Salt, ((O.fixed.filter fun x => x.1 = a).image fun x => (O.vals x).1).card ≤
      P :=
    (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm |>.trans O.card_le
  rw [bfrom_saltedSpongePreimage_eq_avg]
  have hy_avg (a : Salt) (c0 : C) :
      (Fintype.card (Fin (k + 1) → R) : ℝ)⁻¹ * ∑ y : Fin (k + 1) → R,
          Pr[evalAgainstOracle O.toPMF (spongePreimageCheck pad L k a c0 y (B (a, c0, y)))] ≤
        (((O.fixed.filter fun x => x.1 = a).image fun x => (O.vals x).1).card : ℝ) /
            (Fintype.card R : ℝ) + ((T + L : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
    set badR := (O.fixed.filter fun x => x.1 = a).image fun x => (O.vals x).1
    let badVec : Finset (Fin (k + 1) → R) := Finset.univ.filter fun y => y 0 ∈ badR
    have hcard_badVec : badVec.card = badR.card * Fintype.card R ^ k := by
      let e : {y : Fin (k + 1) → R // y ∈ badVec} ≃ {r : R // r ∈ badR} × (Fin k → R) :=
        { toFun := fun y => (⟨y.val 0, (Finset.mem_filter.mp y.property).2⟩, fun i => y.val i.succ)
          invFun := fun p => ⟨Fin.cons p.1.val p.2, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp [p.1.property]⟩⟩
          left_inv := fun ⟨y, _⟩ => Subtype.ext (funext fun i => Fin.cases rfl (fun _ => rfl) i)
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fun, Fintype.card_fin]
    have hstep (y : Fin (k + 1) → R) :
        Pr[evalAgainstOracle O.toPMF (spongePreimageCheck pad L k a c0 y (B (a, c0, y)))] ≤
          (if y ∈ badVec then (1 : ℝ) else 0) + ((T + L : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
      by_cases hy : y ∈ badVec
      · rw [ite_eq_left hy]
        exact (Probability.PMF.toReal_apply_le_one _ _).trans
          (le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_right hy, zero_add]
        have hy0 : y 0 ∉ badR := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have h0 := cylinderAcc_spongePreimageCheck_le O hpad_ne hpad_len a c0 y hy0 (hB (a, c0, y))
          ∅ (Finset.disjoint_empty_left _) O.vals (fun _ hu => absurd hu (Finset.notMem_empty _))
        simpa [cylinderAcc_empty] using h0
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hstep y)
      (by positivity)).trans_eq ?_
    rw [Finset.sum_add_distrib, Fintype.sum_ite_mem_const, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_zero, add_zero, mul_one, hcard_badVec,
      show Fintype.card (Fin (k + 1) → R) = Fintype.card R * Fintype.card R ^ k by
        rw [Fintype.card_fun, Fintype.card_fin, pow_succ']]
    push_cast
    field_simp [hR_pos.ne', (pow_ne_zero k hR_pos.ne')]
  have hc0_avg (a : Salt) :
      (Fintype.card C : ℝ)⁻¹ * ∑ c0 : C, (Fintype.card (Fin (k + 1) → R) : ℝ)⁻¹ *
          ∑ y : Fin (k + 1) → R,
            Pr[evalAgainstOracle O.toPMF (spongePreimageCheck pad L k a c0 y (B (a, c0, y)))] ≤
        (((O.fixed.filter fun x => x.1 = a).image fun x => (O.vals x).1).card : ℝ) /
            (Fintype.card R : ℝ) + ((T + L : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c0 _ => hy_avg a c0)
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hC_pos.ne']
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hc0_avg a)
    (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hbadR : (∑ a : Salt,
      (((O.fixed.filter fun x => x.1 = a).image fun x => (O.vals x).1).card : ℝ)) ≤ (P : ℝ) := by
    exact_mod_cast hbad_sum
  calc (Fintype.card Salt : ℝ)⁻¹ *
          ((∑ a : Salt,
              (((O.fixed.filter fun x => x.1 = a).image fun x => (O.vals x).1).card : ℝ)) /
              (Fintype.card R : ℝ) +
            (Fintype.card Salt : ℝ) * (((T + L : ℕ) : ℝ) / (Fintype.card R : ℝ)))
      = (∑ a : Salt,
            (((O.fixed.filter fun x => x.1 = a).image fun x => (O.vals x).1).card : ℝ)) /
            ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
          ((T + L : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
        field_simp [hS_pos.ne', hR_pos.ne']
    _ ≤ _ := by gcongr

end BFROM

section AIROM

variable {Salt R C M : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddGroup R] [Fintype R] [DecidableEq R]
  [Fintype C] [Nonempty C] [DecidableEq C]

/-- **AI-ROM Salted Sponge Preimage Bound.** Valid for arbitrary `slack : Real` and `1 <= P`. -/
theorem airom_saltedSpongePreimage_le {S T L k P : ℕ}
    {pad : M → List R} (hpad_ne : ∀ m, pad m ≠ []) (hpad_len : ∀ m, (pad m).length ≤ L)
    (A : AIROMAdversary (Salt × (R × C)) (R × C) S (Salt × C × (Fin (k + 1) → R)) M)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) (slack : ℝ) :
    (Game.succProbability (saltedSpongePreimageGame pad L k A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + (L + k) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
            ((T + L : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · unfold saltedSpongePreimageGame
    exact airom_to_bfrom_search_of_le (saltedSpongePreimageExp pad L k)
      (fun _ hB => isQueryBounded_saltedSpongePreimageExp pad L k hB) A hA hP hslack fun O σ => by
        simpa only [Game.coe_succProbability] using
          bfrom_saltedSpongePreimage_le O hpad_ne hpad_len (A.online σ) (hA.online_bounded σ)
  · have h1 : (Game.succProbability (saltedSpongePreimageGame pad L k A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have h3 : 0 ≤ Real.exp
          (Real.log 2 * ((S : ℝ) + slack) * ((T + (L + k) : ℕ) : ℝ) / (P : ℝ)) *
        ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
          ((T + L : ℕ) : ℝ) / (Fintype.card R : ℝ)) := by positivity
    linarith

/-- **AI-ROM Salted Sponge Preimage Bound in the Standard Regime
`(S + slack) * (T + (L + k)) <= P`.** Valid for arbitrary `slack : Real` and at `T = L = k = P = 0`.
-/
theorem airom_saltedSpongePreimage_le_two {S T L k P : ℕ}
    {pad : M → List R} (hpad_ne : ∀ m, pad m ≠ []) (hpad_len : ∀ m, (pad m).length ≤ L)
    (A : AIROMAdversary (Salt × (R × C)) (R × C) S (Salt × C × (Fin (k + 1) → R)) M)
    (hA : A.IsQueryBounded T) (slack : ℝ)
    (hregime : ((S : ℝ) + slack) * ((T + (L + k) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedSpongePreimageGame pad L k A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
            ((T + L : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · let bound : ℝ≥0 :=
      (P : ℝ≥0) / ((Fintype.card Salt : ℝ≥0) * (Fintype.card R : ℝ≥0)) +
        ((T + L : ℕ) : ℝ≥0) / (Fintype.card R : ℝ≥0)
    have hbf : (bfromMaxSucc (Salt × (R × C)) (R × C) P T
        (saltedSpongePreimageExp pad L k) : ℝ) ≤ (bound : ℝ) := by
      have hle : bfromMaxSucc (Salt × (R × C)) (R × C) P T
          (saltedSpongePreimageExp pad L k) ≤ bound :=
        bfromMaxSucc_le fun O B hB => by
          rw [← NNReal.coe_le_coe]
          simpa [bound] using bfrom_saltedSpongePreimage_le O hpad_ne hpad_len B hB
      exact NNReal.coe_le_coe.mpr hle
    unfold saltedSpongePreimageGame
    refine (airom_to_bfrom_search_two (saltedSpongePreimageExp pad L k)
      (fun _ hB => isQueryBounded_saltedSpongePreimageExp pad L k hB) A hA hslack hregime).trans ?_
    have hmul := mul_le_mul_of_nonneg_left hbf zero_le_two
    simpa [bound] using add_le_add_left hmul ((2 : ℝ) ^ (-slack))
  · have h1 : (Game.succProbability (saltedSpongePreimageGame pad L k A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have h3 : 0 ≤ 2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        ((T + L : ℕ) : ℝ) / (Fintype.card R : ℝ)) := by positivity
    linarith

end AIROM

/-- **Asymptotic `AI-ROM` Salted Sponge Preimage Resistance.** For polynomially bounded `(T, L, k)`
and arbitrary advice `S` eventually satisfying `S lam * 2 ^ lam <= |Salt lam| * |R lam|` together
with `2 ^ lam <= |R lam|`, every eventually `T`-query-bounded adversary family has negligible
preimage probability. -/
theorem negligible_airom_saltedSpongePreimage
    {Salt R C M : ℕ → Type}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)] [∀ lam, DecidableEq (Salt lam)]
    [∀ lam, AddGroup (R lam)] [∀ lam, Fintype (R lam)] [∀ lam, DecidableEq (R lam)]
    [∀ lam, Fintype (C lam)] [∀ lam, Nonempty (C lam)] [∀ lam, DecidableEq (C lam)]
    (pad : ∀ lam, M lam → List (R lam)) {S T L k : ℕ → ℕ}
    (hpad_ne : ∀ lam m, pad lam m ≠ [])
    (hpad_len : ∀ lam m, (pad lam m).length ≤ L lam)
    (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L) (hk : PolynomiallyBounded k)
    (hcardR : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (R lam))
    (hSR : ∀ᶠ lam in Filter.atTop,
      S lam * 2 ^ lam ≤ Fintype.card (Salt lam) * Fintype.card (R lam))
    (A : ∀ lam, AIROMAdversary (Salt lam × (R lam × C lam)) (R lam × C lam) (S lam)
      (Salt lam × C lam × (Fin (k lam + 1) → R lam)) (M lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam =>
      Game.succProbability (saltedSpongePreimageGame (pad lam) (L lam) (k lam) (A lam))) := by
  let qExp : ℕ → ℕ := fun lam => T lam + (L lam + k lam)
  let poly : ℕ → ℕ := fun lam => 2 * (qExp lam * (lam + 2) + (T lam + L lam))
  have hqExp : PolynomiallyBounded qExp := hT.add (hL.add hk)
  have hpoly : PolynomiallyBounded poly :=
    (PolynomiallyBounded.const 2).mul
      ((hqExp.mul (PolynomiallyBounded.id.add (.const 2))).add (hT.add hL))
  have hle : ∀ᶠ lam in Filter.atTop,
      (Game.succProbability (saltedSpongePreimageGame (pad lam) (L lam) (k lam) (A lam)) : ℝ) ≤
        (poly lam : ℝ) / (2 : ℝ) ^ lam + ((2 : ℝ) ^ (lam + 1))⁻¹ := by
    filter_upwards [hcardR, hSR, hA] with lam hRn hSRn hAn
    set P : ℕ := (S lam + (lam + 1)) * qExp lam
    have hregime : ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) * (qExp lam : ℝ) ≤ (P : ℝ) := by
      dsimp only [P]
      push_cast
      exact le_rfl
    have hb := airom_saltedSpongePreimage_le_two (hpad_ne lam) (hpad_len lam)
      (A lam) hAn ((lam + 1 : ℕ) : ℝ) hregime
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hR' : (2 : ℝ) ^ lam ≤ (Fintype.card (R lam) : ℝ) := by exact_mod_cast hRn
    have hS1 : (1 : ℝ) ≤ (Fintype.card (Salt lam) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Salt lam)
    have hSR' : (S lam : ℝ) * (2 : ℝ) ^ lam ≤
        (Fintype.card (Salt lam) : ℝ) * (Fintype.card (R lam) : ℝ) := by exact_mod_cast hSRn
    have ht1 : (P : ℝ) / ((Fintype.card (Salt lam) : ℝ) * (Fintype.card (R lam) : ℝ)) ≤
        (qExp lam : ℝ) * ((lam + 2 : ℕ) : ℝ) / (2 : ℝ) ^ lam := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : ((lam + 1 : ℕ) : ℝ) * (2 : ℝ) ^ lam ≤
          ((lam + 1 : ℕ) : ℝ) * ((Fintype.card (Salt lam) : ℝ) * (Fintype.card (R lam) : ℝ)) := by
        have hbase : (2 : ℝ) ^ lam ≤ (Fintype.card (Salt lam) : ℝ) * (Fintype.card (R lam) : ℝ) :=
          le_trans hR' (le_mul_of_one_le_left (by positivity) hS1)
        exact mul_le_mul_of_nonneg_left hbase (by positivity)
      have h3 : ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ lam ≤
          ((lam + 2 : ℕ) : ℝ) * ((Fintype.card (Salt lam) : ℝ) * (Fintype.card (R lam) : ℝ)) := by
        cast_linarith
      calc (P : ℝ) * (2 : ℝ) ^ lam
          = (qExp lam : ℝ) * (((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ lam) := by
            dsimp only [P]
            push_cast
            ring
        _ ≤ (qExp lam : ℝ) * (((lam + 2 : ℕ) : ℝ) *
              ((Fintype.card (Salt lam) : ℝ) * (Fintype.card (R lam) : ℝ))) := by gcongr
        _ = _ := by ring
    have ht2 : ((T lam + L lam : ℕ) : ℝ) / (Fintype.card (R lam) : ℝ) ≤
        ((T lam + L lam : ℕ) : ℝ) / (2 : ℝ) ^ lam := by gcongr
    have hfinal : 2 * ((qExp lam : ℝ) * ((lam + 2 : ℕ) : ℝ) / (2 : ℝ) ^ lam +
        ((T lam + L lam : ℕ) : ℝ) / (2 : ℝ) ^ lam) = (poly lam : ℝ) / (2 : ℝ) ^ lam := by
      dsimp only [poly]
      push_cast
      ring
    linarith
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedSponge
