/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver.Defs
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver.OuterLoop
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver.Template

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.TreeCover
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver.LinearOps
import CslibFrontier.Foundations.Algebra.Group.ShiftAddSubgroup
import CslibFrontier.Foundations.Data.ZMod.ValEq

/-!
# Step 4 Minimal Linear Quotient, Frame Coverage, and Greedy Weakening

Internal correctness module supporting `ZhukSolver.LinearLoop`:
1. `buildMinLinearQuot_spec` and `restrictToFibre_spec`: minimal prime-linear quotient construction
   and fibre restriction strictly dropping `MaxDomCard` from `M + 2` to `M + 1`.
2. `allFramePass_iff_covers_coset`: equivalence between full-frame testing (`1 + q_min.length`
   points) and coset coverage via `Soundness.affineFrame_eq_univ_iff`.
3. `greedyWeaken_spec` and `shiftOriginToFailingFrame_spec`: single-pass decreasing-`defectCard`
   greedy weakening yielding universal cruciality, active connectivity (via
   `Soundness.TreeCover.isActiveConnected_of_crucial_box`), and post-weakening origin shifting.
4. `cosetFrameEmb` and `cosetFrameEmb_laws`: affine embedding from the prime-block frame into a
   well-formed `MultiPrimeCoset`.

## Main definitions

* `Cslib.Complexity.FinCSP.ZhukSolver.cosetFrameEmb`: affine embedding of prime-block coordinates
  into a `MultiPrimeCoset` centered at `B.witnessAssignment moduli`.

## Main results

* `Cslib.Complexity.FinCSP.ZhukSolver.buildMinLinearQuot_spec`
* `Cslib.Complexity.FinCSP.ZhukSolver.allFramePass_iff_covers_coset`
* `Cslib.Complexity.FinCSP.ZhukSolver.greedyWeaken_spec`
* `Cslib.Complexity.FinCSP.ZhukSolver.shiftOriginToFailingFrame_spec`
* `Cslib.Complexity.FinCSP.ZhukSolver.cosetFrameEmb_laws`

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Complexity.FinCSP.ZhukSolver

open Cslib.Logic Cslib.Logic.Polymorphism
open Cslib.ForMathlib.ZMod (natCast_val_of_eq val_inj_of_eq)


/-- Specification of `buildMinLinearQuot`: produces a valid `MultiLinearQuot` whose coordinates
cut out `minLinearCong` on every nontrivial domain of `K_crit` with every prime dividing `m - 1`. -/
public theorem buildMinLinearQuot_spec {d m r_max : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {K_crit : MultiSortedCSP}
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hpoly : K_crit.HasPolymorphism d w)
    (htype4 : ∀ x : Fin K_crit.numVars, (K_crit.domSet d x.val).Nontrivial →
      (K_crit.domWNUAlg d w hw_idem hpoly x).IsBinAbsFree ∧
      (K_crit.domWNUAlg d w hw_idem hpoly x).IsCentralFree ∧
      ∀ (θ : SetRel (K_crit.domSet d x.val) (K_crit.domSet d x.val))
        (hθ : (K_crit.domWNUAlg d w hw_idem hpoly x).IsCong θ),
        θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete) :
    let q_min := buildMinLinearQuot d tables K_crit
    IsValidLinearQuot d K_crit w q_min ∧
    (∀ c ∈ q_min, c.prime ∣ m - 1) ∧
    (∀ x : Fin K_crit.numVars, (K_crit.domSet d x.val).Nontrivial →
      ∀ a b : K_crit.domSet d x.val,
        (∀ c ∈ q_min, c.var = x.val → c.eval a.val.val = c.eval b.val.val) ↔
        (a, b) ∈ IdemAlg.minLinearCong (K_crit.domWNUAlg d w hw_idem hpoly x)) := by
  intro q_min
  have hsub (x : ℕ) (hx : x < K_crit.numVars) :
      (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d (K_crit.domains.getD x [])) := by
    intro _ f a ha
    rcases f with ⟨rfl⟩
    exact hpoly.1 x hx a ha
  have hspec_nt (x : ℕ) (hx : x < K_crit.numVars) (hnt : (K_crit.domSet d x).Nontrivial) := by
    have h4 := htype4 ⟨x, hx⟩ hnt
    rw [← domWNUAlg_eq_subtypeAlg hpoly ⟨x, hx⟩ (hsub x hx)] at h4
    exact (htab.linear_spec (K_crit.domains.getD x []) (hsub x hx)).2 hnt h4.1 h4.2.1 h4.2.2
  have hmem_iff (c : LinearCoord) : c ∈ q_min ↔
      ∃ (x : ℕ), x < K_crit.numVars ∧
        ∃ coords : List (ℕ × List ℕ),
          tables.linearTable.lookup (canonDom d (K_crit.domains.getD x [])) = some coords ∧
          ∃ pt ∈ coords, c = ⟨x, pt.1, pt.2⟩ := by
    simp only [q_min, buildMinLinearQuot, List.mem_flatMap, List.mem_range]
    refine exists_congr fun x => and_congr_right fun _ => ?_
    cases tables.linearTable.lookup (canonDom d (K_crit.domains.getD x [])) with
    | none => simp only [List.not_mem_nil, reduceCtorEq, false_and, exists_false]
    | some cs => simp only [Option.some.injEq, exists_eq_left', List.mem_map, eq_comm]
  have heval_eq {x : ℕ} (hx : x < K_crit.numVars) {coords : List (ℕ × List ℕ)}
      (hprops : ∀ pt ∈ coords, pt.1.Prime ∧ pt.1 ≤ d ∧ pt.1 ∣ m - 1 ∧
        pt.2.length = d ∧ ∀ v ∈ pt.2, v < pt.1)
      {e : Quotient (IdemAlg.isCong_minLinearCong (hsub x hx).subtypeAlg).setoid ≃
        ∀ j : Fin coords.length, ZMod coords[j].1}
      (he_val : ∀ a : domListSet d (K_crit.domains.getD x []), ∀ j : Fin coords.length,
        (e (Quotient.mk _ a) j).val = coords[j].2.getD a.val.val 0)
      (a : domListSet d (K_crit.domains.getD x [])) (j : Fin coords.length) :
      ((coords[j.val].2.getD a.val.val 0 : ℕ) : ZMod coords[j.val].1) =
        e (Quotient.mk _ a) j := by
    have : NeZero coords[j].1 := ⟨(hprops coords[j] (List.getElem_mem j.isLt)).1.ne_zero⟩
    have hv := he_val a j
    simp only [Fin.getElem_fin] at hv
    rw [← hv]
    exact ZMod.natCast_zmod_val _
  have hmem_coord (c : LinearCoord) (hc : c ∈ q_min) :
      c.var < K_crit.numVars ∧ c.prime.Prime ∧ c.prime ≤ d ∧ c.prime ∣ m - 1 ∧
      c.table.length = d ∧ (∀ v ∈ c.table, v < c.prime) ∧
      (∀ a : Fin m → Fin d, (∀ k : Fin m, a k ∈ K_crit.domSet d c.var) →
        c.eval (w a).val = ∑ k : Fin m, c.eval (a k).val) := by
    obtain ⟨x, hx, cs, hcs, pt, hpt, rfl⟩ := (hmem_iff c).mp hc
    rcases Set.subsingleton_or_nontrivial (K_crit.domSet d x) with hss | hnt
    · exact absurd ((htab.linear_spec (K_crit.domains.getD x []) (hsub x hx)).1 hss ▸ hcs)
        (by simp only [reduceCtorEq, not_false_eq_true])
    · obtain ⟨coords, hlookup, _, hprops, e, he_val, he_op⟩ := hspec_nt x hx hnt
      rw [hlookup] at hcs
      cases hcs
      obtain ⟨hp, hpd, hdvd, hlen, hlt⟩ := hprops pt hpt
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hpt
      refine ⟨hx, hp, hpd, hdvd, hlen, hlt, fun a ha => ?_⟩
      let hlin := IdemAlg.isCong_minLinearCong (hsub x hx).subtypeAlg
      let a' : Fin m → domListSet d (K_crit.domains.getD x []) := fun k => ⟨a k, ha k⟩
      have hwa : (hsub x hx).subtypeAlg.op (IdemAlg.wnuOp m) a' = ⟨w a, hpoly.1 x hx a ha⟩ := rfl
      have hLHS := heval_eq hx hprops he_val ⟨w a, hpoly.1 x hx a ha⟩ ⟨j, hj⟩
      have hRHS (k : Fin m) := heval_eq hx hprops he_val (a' k) ⟨j, hj⟩
      simp only [LinearCoord.eval]
      rw [hLHS, ← hwa, ← hlin.quotAlg_op_mk (IdemAlg.wnuOp m) a',
        congrFun (he_op fun k => Quotient.mk hlin.setoid (a' k)) ⟨j, hj⟩]
      exact Finset.sum_congr rfl fun k _ => (hRHS k).symm
  refine ⟨fun c hc => ?_, fun c hc => (hmem_coord c hc).2.2.2.1, fun x hnt a b => ?_⟩
  · obtain ⟨h1, h2, h3, _, h5, h6, h7⟩ := hmem_coord c hc
    exact ⟨h1, h2, h3, h5, h6, h7⟩
  · obtain ⟨coords, hlookup, _, hprops, e, he_val, _⟩ := hspec_nt x.val x.isLt hnt
    have hcoord_iff :
        (∀ c ∈ q_min, c.var = x.val → c.eval a.val.val = c.eval b.val.val) ↔
        (∀ j : Fin coords.length,
          ((coords[j.val].2.getD a.val.val 0 : ℕ) : ZMod coords[j.val].1) =
            ((coords[j.val].2.getD b.val.val 0 : ℕ) : ZMod coords[j.val].1)) := by
      constructor
      · intro h j
        exact h ⟨x.val, coords[j.val].1, coords[j.val].2⟩
          ((hmem_iff _).mpr ⟨x.val, x.isLt, coords, hlookup, coords[j.val],
            List.getElem_mem j.isLt, rfl⟩) rfl
      · intro h c hc hvar
        obtain ⟨y, _, cs, hcs, pt, hpt, rfl⟩ := (hmem_iff c).mp hc
        subst hvar
        rw [hlookup] at hcs
        cases hcs
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hpt
        exact h ⟨j, hj⟩
    rw [hcoord_iff]
    have hlhs (j : Fin coords.length) := heval_eq x.isLt hprops he_val a j
    have hrhs (j : Fin coords.length) := heval_eq x.isLt hprops he_val b j
    simp_rw [hlhs, hrhs]
    rw [← funext_iff, e.injective.eq_iff]
    exact Quotient.eq.trans (domWNUAlg_eq_subtypeAlg hpoly x (hsub x.val x.isLt) ▸ Iff.rfl)

/-- Fibre restriction `restrictToFibre J q_min y` strictly drops `MaxDomCard` from `M + 2` to
`M + 1`, preserves well-formedness, `HasPolymorphism d w`, and `Deficit.Bound d (d ^ r_max)`, and
cuts out the exact `q_min`-fibre of `y` in `J.solutionSet d`. -/
theorem restrictToFibre_spec {d m r_max M : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {J : MultiSortedCSP} {y : List ℕ}
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hwf : J.WellFormed d) (hnd : ∀ c ∈ J.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max)
    (hpoly : J.HasPolymorphism d w) (hM : MaxDomCard d (M + 2) J)
    (htype4 : ∀ x : Fin J.numVars, (J.domSet d x.val).Nontrivial →
      (J.domWNUAlg d w hw_idem hpoly x).IsBinAbsFree ∧
      (J.domWNUAlg d w hw_idem hpoly x).IsCentralFree ∧
      ∀ (θ : SetRel (J.domSet d x.val) (J.domSet d x.val))
        (hθ : (J.domWNUAlg d w hw_idem hpoly x).IsCong θ),
        θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete) :
    let q_min := buildMinLinearQuot d tables J
    let J_y := restrictToFibre J q_min y
    J_y.WellFormed d ∧
    (∀ c ∈ J_y.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max) ∧
    J_y.HasPolymorphism d w ∧
    MaxDomCard d (M + 1) J_y ∧
    Deficit.Bound d (max 1 (d ^ r_max)) J_y ∧
    J_y.solutionSet d =
      {σ ∈ J.solutionSet d |
        evalMultiLinear d J q_min σ =
          fun k => ((y.getD k.val 0 : ℕ) : ZMod (coordModuli q_min)[k])} := by
  intro q_min J_y
  obtain ⟨hq_valid, hq_dvd, hq_cong⟩ := buildMinLinearQuot_spec htab hpoly htype4
  have hlen : J_y.domains.length = J.domains.length := by
    simp only [J_y, restrictToFibre, List.length_map, List.length_zipIdx]
  have hdom_iff (x : ℕ) (a : Fin d) : a ∈ J_y.domSet d x ↔ a ∈ J.domSet d x ∧
      ∀ k : Fin q_min.length, q_min[k].var = x →
        q_min[k].table.getD a.val 0 % q_min[k].prime = y.getD k.val 0 % q_min[k].prime := by
    simp only [MultiSortedCSP.domSet, Set.mem_ofPred_eq, J_y, restrictToFibre,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx]
    cases J.domains[x]? with
    | none => simp only [Option.map_none, Option.getD_none, List.not_mem_nil, false_and]
    | some _ =>
      simp only [Option.map_some, zero_add, Option.getD_some, List.mem_filter, List.all_eq_true,
        List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      exact and_congr_right fun _ => ⟨fun h k hv => by
        have hk := h k.val k.isLt
        simp only [List.getElem?_eq_getElem k.isLt, Option.getD_some] at hk
        exact hk.resolve_left (not_not.mpr hv), fun h k hk => by
        simpa only [Fin.getElem_fin, List.getElem?_eq_getElem hk, Option.getD_some] using
          if hv : q_min[k].var = x then Or.inr (h ⟨k, hk⟩ hv) else Or.inl hv⟩
  have hdom_sub (x : ℕ) : J_y.domSet d x ⊆ J.domSet d x := fun a ha => ((hdom_iff x a).mp ha).1
  have hwfY : J_y.WellFormed d := ⟨hlen.trans hwf.1, fun dom hdom v hv => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hdom
    simp only [J_y, restrictToFibre, List.getElem_map, List.getElem_zipIdx] at hv
    exact hwf.2.1 _ (List.getElem_mem (hlen ▸ hi)) v (List.mem_of_mem_filter hv), hwf.2.2⟩
  have hpolyY : J_y.HasPolymorphism d w := ⟨fun x hx a ha => (hdom_iff x (w a)).mpr
    ⟨hpoly.1 x hx a fun r => hdom_sub x (ha r), fun k hvar => by
      have hwk := (hq_valid q_min[k] (List.getElem_mem k.isLt)).2.2.2.2.2 a
        fun r => hvar.symm ▸ hdom_sub x (ha r)
      have hm1 := (ZMod.natCast_eq_zero_iff (m - 1) _).mpr (hq_dvd _ (List.getElem_mem k.isLt))
      rw [Nat.cast_sub NeZero.one_le, Nat.cast_one, sub_eq_zero] at hm1
      refine (ZMod.natCast_eq_natCast_iff' _ _ _).mp (hwk.trans ?_)
      rw [Finset.sum_congr rfl (g := fun _ => ((y.getD k.val 0 : ℕ) : ZMod q_min[k].prime))
          fun r _ => (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
            (((hdom_iff x (a r)).mp (ha r)).2 k hvar),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm1, one_mul]⟩, hpoly.2⟩
  have hMY : MaxDomCard d (M + 1) J_y := fun x => by
    rcases Set.subsingleton_or_nontrivial (J.domSet d x.val) with hss | hnt
    · exact (Nat.le_of_not_lt fun hlt => (Set.not_nontrivial_iff.mpr (hss.anti (hdom_sub x.val)))
        (Set.one_lt_ncard_iff_nontrivial.mp hlt)).trans (Nat.le_add_left 1 M)
    · rcases (J_y.domSet d x.val).eq_empty_or_nonempty with hemp | ⟨a, ha⟩
      · simp only [hemp, Set.ncard_empty, Nat.zero_le]
      · have hsub_x : (IdemAlg.wnuAlg m w hw_idem).IsSubalg (J.domSet d x.val) :=
          fun n f => match n, f with | _, ⟨rfl⟩ => hpoly.1 x.val x.isLt
        have : Nonempty (J.domSet d x.val) := hnt.nonempty.to_subtype
        have ha' := hdom_sub x.val ha
        have hlt := ((IdemAlg.minLinearCong_spec (J.domWNUAlg d w hw_idem hpoly x)).choose_spec.2
          (domWNUAlg_eq_subtypeAlg hpoly x hsub_x ▸ hspec.subtype hsub_x)
          (Nat.card_coe_set_eq _ ▸ Set.one_lt_ncard_iff_nontrivial.mpr hnt)
          (htype4 x hnt).1 (htype4 x hnt).2.1 (htype4 x hnt).2.2).2 ⟨a, ha'⟩
        have hle := Nat.card_le_card_of_injective
          (fun b : J_y.domSet d x.val => (⟨⟨b.val, hdom_sub x.val b.property⟩,
            (hq_cong x hnt ⟨a, ha'⟩ ⟨b.val, hdom_sub x.val b.property⟩).mp fun c hc hv =>
              let ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hc
              he ▸ (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
                ((((hdom_iff x.val a).mp ha).2 ⟨k, hk⟩ (he.symm ▸ hv)).trans
                  (((hdom_iff x.val b.val).mp b.property).2 ⟨k, hk⟩ (he.symm ▸ hv)).symm)⟩ :
            {b : J.domSet d x.val //
              (⟨a, ha'⟩, b) ∈ IdemAlg.minLinearCong (J.domWNUAlg d w hw_idem hpoly x)}))
          (fun _ _ e => Subtype.ext (congrArg (fun z => z.val.val) e))
        exact (Nat.card_coe_set_eq _).symm ▸
          Nat.lt_succ_iff.mp (hle.trans_lt (hlt.trans_le (Nat.card_coe_set_eq _ ▸ hM x)))
  have hqlt (k : Fin (coordModuli q_min).length) : k.val < q_min.length := by
    simpa only [coordModuli, List.length_map] using k.isLt
  refine ⟨hwfY, hnd, hpolyY, hMY,
    Deficit.restrict (Deficit.initial_any fun c hc => (hnd c hc).2) hdom_sub rfl, ?_⟩
  ext σ
  simp only [Set.mem_ofPred_eq, MultiSortedCSP.solutionSet, hdom_iff]
  refine (and_congr_left fun _ => ?_).trans and_right_comm
  rw [forall_and, funext_iff]
  refine and_congr_right fun _ => ⟨fun h k => ?_, fun h x k hvar => ?_⟩
  · have hvar := (hq_valid _ (List.getElem_mem (hqlt k))).1
    simp only [evalMultiLinear]
    rw [dite_eq_left hvar, ZMod.natCast_eq_natCast_iff',
      show (coordModuli q_min)[k] = _ from List.getElem_map (f := LinearCoord.prime)]
    exact h ⟨(q_min[k.val]'(hqlt k)).var, hvar⟩ ⟨k.val, hqlt k⟩ rfl
  · have hk := h ⟨k.val, by simpa only [coordModuli, List.length_map] using k.isLt⟩
    simp only [evalMultiLinear] at hk
    rw [dite_eq_left (hvar ▸ x.isLt), ZMod.natCast_eq_natCast_iff'] at hk
    simpa only [Fin.getElem_fin, coordModuli, List.getElem_map,
      show (⟨q_min[k.val].var, hvar ▸ x.isLt⟩ : Fin J.numVars) = x from Fin.ext hvar] using hk

/-- Single-point feasibility equivalence for `framePointPasses` via `restrictToFibre_spec`. -/
public theorem framePointPasses_iff_mem_image {d m r_max M : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    {J : MultiSortedCSP} (y : List ℕ)
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hrecM : SolverOracleSpec d r_max (M + 1) (max 1 (d ^ r_max)) w recM)
    (hwf : J.WellFormed d) (hnd : ∀ c ∈ J.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max)
    (hpoly : J.HasPolymorphism d w) (hM : MaxDomCard d (M + 2) J)
    (htype4 : ∀ x : Fin J.numVars, (J.domSet d x.val).Nontrivial →
      (J.domWNUAlg d w hw_idem hpoly x).IsBinAbsFree ∧
      (J.domWNUAlg d w hw_idem hpoly x).IsCentralFree ∧
      ∀ (θ : SetRel (J.domSet d x.val) (J.domSet d x.val))
        (hθ : (J.domWNUAlg d w hw_idem hpoly x).IsCong θ),
        θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete) :
    let q_min := buildMinLinearQuot d tables J
    framePointPasses recM q_min J y = true ↔
      (show MultiPrimeAssignment (coordModuli q_min) from
        fun k => ((y.getD k.val 0 : ℕ) : ZMod (coordModuli q_min)[k])) ∈
        evalMultiLinear d J q_min '' J.solutionSet d := by
  intro q_min
  obtain ⟨hwfY, hndY, hpolyY, hMY, hHY, hsolY⟩ :=
    restrictToFibre_spec (y := y) hspec htab hwf hnd hpoly hM htype4
  obtain ⟨heq, hsome⟩ := hrecM _ [] hwfY hndY hpolyY hMY hHY fun _ h => nomatch h
  rw [framePointPasses]
  cases hr : recM (restrictToFibre J q_min y) [] with
  | none =>
    rw [hr, MultiPrimeCoset.optToSet] at heq
    refine iff_of_false Bool.false_ne_true fun ⟨σ, hσ, hσy⟩ => ?_
    exact Set.eq_empty_iff_forall_notMem.mp heq.symm _ ⟨σ, hsolY.symm ▸ ⟨hσ, hσy⟩, rfl⟩
  | some C =>
    rw [hr, MultiPrimeCoset.optToSet] at heq
    obtain ⟨σ, hσ, _⟩ := heq ▸ MultiPrimeCoset.witnessAssignment_mem (hsome C hr).1
    rw [hsolY] at hσ
    exact iff_of_true rfl ⟨σ, hσ⟩

/-- Additive homomorphism restricting a `MultiPrimeAssignment moduli` to block `b` of `B`. -/
public def cosetRestrictHom {moduli : List ℕ} {B : MultiPrimeCoset}
    (hBwf : B.WellFormed moduli) (hne : ∀ k : Fin moduli.length, NeZero moduli[k])
    {b : PrimeCosetBlock} (hb : b ∈ B.blocks) :
    MultiPrimeAssignment moduli →+ (Fin b.coords.length → ZMod b.prime) where
  toFun := restrictToCoords moduli b.prime b.coords
  map_zero' := funext fun _ => by
    simp only [restrictToCoords, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, dite_eq_ite, ite_self]
  map_add' u v := funext fun j => by
    obtain ⟨hlt, hmk⟩ := hBwf.block_coord_spec hb j
    have : NeZero (moduli[b.coords[j.val]]'hlt) := hne ⟨b.coords[j.val], hlt⟩
    have hadd : ∀ {p q : ℕ} (_ : p = q) [NeZero p] (x y : ZMod p),
        ((x + y).val : ZMod q) = (x.val : ZMod q) + (y.val : ZMod q)
      | _, _, rfl, _, _, _ => by simp only [ZMod.natCast_zmod_val]
    simp only [restrictToCoords, dite_eq_left hlt, Pi.add_apply]
    exact hadd hmk _ _

/-- `cosetRestrictHom` evaluates as `restrictToCoords`. -/
public theorem cosetRestrictHom_apply {moduli : List ℕ} {B : MultiPrimeCoset}
    (hBwf : B.WellFormed moduli) (hne : ∀ k : Fin moduli.length, NeZero moduli[k])
    {b : PrimeCosetBlock} (hb : b ∈ B.blocks) (u : MultiPrimeAssignment moduli) :
    cosetRestrictHom hBwf hne hb u = restrictToCoords moduli b.prime b.coords u := by
  rfl

/-- Two `MultiPrimeAssignment moduli` vectors coincide if their restrictions to every block of a
well-formed `MultiPrimeCoset` coincide. -/
public theorem cosetRestrict_ext {moduli : List ℕ} {B : MultiPrimeCoset}
    (hBwf : B.WellFormed moduli) (hne : ∀ k : Fin moduli.length, NeZero moduli[k])
    {u v : MultiPrimeAssignment moduli}
    (h : ∀ b (hb : b ∈ B.blocks),
      cosetRestrictHom hBwf hne hb u = cosetRestrictHom hBwf hne hb v) : u = v := funext fun k => by
  obtain ⟨b, hb, j, hjk⟩ := hBwf.exists_block_of_coord k
  obtain ⟨hlt, hmk⟩ := hBwf.block_coord_spec hb j
  have he := congrFun (h b hb) j
  simp only [cosetRestrictHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, restrictToCoords,
    dite_eq_left hlt] at he
  have hkeq : (⟨b.coords[j.val], hlt⟩ : Fin moduli.length) = k := Fin.ext hjk
  rw [congrArg (fun x : Fin moduli.length => (u x).val) hkeq,
    congrArg (fun x : Fin moduli.length => (v x).val) hkeq] at he
  have : NeZero moduli[k] := hne k
  have hmk' : moduli[k] = b.prime :=
    (congrArg (fun i : Fin moduli.length => moduli[i]) hkeq.symm).trans hmk
  exact val_inj_of_eq hmk' he

/-- Embedding of basis row `r` of prime block `b` into `MultiPrimeAssignment moduli` (zero outside
`b.coords`). -/
public def cosetBasisVec (moduli : List ℕ) (b : PrimeCosetBlock) (r : ℕ) :
    MultiPrimeAssignment moduli := fun k =>
  if k.val ∈ b.coords then
    (((b.coset.basis.getD r []).getD (b.coords.idxOf k.val) 0 : ℕ) : ZMod moduli[k])
  else 0

/-- Restricting `cosetBasisVec moduli b r` to block `b'` gives row `r` of `b'` when `b' = b` and
`0` otherwise. -/
theorem cosetRestrict_basisVec {moduli : List ℕ} {B : MultiPrimeCoset}
    (hBwf : B.WellFormed moduli) (hne : ∀ k : Fin moduli.length, NeZero moduli[k])
    {b b' : PrimeCosetBlock} (hb : b ∈ B.blocks) (hb' : b' ∈ B.blocks) (r : ℕ) :
    cosetRestrictHom hBwf hne hb' (cosetBasisVec moduli b r) =
      if b' = b then Cslib.FieldOps.decodeVec (Cslib.FieldOps.zmodBinOps b'.prime)
        (Nat.cast : ℕ → ZMod b'.prime) b'.coords.length (b'.coset.basis.getD r [])
      else 0 := funext fun j => by
  obtain ⟨hlt, hmk⟩ := hBwf.block_coord_spec hb' j
  have : NeZero (moduli[b'.coords[j.val]]'hlt) := hne ⟨b'.coords[j.val], hlt⟩
  have hnd : b'.coords.Nodup := (hBwf.2.2 b' hb').1 ▸ (coordsOf_spec moduli b'.prime).1
  simp only [cosetRestrictHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, restrictToCoords,
    dite_eq_left hlt, cosetBasisVec]
  by_cases he : b' = b
  · subst he
    simp only [List.getElem_mem j.isLt, ↓reduceIte,
      List.Nodup.idxOf_getElem hnd j.val j.isLt, Cslib.FieldOps.decodeVec]
    exact natCast_val_of_eq hmk _
  · have hno : b'.coords[j.val] ∉ b.coords :=
      fun hm => he (hBwf.block_eq_of_mem_coords hb' hb (List.getElem_mem j.isLt) hm)
    simp only [hno, he, ↓reduceIte, ZMod.val_zero, Nat.cast_zero, Pi.zero_apply]

/-- Semantic decoding of `evalFramePoint B b.prime r c` as
`B.witnessAssignment moduli + c • cosetBasisVec moduli b r`. -/
public theorem evalFramePoint_eq_witness_add {moduli : List ℕ} {B : MultiPrimeCoset}
    (hBwf : B.WellFormed moduli) (hne : ∀ k : Fin moduli.length, NeZero moduli[k])
    {b : PrimeCosetBlock} (hb : b ∈ B.blocks) (r c : ℕ) :
    (fun k => (((evalFramePoint B b.prime r c).getD k.val 0 : ℕ) : ZMod moduli[k])) =
      B.witnessAssignment moduli + c • cosetBasisVec moduli b r := by
  have hfind := hBwf.find?_block_eq_some hb
  refine cosetRestrict_ext hBwf hne fun b' hb' => funext fun j => ?_
  obtain ⟨hlt, hmk⟩ := hBwf.block_coord_spec hb' j
  have hwj := congrFun (restrictToCoords_witnessAssignment hBwf hb') j
  rw [map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, cosetRestrict_basisVec hBwf hne hb hb' r,
    show cosetRestrictHom hBwf hne hb' (B.witnessAssignment moduli) j = _ from hwj]
  simp only [cosetRestrictHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, restrictToCoords,
    dite_eq_left hlt, evalFramePoint, hfind, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (hBwf.1.symm ▸ hlt), Option.map_some, Option.getD_some]
  by_cases he : b' = b
  · subst he
    have : NeZero b'.prime := ⟨hmk ▸ (hne ⟨b'.coords[j.val], hlt⟩).out⟩
    have : NeZero (moduli[b'.coords[j.val]]'hlt) := hne ⟨b'.coords[j.val], hlt⟩
    have hnd : b'.coords.Nodup := (hBwf.2.2 b' hb').1 ▸ (coordsOf_spec moduli b'.prime).1
    have hr := Cslib.FieldOps.zmodBinOps_ringLawful (p := b'.prime)
    simp only [decide_eq_true_eq, List.getElem_mem j.isLt, ↓reduceIte,
      List.Nodup.idxOf_getElem hnd j.val j.isLt, nsmul_eq_mul, Cslib.FieldOps.decodeVec]
    rw [natCast_val_of_eq hmk, hr.toRing_add, hr.toRing_mul]
    simp only [List.getD_eq_getElem?_getD]
  · have hno : b'.coords[j.val] ∉ b.coords :=
      fun hm => he (hBwf.block_eq_of_mem_coords hb' hb (List.getElem_mem j.isLt) hm)
    simp only [decide_eq_true_eq, hno, he, ↓reduceIte, Pi.zero_apply, smul_zero, add_zero]
    simp only [restrictToCoords, dite_eq_left hlt] at hwj
    exact hwj

/-- Full-frame test equivalence: `allFramePass recM q_min B J = true` iff every point of
`B.toSet (coordModuli q_min)` is hit by `evalMultiLinear d J q_min` on `J.solutionSet d` (using
`affineFrame_eq_univ_iff`). -/
public theorem allFramePass_iff_covers_coset {d m r_max M : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    {J : MultiSortedCSP} {B : MultiPrimeCoset}
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hrecM : SolverOracleSpec d r_max (M + 1) (max 1 (d ^ r_max)) w recM)
    (hwf : J.WellFormed d) (hnd : ∀ c ∈ J.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max)
    (hpoly : J.HasPolymorphism d w) (hM : MaxDomCard d (M + 2) J)
    (htype4 : ∀ x : Fin J.numVars, (J.domSet d x.val).Nontrivial →
      (J.domWNUAlg d w hw_idem hpoly x).IsBinAbsFree ∧
      (J.domWNUAlg d w hw_idem hpoly x).IsCentralFree ∧
      ∀ (θ : SetRel (J.domSet d x.val) (J.domSet d x.val))
        (hθ : (J.domWNUAlg d w hw_idem hpoly x).IsCong θ),
        θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete)
    (hBwf : B.WellFormed (coordModuli (buildMinLinearQuot d tables J))) :
    let q_min := buildMinLinearQuot d tables J
    allFramePass recM q_min B J = true ↔
      B.toSet (coordModuli q_min) ⊆ evalMultiLinear d J q_min '' J.solutionSet d := by
  intro q_min
  let moduli := coordModuli q_min
  obtain ⟨hq_valid, _, _⟩ := buildMinLinearQuot_spec htab hpoly htype4
  have hne : ∀ k : Fin moduli.length, NeZero moduli[k] := fun k => by
    have hk : k.val < q_min.length := by
      simpa only [moduli, coordModuli, List.length_map] using k.isLt
    exact ⟨((List.getElem_map (f := LinearCoord.prime) (i := k.val)).symm ▸
      (hq_valid _ (List.getElem_mem hk)).2.1).ne_zero⟩
  have hpass (y : List ℕ) :=
    framePointPasses_iff_mem_image y hspec htab hrecM hwf hnd hpoly hM htype4
  have hframe {b : PrimeCosetBlock} (hb : b ∈ B.blocks) (r : ℕ) :
      (fun k => (((evalFramePoint B b.prime r 1).getD k.val 0 : ℕ) : ZMod moduli[k])) =
        B.witnessAssignment moduli + cosetBasisVec moduli b r := by
    simpa only [one_smul] using evalFramePoint_eq_witness_add hBwf hne hb r 1
  simp only [allFramePass, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · intro hall y hy
    let H := Cslib.ForMathlib.AddSubgroup.shiftAddSubgroup
      (fun t u v ht hu hv => Cslib.ForMathlib.AddSubgroup.affineMaltsev_of_closed_sum
        hspec.1.1 (evalMultiLinear_closed_sum hpoly fun c hc _ => (hq_valid c hc).2.2.2.2.2)
        t ht u hu v hv) ((hpass B.witness).mp hall.1)
    choose a_of ha_of using fun bi : Fin B.blocks.length =>
      hy B.blocks[bi] (List.getElem_mem bi.isLt)
    have hdiff : y - B.witnessAssignment moduli =
        ∑ bi : Fin B.blocks.length, ∑ r : Fin B.blocks[bi].coords.length,
          (a_of bi r).val • cosetBasisVec moduli B.blocks[bi] r.val :=
      cosetRestrict_ext hBwf hne fun b' hb' => by
        obtain ⟨bi, hbi, rfl⟩ := List.mem_iff_getElem.mp hb'
        have hnd := hBwf.2.1 ▸ List.nodup_dedup moduli
        rw [map_sub, show cosetRestrictHom hBwf hne hb' y = _ from ha_of ⟨bi, hbi⟩,
          show cosetRestrictHom hBwf hne hb' (B.witnessAssignment moduli) = _ from
            restrictToCoords_witnessAssignment hBwf hb']
        simp only [Fin.getElem_fin, add_sub_cancel_left]
        rw [map_sum, eq_comm, Fintype.sum_eq_single ⟨bi, hbi⟩ fun bi' hne_b => by
          rw [map_sum]
          exact Finset.sum_eq_zero fun r _ => by
            have hneq : B.blocks[bi] ≠ B.blocks[bi'.val] := fun he => by
              have hinj : (⟨bi'.val, by simpa only [List.length_map] using bi'.isLt⟩ :
                  Fin (B.blocks.map (·.prime)).length) =
                  ⟨bi, by simpa only [List.length_map] using hbi⟩ :=
                List.nodup_iff_injective_getElem.mp hnd
                  (by simpa only [List.getElem_map] using congrArg (·.prime) he.symm)
              exact hne_b (Fin.ext (by simpa only [Fin.mk.injEq] using hinj))
            rw [map_nsmul]
            exact smul_eq_zero_of_right _
              ((cosetRestrict_basisVec hBwf hne (List.getElem_mem bi'.isLt) hb' r.val).trans
                (ite_eq_right hneq)), map_sum]
        refine Finset.sum_congr rfl fun r _ => funext fun j => ?_
        obtain ⟨hlt, hmk⟩ := hBwf.block_coord_spec hb' j
        have : NeZero B.blocks[bi].prime := ⟨hmk ▸ (hne ⟨B.blocks[bi].coords[j.val], hlt⟩).out⟩
        have hcb : cosetRestrictHom hBwf hne hb' (cosetBasisVec moduli B.blocks[bi] r.val) = _ :=
          (cosetRestrict_basisVec hBwf hne hb' hb' r.val).trans (ite_eq_left rfl)
        rw [map_nsmul]
        change ((a_of ⟨bi, hbi⟩ r).val •
            cosetRestrictHom hBwf hne hb' (cosetBasisVec moduli B.blocks[bi] r.val)) j = _
        rw [Pi.smul_apply, hcb]
        simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, ZMod.natCast_zmod_val]
    have hmemH : y - B.witnessAssignment moduli ∈ H := hdiff ▸
      H.sum_mem fun bi _ => H.sum_mem fun r _ => H.nsmul_mem
        (Cslib.ForMathlib.AddSubgroup.mem_shiftAddSubgroup.mpr <| by
          have hfe := hframe (List.getElem_mem bi.isLt) r.val
          exact hfe ▸ (hpass _).mp (hall.2 _ (List.getElem_mem bi.isLt) r.val r.isLt))
        (a_of bi r).val
    rw [show H = _ from rfl, Cslib.ForMathlib.AddSubgroup.mem_shiftAddSubgroup] at hmemH
    have hw_eq : (show MultiPrimeAssignment (coordModuli q_min) from
        fun k => ((B.witness.getD k.val 0 : ℕ) : ZMod (coordModuli q_min)[k])) =
        B.witnessAssignment moduli := rfl
    rwa [hw_eq, add_sub_cancel] at hmemH
  · intro hsub
    refine ⟨(hpass B.witness).mpr (hsub (MultiPrimeCoset.witnessAssignment_mem hBwf)),
      fun b hb r hr => (hpass _).mpr <| (hframe hb r).symm ▸ hsub fun b' hb' => ?_⟩
    rw [PrimeCosetBlock.Holds]
    change cosetRestrictHom hBwf hne hb' (B.witnessAssignment moduli + cosetBasisVec moduli b r) ∈ _
    rw [map_add, show cosetRestrictHom hBwf hne hb' (B.witnessAssignment moduli) = _ from
      restrictToCoords_witnessAssignment hBwf hb', cosetRestrict_basisVec hBwf hne hb hb' r]
    by_cases he : b' = b
    · subst he
      refine ⟨Pi.single ⟨r, hr⟩ 1, ?_⟩
      rw [ite_eq_left rfl, Fintype.sum_eq_single (⟨r, hr⟩ : Fin b'.coords.length)
        fun j hj => by rw [Pi.single_eq_of_ne hj, zero_smul], Pi.single_eq_same, one_smul]
    · exact ⟨0, by simp only [he, ↓reduceIte, add_zero, Pi.zero_apply, zero_smul,
        Finset.sum_const_zero]⟩

/-- Replacement constraint list used by `greedyWeakenStep`: critical decomposition of `c`'s unique
strict cover over `K_crit.domains`. -/
def greedyWeakenRepl (d r_max : ℕ) (tables : TemplateTables) (K_crit : MultiSortedCSP)
    (c : MultiConstraint) : List MultiConstraint :=
  critDecomposeConstraint d r_max tables K_crit.domains
    (uniqueCoverConstraint d r_max tables K_crit.domains c)

/-- Candidate constraint list formed by replacing `c` with
`greedyWeakenRepl d r_max tables K_crit c` and deduplicating, matching `greedyWeakenStep`. -/
def greedyWeakenSwap (d r_max : ℕ) (tables : TemplateTables) (K_crit : MultiSortedCSP)
    (cs : List MultiConstraint) (c : MultiConstraint) : List MultiConstraint :=
  (cs.filter (· != c) ++ greedyWeakenRepl d r_max tables K_crit c).eraseDups

/-- Per-constraint invariant maintained during `greedyWeaken` on `K_crit`: duplicate-free scope of
length `≤ r_max`, well-formedness, `w`-invariance, domain containment, and criticality. -/
def greedyWeakenGood {d m : ℕ} [NeZero m] (r_max : ℕ) {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a) {K_crit : MultiSortedCSP}
    (hpoly : K_crit.HasPolymorphism d w) (c : MultiConstraint) : Prop :=
  c.scope.Nodup ∧ c.scope.length ≤ r_max ∧ c.WellFormed d K_crit.numVars ∧
  IsPolymorphism w (c.relSet d) ∧
  (∀ t ∈ c.relSet d, ∀ i, t i ∈ K_crit.domSet d c.scope[i.val]) ∧
  (∀ hfc : ∀ x ∈ c.scope, x < K_crit.numVars,
    IdemAlg.IsCriticalRel (c.scopeAlg d K_crit w hw_idem hpoly hfc) (c.domRelSet d K_crit))

/-- Outer loop invariant of `greedyWeaken` after completing all defect levels strictly above `h`. -/
def greedyWeakenLoopInv {d m : ℕ} [NeZero m] (r_max : ℕ) (tables : TemplateTables)
    (recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset)
    (q_min : MultiLinearQuot) (B : MultiPrimeCoset) {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a) {K_crit : MultiSortedCSP}
    (hpoly : K_crit.HasPolymorphism d w) (h : ℕ) (cs : List MultiConstraint) : Prop :=
  let J : MultiSortedCSP := { K_crit with constraints := cs }
  cs.Nodup ∧ J.IsWeakeningOf d K_crit ∧ (∀ c ∈ cs, greedyWeakenGood r_max hw_idem hpoly c) ∧
  J.Is1Consistent d ∧ allFramePass recM q_min B J = false ∧
  ∀ c ∈ cs, h < defectCard d r_max K_crit c →
    B.toSet (coordModuli q_min) ⊆ evalMultiLinear d K_crit q_min ''
      ({ K_crit with constraints := greedyWeakenSwap d r_max tables K_crit cs c }).solutionSet d

/-- `greedyWeakenStep` and `greedyWeakenPass` leave `numVars` and `domains` unchanged, so folding
`greedyWeakenStep` commutes with projecting `.constraints`. -/
theorem greedyWeakenStep_and_pass_header (d r_max : ℕ) (tables : TemplateTables)
    (recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset)
    (q_min : MultiLinearQuot) (B : MultiPrimeCoset) :
    (∀ J c, let S := greedyWeakenStep d r_max tables recM q_min B J c
      S = { J with constraints := S.constraints }) ∧
    (∀ J h, let P := greedyWeakenPass d r_max tables recM q_min B J h
      P = { J with constraints := P.constraints }) ∧
    (∀ (J : MultiSortedCSP) (l acc : List MultiConstraint),
      (l.foldl (greedyWeakenStep d r_max tables recM q_min B)
        { J with constraints := acc }).constraints =
        l.foldl (fun a c => (greedyWeakenStep d r_max tables recM q_min B
          { J with constraints := a } c).constraints) acc) := by
  have hstep (J : MultiSortedCSP) (c : MultiConstraint) :
      let S := greedyWeakenStep d r_max tables recM q_min B J c
      S = { J with constraints := S.constraints } := by
    dsimp only [greedyWeakenStep]
    split_ifs <;> rfl
  have hfold (l : List MultiConstraint) (J : MultiSortedCSP) :
      let F := l.foldl (greedyWeakenStep d r_max tables recM q_min B) J
      F = { J with constraints := F.constraints } := by
    induction l generalizing J with
    | nil => rfl
    | cons c l ih =>
      let cs := (l.foldl (greedyWeakenStep d r_max tables recM q_min B)
        (greedyWeakenStep d r_max tables recM q_min B J c)).constraints
      exact (ih _).trans
        (congrArg (fun X : MultiSortedCSP => { X with constraints := cs }) (hstep J c))
  refine ⟨hstep, fun J h => hfold _ J, fun J l acc => ?_⟩
  induction l generalizing acc with
  | nil => rfl
  | cons c l ih =>
    dsimp only [List.foldl_cons]
    have hmk : greedyWeakenStep d r_max tables recM q_min B { J with constraints := acc } c =
        { J with constraints := (greedyWeakenStep d r_max tables recM q_min B
          { J with constraints := acc } c).constraints } := hstep _ _
    rw [hmk]
    exact ih _

/-- Every `greedyWeakenGood` constraint with a nonempty relation has `defectCard` in
`[1, d ^ r_max]` (nonemptiness together with criticality forces `0 < d`). -/
theorem greedyWeaken_defectCard_bounds {d m r_max : ℕ} [NeZero m]
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {K_crit : MultiSortedCSP} {hpoly : K_crit.HasPolymorphism d w}
    (hwf : K_crit.WellFormed d) {c : MultiConstraint}
    (hc : greedyWeakenGood r_max hw_idem hpoly c) (hne_c : (c.relSet d).Nonempty) :
    1 ≤ defectCard d r_max K_crit c ∧ defectCard d r_max K_crit c ≤ d ^ r_max := by
  obtain ⟨_, hlenC, hwfC, _, _, hcritC⟩ := hc
  have hne : (c.domRelSet d K_crit)ᶜ.Nonempty := Set.nonempty_compl.mpr (hcritC hwfC.1).2.1.2.1
  obtain ⟨t₀, ht₀⟩ := hne_c
  have hd_pos : 0 < d := by
    by_contra hd0
    obtain rfl : d = 0 := Nat.eq_zero_of_not_pos hd0
    rcases Nat.eq_zero_or_pos c.scope.length with h0 | hpos
    · obtain ⟨u, hu⟩ := hne
      exact hu (show (fun i => (u i).val) ∈ c.relSet 0 from
        (funext fun i => (h0 ▸ i).elim0 : (fun i => (u i).val) = t₀) ▸ ht₀)
    · exact (t₀ ⟨0, hpos⟩).elim0
  rw [defectCard_eq_miss hwf hwfC hlenC]
  exact ⟨Nat.pos_of_ne_zero fun h0 => hne.ne_empty ((Set.ncard_eq_zero (Set.toFinite _)).mp h0),
    Deficit.initial hd_pos (I := { K_crit with constraints := [c] })
      (fun _ h => List.mem_singleton.mp h ▸ hlenC) c List.mem_cons_self⟩

/-- Properties of `greedyWeakenRepl d r_max tables K_crit c` for a subdirect critical constraint
`c`: every factor satisfies `greedyWeakenGood`, weakens `c`, strictly lowers `defectCard`, is
1-consistent on `K_crit`, and jointly matches `c.uniqueCover` on domain-valid assignments. -/
theorem greedyWeakenRepl_spec {d m r_max : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a} {K_crit : MultiSortedCSP}
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hwf : K_crit.WellFormed d) (hpoly : K_crit.HasPolymorphism d w)
    {c : MultiConstraint} (hc : greedyWeakenGood r_max hw_idem hpoly c)
    (h1c : ∀ i (a : Fin d), a ∈ K_crit.domSet d c.scope[i.val] → ∃ t ∈ c.relSet d, t i = a)
    (hne_dom : ∀ i : Fin c.scope.length, (K_crit.domSet d c.scope[i.val]).Nonempty) :
    let rp := greedyWeakenRepl d r_max tables K_crit c
    (∀ f ∈ rp, greedyWeakenGood r_max hw_idem hpoly f) ∧
    (∀ f ∈ rp, ∃ idx : Fin f.scope.length → Fin c.scope.length,
      (∀ i, c.scope[(idx i).val] = f.scope[i.val]) ∧
      ∀ t : Fin c.scope.length → Fin d, t ∈ c.relSet d → t ∘ idx ∈ f.relSet d) ∧
    (∀ f ∈ rp, defectCard d r_max K_crit f < defectCard d r_max K_crit c) ∧
    (∀ f ∈ rp, ∀ i a, a ∈ K_crit.domSet d f.scope[i.val] → ∃ t ∈ f.relSet d, t i = a) ∧
    (∀ (σ : Fin K_crit.numVars → Fin d) (hσd : ∀ x, σ x ∈ K_crit.domSet d x.val),
      ((∃ hsc : ∀ i : Fin c.scope.length, c.scope[i.val] < K_crit.numVars,
          (fun i => σ ⟨c.scope[i.val], hsc i⟩) ∈ c.relSet d) →
        ∀ f ∈ rp, ∃ hsc : ∀ i : Fin f.scope.length, f.scope[i.val] < K_crit.numVars,
          (fun i => σ ⟨f.scope[i.val], hsc i⟩) ∈ f.relSet d) ∧
      ((∀ f ∈ rp, ∃ hsc : ∀ i : Fin f.scope.length, f.scope[i.val] < K_crit.numVars,
          (fun i => σ ⟨f.scope[i.val], hsc i⟩) ∈ f.relSet d) ↔
        (fun i : Fin c.scope.length =>
          ⟨σ ⟨c.scope[i.val], hc.2.2.1.1 _ (List.getElem_mem i.isLt)⟩, hσd _⟩) ∈
          c.uniqueCover d K_crit w hw_idem hpoly hc.2.2.1.1)) := by
  intro rp
  obtain ⟨hndC, hlenC, hwfC, hpolyC, hdomC, hcritC⟩ := hc
  let u := uniqueCoverConstraint d r_max tables K_crit.domains c
  obtain ⟨_, hwfU, hpolyU, hdomU, hiffU, hssU⟩ :=
    htab.uniqueCover_spec K_crit hwf hpoly c hwfC hndC hlenC hpolyC (hcritC hwfC.1)
  have hcd := htab.critDecomp_spec K_crit hwf hpoly u hwfU hndC hlenC hpolyU hdomU fun i a =>
    let ⟨t, ht, hti⟩ := h1c i a.val a.property
    ⟨fun j => ⟨t j, hdomC t ht j⟩, hssU.subset ht, Subtype.ext hti⟩
  have hidxC (f : MultiConstraint) (hf : f ∈ rp) :
      ∃ idx : Fin f.scope.length → Fin c.scope.length,
        (∀ i, c.scope[(idx i).val] = f.scope[i.val]) ∧
        ∀ t : Fin c.scope.length → Fin d, t ∈ c.relSet d → t ∘ idx ∈ f.relSet d :=
    let ⟨idx, hsc, hrel⟩ := (hcd.1 f hf).2.2.2.2.2.1
    ⟨idx, hsc, fun t ht => hrel t (hssU.subset
      (show (fun j => ⟨t j, hdomC t ht j⟩) ∈ c.domRelSet d K_crit from ht))⟩
  have hdef_lt (f : MultiConstraint) (hf : f ∈ rp) :
      defectCard d r_max K_crit f < defectCard d r_max K_crit c := by
    rw [defectCard_eq_miss hwf hwfC hlenC,
      defectCard_eq_miss hwf (hcd.1 f hf).2.2.1 ((hcd.1 f hf).2.1.trans hlenC)]
    have hle_u : Deficit.miss d K_crit f ≤ Deficit.miss d K_crit u :=
      Deficit.weaken (I := { K_crit with constraints := [u] })
        (J := { K_crit with constraints := [f] })
        (fun _ h => List.mem_singleton.mp h ▸ le_rfl)
        ⟨rfl, rfl, fun _ h => List.mem_singleton.mp h ▸
          ⟨u, List.mem_cons_self, (hcd.1 f hf).2.2.2.2.2.1⟩⟩
        (fun _ h => by
          obtain rfl := List.mem_singleton.mp h
          exact hne_dom)
        (fun _ h => List.mem_singleton.mp h ▸ (hcd.1 f hf).1) f List.mem_cons_self
    have hlt_u : Deficit.miss d K_crit u < Deficit.miss d K_crit c :=
      Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
        ⟨Set.compl_subset_compl.mpr hssU.subset, fun he => hssU.ne (compl_inj_iff.mp he).symm⟩)
        (Set.toFinite _)
    exact lt_of_le_of_lt hle_u hlt_u
  refine ⟨fun f hf => ⟨(hcd.1 f hf).1, (hcd.1 f hf).2.1.trans hlenC, (hcd.1 f hf).2.2.1,
      (hcd.1 f hf).2.2.2.1, (hcd.1 f hf).2.2.2.2.1, (hcd.1 f hf).2.2.2.2.2.2⟩,
    hidxC, hdef_lt, fun f hf i a ha => by
      obtain ⟨idx, hsc, hrel⟩ := hidxC f hf
      obtain ⟨t, ht, hti⟩ := h1c (idx i) a (hsc i ▸ ha)
      exact ⟨t ∘ idx, hrel t ht, hti⟩,
    fun σ hσd => ⟨fun ⟨hcσ, htσ⟩ f hf => by
      obtain ⟨idx, hsc, hrel⟩ := hidxC f hf
      refine ⟨fun i => hsc i ▸ hcσ (idx i), ?_⟩
      have heq : (fun i : Fin f.scope.length => σ ⟨f.scope[i.val], hsc i ▸ hcσ (idx i)⟩) =
          (fun j : Fin c.scope.length => σ ⟨c.scope[j.val], hcσ j⟩) ∘ idx :=
        funext fun i => congrArg σ (Fin.ext (hsc i).symm)
      exact heq ▸ hrel _ htσ,
      (forall_congr' fun f => imp_congr_right fun hf =>
        let hfw := (hcd.1 f hf).2.2.1
        ⟨fun ⟨_, hm⟩ _ => hm,
          fun hm => ⟨fun i => hfw.1 _ (List.getElem_mem i.isLt), hm hfw.1⟩⟩).trans
        ((hcd.2.1 σ hσd).symm.trans
          ((hiffU _).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => hσd _, h⟩⟩))⟩⟩

/-- Accepting a `greedyWeakenStep` on `c ∈ curr` of defect `h` (when `allFramePass` returns
`false`) preserves `greedyWeakenLoopInv` at level `h`, drops `c` without introducing constraints
of defect `≥ h`, and monotonically enlarges single-constraint swap solution sets at defect `≥ h`. -/
theorem greedyWeakenStep_accept {d m r_max h : ℕ} [NeZero m]
    {tables : TemplateTables}
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    {q_min : MultiLinearQuot} {B : MultiPrimeCoset}
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {K_crit : MultiSortedCSP}
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hwf : K_crit.WellFormed d) (hloc : K_crit.isLocallyNonempty = true)
    (hpoly : K_crit.HasPolymorphism d w)
    {curr : List MultiConstraint} {c : MultiConstraint}
    (hI : greedyWeakenLoopInv r_max tables recM q_min B hw_idem hpoly h curr)
    (hc_in : c ∈ curr) (hc_def : defectCard d r_max K_crit c = h)
    (hfp : allFramePass recM q_min B
      { K_crit with constraints := greedyWeakenSwap d r_max tables K_crit curr c } = false) :
    let next := greedyWeakenSwap d r_max tables K_crit curr c
    (∀ x ∈ next, h ≤ defectCard d r_max K_crit x →
      x ∈ curr ∧ x ≠ c ∧
      ({ K_crit with constraints := greedyWeakenSwap d r_max tables K_crit curr x }).solutionSet d ⊆
      ({ K_crit with constraints := greedyWeakenSwap d r_max tables K_crit next x }).solutionSet
        d) ∧
    greedyWeakenLoopInv r_max tables recM q_min B hw_idem hpoly h next := by
  intro next
  obtain ⟨_, hwC, hgC, h1cC, _, hproc0⟩ := hI
  obtain ⟨hg_rep, hidx_rep, hdef_rep, h1c_rep, hsat_rep⟩ :=
    greedyWeakenRepl_spec htab hwf hpoly (hgC c hc_in) (h1cC.2 c hc_in) fun i =>
      ((MultiSortedCSP.isLocallyNonempty_iff hwf).mp hloc).1
        ⟨c.scope[i.val], (hgC c hc_in).2.2.1.1 _ (List.getElem_mem i.isLt)⟩
  have hg_next : ∀ f ∈ next, greedyWeakenGood r_max hw_idem hpoly f := fun f hf =>
    (List.mem_append.mp (List.mem_eraseDups.mp hf)).elim
      (fun h1 => hgC f (List.mem_filter.mp h1).1) (hg_rep f)
  have hmem_old {x : MultiConstraint} (hx : x ∈ next) (hge : h ≤ defectCard d r_max K_crit x) :
      x ∈ curr ∧ x ≠ c := by
    rcases List.mem_append.mp (List.mem_eraseDups.mp hx) with h1 | h2
    · exact ⟨(List.mem_filter.mp h1).1, by simpa only [bne_iff_ne] using (List.mem_filter.mp h1).2⟩
    · have := hdef_rep x h2
      omega
  have hsub_swap {x : MultiConstraint} (hx : x ∈ next) (hge : h ≤ defectCard d r_max K_crit x) :
      ({ K_crit with constraints := greedyWeakenSwap d r_max tables K_crit curr x }).solutionSet d ⊆
      ({ K_crit with constraints := greedyWeakenSwap d r_max tables K_crit next x }).solutionSet
        d := by
    intro σ ⟨hσd, hσs⟩
    refine ⟨hσd, fun g hg => ?_⟩
    rcases List.mem_append.mp (List.mem_eraseDups.mp hg) with hg1 | hg2
    · obtain ⟨hg_n, hgx⟩ := List.mem_filter.mp hg1
      rcases List.mem_append.mp (List.mem_eraseDups.mp hg_n) with hg_c | hg_r
      · exact hσs g (List.mem_eraseDups.mpr (List.mem_append_left _
          (List.mem_filter.mpr ⟨(List.mem_filter.mp hg_c).1, hgx⟩)))
      · exact (hsat_rep σ hσd).1 (hσs c (List.mem_eraseDups.mpr (List.mem_append_left _
          (List.mem_filter.mpr ⟨hc_in,
            by simpa only [bne_iff_ne] using (hmem_old hx hge).2.symm⟩)))) g hg_r
    · exact hσs g (List.mem_eraseDups.mpr (List.mem_append_right _ hg2))
  have hw_next : ({ K_crit with constraints := next }).IsWeakeningOf d K_crit :=
    ⟨rfl, rfl, fun f hf => (List.mem_append.mp (List.mem_eraseDups.mp hf)).elim
      (fun h1 => hwC.2.2 f (List.mem_filter.mp h1).1) fun h2 =>
        let ⟨idx, hsc, hrel⟩ := hidx_rep f h2
        let ⟨c₀, hc₀, idx₀, hsc₀, hrel₀⟩ := hwC.2.2 c hc_in
        ⟨c₀, hc₀, idx₀ ∘ idx, fun i => (hsc₀ (idx i)).trans (hsc i),
          fun t ht => hrel (t ∘ idx₀) (hrel₀ t ht)⟩⟩
  have h1c_next : ({ K_crit with constraints := next }).Is1Consistent d :=
    ⟨fun f hf t ht => ⟨(hg_next f hf).2.2.2.2.1 t ht,
        fun i j hij => congrArg t (Fin.ext ((hg_next f hf).1.getElem_inj_iff.mp hij))⟩,
     fun f hf i a ha => (List.mem_append.mp (List.mem_eraseDups.mp hf)).elim
      (fun h1 => h1cC.2 f (List.mem_filter.mp h1).1 i a ha) (fun h2 => h1c_rep f h2 i a ha)⟩
  exact ⟨fun x hx hge => ⟨(hmem_old hx hge).1, (hmem_old hx hge).2, hsub_swap hx hge⟩,
    List.nodup_eraseDups, hw_next, hg_next, h1c_next, hfp, fun x hx hlt =>
      (hproc0 x (hmem_old hx hlt.le).1 hlt).trans (Set.image_mono (hsub_swap hx hlt.le))⟩

/-- A single `greedyWeakenPass` at defect level `h` lowers `greedyWeakenLoopInv` from `h` to
`h - 1`. -/
theorem greedyWeakenPass_spec {d m r_max h : ℕ} [NeZero m]
    {tables : TemplateTables}
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    {q_min : MultiLinearQuot} {B : MultiPrimeCoset}
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {K_crit : MultiSortedCSP}
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hwf : K_crit.WellFormed d) (hloc : K_crit.isLocallyNonempty = true)
    (hpoly : K_crit.HasPolymorphism d w)
    (hpass : ∀ cs, (∀ c ∈ cs, greedyWeakenGood r_max hw_idem hpoly c) →
      (allFramePass recM q_min B { K_crit with constraints := cs } = true ↔
        B.toSet (coordModuli q_min) ⊆ evalMultiLinear d K_crit q_min ''
          ({ K_crit with constraints := cs }).solutionSet d))
    {cs : List MultiConstraint}
    (hInv : greedyWeakenLoopInv r_max tables recM q_min B hw_idem hpoly h cs) :
    greedyWeakenLoopInv r_max tables recM q_min B hw_idem hpoly (h - 1)
      (greedyWeakenPass d r_max tables recM q_min B
        { K_crit with constraints := cs } h).constraints := by
  let defC := defectCard d r_max K_crit
  let Inv := greedyWeakenLoopInv r_max tables recM q_min B hw_idem hpoly
  let swap := greedyWeakenSwap d r_max tables K_crit
  let step (a : List MultiConstraint) (c : MultiConstraint) :=
    (greedyWeakenStep d r_max tables recM q_min B { K_crit with constraints := a } c).constraints
  have hstep_inv : ∀ (rem seen curr : List MultiConstraint), Inv h curr →
      (∀ x ∈ rem, x ∈ curr ∧ defC x = h) → (∀ x ∈ seen, defC x = h) → rem.Nodup →
      (∀ x ∈ curr, defC x = h → x ∈ cs) →
      (∀ x ∈ curr, (h < defC x ∨ x ∈ seen) → B.toSet (coordModuli q_min) ⊆
        evalMultiLinear d K_crit q_min '' ({ K_crit with constraints := swap curr x }).solutionSet
          d) →
      (∀ x ∈ cs, defC x = h → x ∈ rem ∨ x ∈ seen) → Inv (h - 1) (rem.foldl step curr) := by
    intro rem
    induction rem with
    | nil =>
      intro seen curr hI _ _ _ hsub hproc hcov
      refine ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, fun x hx hlt => hproc x hx ?_⟩
      change h - 1 < defC x at hlt
      rcases Nat.lt_or_eq_of_le (show h ≤ defC x by omega) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr ((hcov x (hsub x hx h2.symm) h2.symm).resolve_left List.not_mem_nil)
    | cons c rest ih =>
      intro seen curr hI hrem hseen hndR hsub hproc hcov
      obtain ⟨hc_in, hc_def⟩ := hrem c List.mem_cons_self
      let next := greedyWeakenSwap d r_max tables K_crit curr c
      have hstep_eq : step curr c =
          if allFramePass recM q_min B { K_crit with constraints := next } then curr else next :=
        apply_ite MultiSortedCSP.constraints _ _ _
      have hseen' : ∀ x ∈ c :: seen, defC x = h := fun x hx =>
        (List.mem_cons.mp hx).elim (· ▸ hc_def) (hseen x)
      have hcov' : ∀ x ∈ cs, defC x = h → x ∈ rest ∨ x ∈ c :: seen := fun x hx hdx =>
        (hcov x hx hdx).elim
          (fun hm => (List.mem_cons.mp hm).elim (fun e => Or.inr (e ▸ List.mem_cons_self)) Or.inl)
          (fun hs => Or.inr (List.mem_cons_of_mem _ hs))
      rw [List.foldl_cons, hstep_eq]
      cases hfp : allFramePass recM q_min B { K_crit with constraints := next } with
      | true =>
        rw [ite_eq_left rfl]
        have hg_rep := (greedyWeakenRepl_spec htab hwf hpoly (hI.2.2.1 c hc_in)
          (hI.2.2.2.1.2 c hc_in) fun i => ((MultiSortedCSP.isLocallyNonempty_iff hwf).mp hloc).1
            ⟨c.scope[i.val], (hI.2.2.1 c hc_in).2.2.1.1 _ (List.getElem_mem i.isLt)⟩).1
        have hg_next : ∀ f ∈ next, greedyWeakenGood r_max hw_idem hpoly f := fun f hf =>
          (List.mem_append.mp (List.mem_eraseDups.mp hf)).elim
            (fun h1 => hI.2.2.1 f (List.mem_filter.mp h1).1) (hg_rep f)
        exact ih (c :: seen) curr hI (fun x hx => hrem x (List.mem_cons_of_mem _ hx)) hseen'
          (List.nodup_cons.mp hndR).2 hsub (fun x hx hcond =>
            hcond.elim (fun hlt => hproc x hx (Or.inl hlt)) fun hms =>
              (List.mem_cons.mp hms).elim (fun e => e ▸ (hpass next hg_next).mp hfp)
                (fun hms' => hproc x hx (Or.inr hms'))) hcov'
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        obtain ⟨hold, hI_next⟩ := greedyWeakenStep_accept htab hwf hloc hpoly hI hc_in hc_def hfp
        refine ih (c :: seen) next hI_next (fun x hx =>
            ⟨List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_filter.mpr
              ⟨(hrem x (List.mem_cons_of_mem _ hx)).1, by simpa only [bne_iff_ne] using
                fun e : x = c => (List.nodup_cons.mp hndR).1 (e ▸ hx)⟩)),
              (hrem x (List.mem_cons_of_mem _ hx)).2⟩)
          hseen' (List.nodup_cons.mp hndR).2
          (fun x hx hdx => hsub x (hold x hx hdx.ge).1 hdx) (fun x hx hcond => ?_) hcov'
        have hcond' : h < defC x ∨ x ∈ seen := hcond.imp id fun hms =>
          (List.mem_cons.mp hms).elim (fun e => by
            subst e
            exact absurd rfl (hold x hx hc_def.ge).2.1) id
        have hge : h ≤ defC x := hcond'.elim Nat.le_of_lt fun hm => (hseen x hm).ge
        exact (hproc x (hold x hx hge).1 hcond').trans (Set.image_mono (hold x hx hge).2.2)
  rw [greedyWeakenPass, (greedyWeakenStep_and_pass_header d r_max tables recM q_min B).2.2 K_crit]
  exact hstep_inv (cs.filter fun c => decide (defC c = h)) [] cs hInv
    (fun x hx => ⟨(List.mem_filter.mp hx).1, of_decide_eq_true (List.mem_filter.mp hx).2⟩)
    (fun _ h => nomatch h) (hInv.1.filter _) (fun _ hx _ => hx)
    (fun x hx hcond => hInv.2.2.2.2.2 x hx (hcond.resolve_right List.not_mem_nil))
    (fun x hx hdx => Or.inl (List.mem_filter.mpr ⟨hx, decide_eq_true hdx⟩))

/-- Any instance `J` crucial for a single fibre `{σ | evalMultiLinear d J q_min σ = y}` of an
in-bounds linear quotient `q_min` is active-connected via `isActiveConnected_of_crucial_box`. -/
theorem isActiveConnected_of_crucial_fibre {d m : ℕ} [NeZero m]
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {J : MultiSortedCSP} {q_min : MultiLinearQuot}
    {hwfJ : J.WellFormed d} {hpolyJ : J.HasPolymorphism d w}
    (hq_var : ∀ c ∈ q_min, c.var < J.numVars)
    {y : MultiPrimeAssignment (coordModuli q_min)}
    (hcruc : J.IsCrucialFor d w hw_idem hwfJ hpolyJ
      {σ | (∀ x, σ x ∈ J.domSet d x.val) ∧ evalMultiLinear d J q_min σ = y}) :
    ∀ c₁ ∈ J.constraints, ∀ x ∈ c₁.scope, ∀ c₂ ∈ J.constraints, ∀ z ∈ c₂.scope,
      ∃ p : List PathStep, J.IsPath x z p := by
  let D (x : Fin J.numVars) : Set (Fin d) :=
    {a ∈ J.domSet d x.val |
      ∀ k : Fin (coordModuli q_min).length,
        (q_min[k.val]'(by simpa only [coordModuli, List.length_map] using k.isLt)).var = x.val →
        (((q_min[k.val]'(by simpa only [coordModuli, List.length_map] using k.isLt)).table.getD
          a.val 0 : ℕ) : ZMod (coordModuli q_min)[k]) = y k}
  have hbox : {σ : Fin J.numVars → Fin d | ∀ x, σ x ∈ D x} =
      {σ | (∀ x, σ x ∈ J.domSet d x.val) ∧ evalMultiLinear d J q_min σ = y} :=
    Set.ext fun σ => ⟨fun h => ⟨fun x => (h x).1, funext fun k => by
        have hk : k.val < q_min.length := by
          simpa only [coordModuli, List.length_map] using k.isLt
        have hvar : q_min[k.val].var < J.numVars := hq_var q_min[k.val] (List.getElem_mem hk)
        dsimp only [evalMultiLinear]
        rw [dite_eq_left hvar]
        exact (h ⟨q_min[k.val].var, hvar⟩).2 k rfl⟩,
      fun ⟨hσd, hσy⟩ x => ⟨hσd x, fun k hv => by
        have hklt : k.val < q_min.length := by
          simpa only [coordModuli, List.length_map] using k.isLt
        have hvar : (q_min[k.val]'hklt).var < J.numVars := hv ▸ x.isLt
        have hk := congrFun hσy k
        dsimp only [evalMultiLinear] at hk
        rw [dite_eq_left hvar] at hk
        have heq : (⟨(q_min[k.val]'hklt).var, hvar⟩ : Fin J.numVars) = x := Fin.ext hv
        rw [heq] at hk
        exact hk⟩⟩
  exact isActiveConnected_of_crucial_box hw_idem (D := D) (fun _ _ ha => ha.1) (hbox ▸ hcruc)

/-- Once `greedyWeakenLoopInv` reaches defect level `0`, the resulting weakening
`{ K_crit with constraints := csJ }` is crucial for every missed fibre of `B`. -/
theorem isCrucialFor_of_greedyWeakenLoopInv_zero {d m r_max : ℕ} [NeZero m]
    {tables : TemplateTables}
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    {q_min : MultiLinearQuot} {B : MultiPrimeCoset}
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {K_crit : MultiSortedCSP}
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hwf : K_crit.WellFormed d) (hloc : K_crit.isLocallyNonempty = true)
    (hpoly : K_crit.HasPolymorphism d w) {csJ : List MultiConstraint}
    (hInv : greedyWeakenLoopInv r_max tables recM q_min B hw_idem hpoly 0 csJ)
    (hwfJ : ({ K_crit with constraints := csJ }).WellFormed d)
    (hpolyJ : ({ K_crit with constraints := csJ }).HasPolymorphism d w)
    {y : MultiPrimeAssignment (coordModuli q_min)} (hy : y ∈ B.toSet (coordModuli q_min))
    (hemp : ({ K_crit with constraints := csJ }).solutionSet d ∩
      {σ : Fin K_crit.numVars → Fin d |
        (∀ x : Fin K_crit.numVars, σ x ∈ K_crit.domSet d x.val) ∧
          evalMultiLinear d K_crit q_min σ = y} = ∅) :
    ({ K_crit with constraints := csJ }).IsCrucialFor d w hw_idem hwfJ hpolyJ
      {σ : Fin K_crit.numVars → Fin d |
        (∀ x : Fin K_crit.numVars, σ x ∈ K_crit.domSet d x.val) ∧
          evalMultiLinear d K_crit q_min σ = y} := by
  obtain ⟨hnd_csJ, hweakJ, hgJ, h1cJ, _, hprocJ⟩ := hInv
  have hlocJ := (MultiSortedCSP.isWeakeningOf_spec hweakJ).2.2.2.2.1 hwf hloc
  refine ⟨hemp, fun k => ?_⟩
  have hc : csJ[k] ∈ csJ := List.getElem_mem k.isLt
  obtain ⟨hndC, _, hwfC, _, _, hcritC⟩ := hgJ _ hc
  refine ⟨hndC, hcritC hwfC.1, fun R' hR'sub hRR' => ?_⟩
  have hpos := (greedyWeaken_defectCard_bounds hwf (hgJ _ hc)
    (((MultiSortedCSP.isLocallyNonempty_iff hwfJ).mp hlocJ).2 _ hc)).1
  obtain ⟨σ, ⟨hσd, hσs⟩, hσy⟩ := hprocJ _ hc hpos hy
  refine ⟨σ, ⟨hσd, hσy⟩, hσd, fun j hjk => ?_, ?_⟩
  · have hj_ne : csJ[j] ≠ csJ[k] := fun e => hjk (Fin.ext (hnd_csJ.getElem_inj_iff.mp e))
    exact (hσs csJ[j] (List.mem_eraseDups.mpr (List.mem_append_left _
      (List.mem_filter.mpr ⟨List.getElem_mem j.isLt,
        by simpa only [bne_iff_ne] using hj_ne⟩)))).2
  · have hcov := (greedyWeakenRepl_spec htab hwf hpoly (hgJ _ hc) (h1cJ.2 _ hc) fun i =>
      ((MultiSortedCSP.isLocallyNonempty_iff hwf).mp hloc).1
        ⟨_, hwfC.1 _ (List.getElem_mem i.isLt)⟩).2.2.2.2 σ hσd
    exact Set.mem_sInter.mp (hcov.2.mp fun f hf =>
      hσs f (List.mem_eraseDups.mpr (List.mem_append_right _ hf))) R' ⟨hR'sub, hRR'⟩

/-- Decreasing-`defectCard` greedy weakening specification: starting from `K_crit` failing some
frame point of `B`, `greedyWeaken` produces a duplicate-free critical weakening `J` of `K_crit`
that still fails some frame point of `B`, is cycle-consistent, irreducible, satisfies Condition 3,
is active-connected (via `Soundness.TreeCover.isActiveConnected_of_crucial_box`), and is crucial
for every missed fibre of `B`. -/
public theorem greedyWeaken_spec {d m r_max M : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    {K_crit : MultiSortedCSP} {B : MultiPrimeCoset}
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hrecM : SolverOracleSpec d r_max (M + 1) (max 1 (d ^ r_max)) w recM)
    (hwf : K_crit.WellFormed d) (hloc : K_crit.isLocallyNonempty = true)
    (hcc : K_crit.IsCycleConsistent d) (hirr : K_crit.IsIrreducible d)
    (hnd : ∀ c ∈ K_crit.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max)
    (hcs_nd : K_crit.constraints.Nodup)
    (hpoly : K_crit.HasPolymorphism d w) (hM : MaxDomCard d (M + 2) K_crit)
    (htype4 : ∀ x : Fin K_crit.numVars, (K_crit.domSet d x.val).Nontrivial →
      (K_crit.domWNUAlg d w hw_idem hpoly x).IsBinAbsFree ∧
      (K_crit.domWNUAlg d w hw_idem hpoly x).IsCentralFree ∧
      ∀ (θ : SetRel (K_crit.domSet d x.val) (K_crit.domSet d x.val))
        (hθ : (K_crit.domWNUAlg d w hw_idem hpoly x).IsCong θ),
        θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete)
    (hcond3 : ∀ (x : Fin K_crit.numVars) (a : K_crit.domSet d x.val),
      ∃ σ ∈ K_crit.allCoversSolutionSet d w hw_idem hwf hpoly, σ x = a.val)
    (hcritK : ∀ c ∈ K_crit.constraints, ∀ hc : ∀ x ∈ c.scope, x < K_crit.numVars,
      IdemAlg.IsCriticalRel (c.scopeAlg d K_crit w hw_idem hpoly hc) (c.domRelSet d K_crit))
    (hBwf : B.WellFormed (coordModuli (buildMinLinearQuot d tables K_crit)))
    (hfail : allFramePass recM (buildMinLinearQuot d tables K_crit) B K_crit = false) :
    let q_min := buildMinLinearQuot d tables K_crit
    let J := greedyWeaken d r_max tables recM q_min B K_crit
    ∃ (hwfJ : J.WellFormed d) (hpolyJ : J.HasPolymorphism d w),
      J.IsWeakeningOf d K_crit ∧
      J.isLocallyNonempty = true ∧
      J.IsCycleConsistent d ∧
      J.IsIrreducible d ∧
      (∀ c ∈ J.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max) ∧
      (∀ (x : Fin J.numVars) (a : J.domSet d x.val),
        ∃ σ ∈ J.allCoversSolutionSet d w hw_idem hwfJ hpolyJ, σ x = a.val) ∧
      allFramePass recM q_min B J = false ∧
      (∀ c₁ ∈ J.constraints, ∀ x ∈ c₁.scope, ∀ c₂ ∈ J.constraints, ∀ y ∈ c₂.scope,
        ∃ p : List PathStep, J.IsPath x y p) ∧
      (∀ y ∈ B.toSet (coordModuli q_min),
        let U_y : Set (Fin J.numVars → Fin d) :=
          {σ | (∀ x, σ x ∈ J.domSet d x.val) ∧ evalMultiLinear d J q_min σ = y}
        J.solutionSet d ∩ U_y = ∅ → J.IsCrucialFor d w hw_idem hwfJ hpolyJ U_y) := by
  intro q_min J
  let Inv := greedyWeakenLoopInv r_max tables recM q_min B hw_idem hpoly
  have hwfOf {cs} (hg : ∀ c ∈ cs, greedyWeakenGood r_max hw_idem hpoly c) :
      ({ K_crit with constraints := cs }).WellFormed d :=
    ⟨hwf.1, hwf.2.1, fun c hc => (hg c hc).2.2.1⟩
  have hpolyOf {cs} (hg : ∀ c ∈ cs, greedyWeakenGood r_max hw_idem hpoly c) :
      ({ K_crit with constraints := cs }).HasPolymorphism d w :=
    ⟨hpoly.1, fun c hc => (hg c hc).2.2.2.1⟩
  have hpass (cs : List MultiConstraint) (hg : ∀ c ∈ cs, greedyWeakenGood r_max hw_idem hpoly c) :
      allFramePass recM q_min B { K_crit with constraints := cs } = true ↔
        B.toSet (coordModuli q_min) ⊆ evalMultiLinear d K_crit q_min ''
          ({ K_crit with constraints := cs }).solutionSet d :=
    allFramePass_iff_covers_coset hspec htab hrecM (hwfOf hg)
      (fun c hc => ⟨(hg c hc).1, (hg c hc).2.1⟩) (hpolyOf hg) hM htype4 hBwf
  have hloop : ∀ (n : ℕ) (cs : List MultiConstraint), Inv n cs →
      let P := ((List.range n).reverse.map (· + 1)).foldl
        (greedyWeakenPass d r_max tables recM q_min B) { K_crit with constraints := cs }
      P = { K_crit with constraints := P.constraints } ∧ Inv 0 P.constraints := by
    intro n
    induction n with
    | zero => exact fun _ hI => ⟨rfl, hI⟩
    | succ n ih =>
      intro cs hI
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.foldl_cons]
      have hmk : greedyWeakenPass d r_max tables recM q_min B
          { K_crit with constraints := cs } (n + 1) = { K_crit with constraints :=
            (greedyWeakenPass d r_max tables recM q_min B
              { K_crit with constraints := cs } (n + 1)).constraints } :=
        (greedyWeakenStep_and_pass_header d r_max tables recM q_min B).2.1 _ _
      rw [hmk]
      exact ih _ (greedyWeakenPass_spec htab hwf hloc hpoly hpass hI)
  have hg0 : ∀ c ∈ K_crit.constraints, greedyWeakenGood r_max hw_idem hpoly c := fun c hc =>
    ⟨(hnd c hc).1, (hnd c hc).2, hwf.2.2 c hc, hpoly.2 c hc, fun t ht => (hcc.1.1 c hc t ht).1,
      hcritK c hc⟩
  have hInv0 : Inv (d ^ r_max) K_crit.constraints :=
    ⟨hcs_nd, ⟨rfl, rfl, fun c hc => ⟨c, hc, id, fun _ => rfl, fun _ ht => ht⟩⟩, hg0, hcc.1, hfail,
      fun c hc hlt => absurd (greedyWeaken_defectCard_bounds hwf (hg0 c hc)
        (((MultiSortedCSP.isLocallyNonempty_iff hwf).mp hloc).2 c hc)).2 (not_le_of_gt hlt)⟩
  set csJ := J.constraints
  obtain ⟨hJ_eq, hInvJ⟩ := hloop (d ^ r_max) K_crit.constraints hInv0
  have ⟨_, hweakJ, hgJ, h1cJ, hfailJ, _⟩ := hInvJ
  have hwfJ := hwfOf hgJ
  have hpolyJ := hpolyOf hgJ
  have hconnJ : ∀ c₁ ∈ csJ, ∀ x ∈ c₁.scope, ∀ c₂ ∈ csJ, ∀ z ∈ c₂.scope,
      ∃ p : List PathStep, ({ K_crit with constraints := csJ }).IsPath x z p := by
    obtain ⟨y, hyB, hy_miss⟩ := Set.not_subset.mp fun hs =>
      Bool.false_ne_true (hfailJ.symm.trans ((hpass csJ hgJ).mpr hs))
    exact isActiveConnected_of_crucial_fibre (J := { K_crit with constraints := csJ })
      (fun c hc => ((buildMinLinearQuot_spec htab hpoly htype4).1 c hc).1)
      (isCrucialFor_of_greedyWeakenLoopInv_zero htab hwf hloc hpoly hInvJ hwfJ hpolyJ hyB
        (Set.eq_empty_iff_forall_notMem.mpr fun σ ⟨hσ, _, hσy⟩ => hy_miss ⟨σ, hσ, hσy⟩))
  have hirrJ : ({ K_crit with constraints := csJ }).IsIrreducible d :=
    fun L hwfL ⟨h1, h2, h3⟩ => hirr L hwfL ⟨h1, h2, fun b hb =>
      let ⟨f, hf, i₁, hs₁, hr₁⟩ := h3 b hb
      let ⟨c, hc, i₂, hs₂, hr₂⟩ := hweakJ.2.2 f hf
      ⟨c, hc, i₂ ∘ i₁, fun k => (hs₂ (i₁ k)).trans (hs₁ k), fun t ht => hr₁ _ (hr₂ t ht)⟩⟩
  have hJ_eq' : J = { K_crit with constraints := csJ } := hJ_eq
  rw [hJ_eq']
  exact ⟨hwfJ, hpolyJ, hweakJ, (MultiSortedCSP.isWeakeningOf_spec hweakJ).2.2.2.2.1 hwf hloc,
    (MultiSortedCSP.isWeakeningOf_spec hweakJ).2.2.2.1 h1cJ hcc,
    hirrJ, fun c hc => ⟨(hgJ c hc).1, (hgJ c hc).2.1⟩, fun x a => let ⟨σ, hσ, hσx⟩ := hcond3 x a
      ⟨σ, MultiSortedCSP.allCoversSolutionSet_subset_of_isWeakeningOf hw_idem hwf hpoly hwfJ hpolyJ
        (fun c hc => (hgJ c hc).1) hweakJ ⟨σ, hσ, rfl⟩, hσx⟩,
    hfailJ, hconnJ, fun _ hy =>
      isCrucialFor_of_greedyWeakenLoopInv_zero htab hwf hloc hpoly hInvJ hwfJ hpolyJ hy⟩

/-- Post-weakening origin shift: given `allFramePass recM q_min B J = false`, produces `B_sh`
with identical `toSet` and `sumFinrank` whose origin `B_sh.witnessAssignment` fails in `J`. -/
public theorem shiftOriginToFailingFrame_spec {d m r_max M : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    {J : MultiSortedCSP} {B : MultiPrimeCoset}
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hrecM : SolverOracleSpec d r_max (M + 1) (max 1 (d ^ r_max)) w recM)
    (hwf : J.WellFormed d) (hnd : ∀ c ∈ J.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max)
    (hpoly : J.HasPolymorphism d w) (hM : MaxDomCard d (M + 2) J)
    (htype4 : ∀ x : Fin J.numVars, (J.domSet d x.val).Nontrivial →
      (J.domWNUAlg d w hw_idem hpoly x).IsBinAbsFree ∧
      (J.domWNUAlg d w hw_idem hpoly x).IsCentralFree ∧
      ∀ (θ : SetRel (J.domSet d x.val) (J.domSet d x.val))
        (hθ : (J.domWNUAlg d w hw_idem hpoly x).IsCong θ),
        θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete)
    (hBwf : B.WellFormed (coordModuli (buildMinLinearQuot d tables J)))
    (hBent : cosetEntriesLt d B)
    (hfail : allFramePass recM (buildMinLinearQuot d tables J) B J = false) :
    let q_min := buildMinLinearQuot d tables J
    let B_sh := shiftOriginToFailingFrame recM q_min B J
    B_sh.WellFormed (coordModuli q_min) ∧
    cosetEntriesLt d B_sh ∧
    B_sh.toSet (coordModuli q_min) = B.toSet (coordModuli q_min) ∧
    cosetSumFinrank B_sh = cosetSumFinrank B ∧
    B_sh.witnessAssignment (coordModuli q_min) ∉ evalMultiLinear d J q_min '' J.solutionSet d := by
  intro q_min B_sh
  have hq_valid := (buildMinLinearQuot_spec htab hpoly htype4).1
  have hnot_mem (y : List ℕ) (hy : framePointPasses recM q_min J y = false)
      (z : MultiPrimeAssignment (coordModuli q_min))
      (hz : z = fun k => ((y.getD k.val 0 : ℕ) : ZMod (coordModuli q_min)[k])) :
      z ∉ evalMultiLinear d J q_min '' J.solutionSet d := by
    obtain ⟨hwfY, hndY, hpolyY, hMY, hdefY, hsolY⟩ :=
      restrictToFibre_spec hspec htab hwf hnd hpoly hM htype4 (y := y)
    have hnone : recM (restrictToFibre J q_min y) [] = none := by
      simpa only [framePointPasses, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using hy
    have hemp := (hrecM (restrictToFibre J q_min y) [] hwfY hndY hpolyY hMY hdefY
      (fun _ h => nomatch h)).1
    rw [hnone, MultiPrimeCoset.optToSet] at hemp
    rintro ⟨σ, hσ, hσy⟩
    exact Set.eq_empty_iff_forall_notMem.mp hemp.symm _
      ⟨σ, hsolY.symm ▸ ⟨hσ, hσy.trans hz⟩, rfl⟩
  let findFail := B.blocks.findSome? fun b =>
    (List.range b.coords.length).findSome? fun r =>
      if !framePointPasses recM q_min J (evalFramePoint B b.prime r 1) then
        some (b.prime, r)
      else none
  cases h0 : framePointPasses recM q_min J B.witness with
  | false =>
    have hBsh : B_sh = B := by
      simp only [B_sh, shiftOriginToFailingFrame, h0, Bool.not_false, ↓reduceIte]
    rw [hBsh]
    exact ⟨hBwf, hBent, rfl, rfl, hnot_mem B.witness h0 _ rfl⟩
  | true =>
    have hBsh_def : B_sh = match findFail with
      | none => B
      | some (p, r) => shiftBlockOrigin B p r := by
      simp only [B_sh, shiftOriginToFailingFrame, h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    cases hf : findFail with
    | none =>
      have hfail' : (B.blocks.all fun b =>
          (List.range b.coords.length).all fun r =>
            framePointPasses recM q_min J (evalFramePoint B b.prime r 1)) = false := by
        simpa only [allFramePass, q_min, h0, Bool.true_and] using hfail
      simp only [List.all_eq_false, List.all_eq_true, not_forall, Bool.not_eq_true] at hfail'
      obtain ⟨b, hb, r, hr, hrf⟩ := hfail'
      have hb_none := List.findSome?_eq_none_iff.mp hf b hb
      have hr_none := List.findSome?_eq_none_iff.mp hb_none r hr
      simp only [hrf, Bool.not_false, ↓reduceIte, reduceCtorEq] at hr_none
    | some pr =>
      rcases pr with ⟨p, r⟩
      rw [hBsh_def, hf]
      obtain ⟨_, b, _, hbl, hinner, _⟩ := List.findSome?_eq_some_iff.mp hf
      obtain ⟨_, r', _, _, hite, _⟩ := List.findSome?_eq_some_iff.mp hinner
      have hb : b ∈ B.blocks := hbl ▸ List.mem_append_right _ List.mem_cons_self
      cases hrf : framePointPasses recM q_min J (evalFramePoint B b.prime r' 1) with
      | true =>
        simp only [hrf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hite
      | false =>
        simp only [hrf, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hite
        rcases hite with ⟨rfl, rfl⟩
        have hp_mem : b.prime ∈ coordModuli q_min := by
          rw [← List.mem_dedup, ← hBwf.2.1]
          exact List.mem_map_of_mem hb
        obtain ⟨c, hc, hcp⟩ := List.mem_map.mp hp_mem
        have : NeZero b.prime := ⟨hcp ▸ (hq_valid c hc).2.1.ne_zero⟩
        obtain ⟨h1, h2, h3, h4, h5⟩ := shiftBlockOrigin_spec (p := b.prime) (r := r') hBwf hBent
        exact ⟨h1, h2, h3, h4, hnot_mem (evalFramePoint B b.prime r' 1) hrf _ h5⟩

/-- Affine-frame parameterization mapping coordinate coefficients `a : MultiPrimeAssignment moduli`
to `B.witnessAssignment moduli + ∑_{b, r} a_{b, r} • basis_{b, r}`. -/
public def cosetFrameEmb (moduli : List ℕ) (B : MultiPrimeCoset)
    (a : MultiPrimeAssignment moduli) : MultiPrimeAssignment moduli :=
  B.witnessAssignment moduli +
    ∑ bi : Fin B.blocks.length, ∑ r : Fin B.blocks[bi].coords.length,
      (restrictToCoords moduli B.blocks[bi].prime B.blocks[bi].coords a r).val •
        cosetBasisVec moduli B.blocks[bi] r.val

/-- Blockwise evaluation of `cosetFrameEmb`: restricting `cosetFrameEmb moduli B a` to block `b`
evaluates the affine combination of `b`'s origin and basis rows with coefficients
`restrictToCoords moduli b.prime b.coords a`. -/
public theorem cosetFrameEmb_restrict {moduli : List ℕ} {B : MultiPrimeCoset}
    (hBwf : B.WellFormed moduli) (hne : ∀ k : Fin moduli.length, NeZero moduli[k])
    {b : PrimeCosetBlock} (hb : b ∈ B.blocks) (a : MultiPrimeAssignment moduli) :
    restrictToCoords moduli b.prime b.coords (cosetFrameEmb moduli B a) =
      Cslib.FieldOps.decodeVec (Cslib.FieldOps.zmodBinOps b.prime)
        (Nat.cast : ℕ → ZMod b.prime) b.coords.length b.coset.origin +
      ∑ r : Fin b.coords.length, restrictToCoords moduli b.prime b.coords a r •
        Cslib.FieldOps.decodeVec (Cslib.FieldOps.zmodBinOps b.prime)
          (Nat.cast : ℕ → ZMod b.prime) b.coords.length (b.coset.basis.getD r.val []) := by
  obtain ⟨bi, hbi, rfl⟩ := List.mem_iff_getElem.mp hb
  have hnd := hBwf.2.1 ▸ List.nodup_dedup moduli
  change cosetRestrictHom hBwf hne hb (cosetFrameEmb moduli B a) = _
  rw [cosetFrameEmb, map_add, map_sum,
    show cosetRestrictHom hBwf hne hb (B.witnessAssignment moduli) = _ from
      restrictToCoords_witnessAssignment hBwf hb]
  congr 1
  rw [Fintype.sum_eq_single ⟨bi, hbi⟩ fun bi' hne_b => by
    rw [map_sum]
    exact Finset.sum_eq_zero fun r _ => by
      have hneq : B.blocks[bi] ≠ B.blocks[bi'.val] := fun he => by
        have hinj : (⟨bi'.val, by simpa only [List.length_map] using bi'.isLt⟩ :
            Fin (B.blocks.map (·.prime)).length) =
            ⟨bi, by simpa only [List.length_map] using hbi⟩ :=
          List.nodup_iff_injective_getElem.mp hnd
            (by simpa only [List.getElem_map] using congrArg (·.prime) he.symm)
        exact hne_b (Fin.ext (by
          simpa only [Fin.mk.injEq] using hinj))
      rw [map_nsmul]
      exact smul_eq_zero_of_right _
        ((cosetRestrict_basisVec hBwf hne (List.getElem_mem bi'.isLt) hb r.val).trans
          (ite_eq_right hneq)), map_sum]
  refine Finset.sum_congr rfl fun r _ => funext fun j => ?_
  obtain ⟨hlt, hmk⟩ := hBwf.block_coord_spec hb j
  have : NeZero B.blocks[bi].prime := ⟨hmk ▸ (hne ⟨B.blocks[bi].coords[j.val], hlt⟩).out⟩
  have hcb : cosetRestrictHom hBwf hne hb (cosetBasisVec moduli B.blocks[bi] r.val) = _ :=
    (cosetRestrict_basisVec hBwf hne hb hb r.val).trans (ite_eq_left rfl)
  rw [map_nsmul]
  change ((restrictToCoords moduli B.blocks[bi].prime B.blocks[bi].coords a r).val •
      cosetRestrictHom hBwf hne hb (cosetBasisVec moduli B.blocks[bi] r.val)) j = _
  rw [Pi.smul_apply, hcb]
  simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, ZMod.natCast_zmod_val]

/-- Every element of `B.toSet moduli` lies in the range of `cosetFrameEmb moduli B`, and every
single-block coefficient vector lifts to a `MultiPrimeAssignment moduli` vanishing elsewhere. -/
public theorem exists_cosetFrameEmb_eq {moduli : List ℕ} {B : MultiPrimeCoset}
    (hBwf : B.WellFormed moduli) (hne : ∀ k : Fin moduli.length, NeZero moduli[k]) :
    (∀ y ∈ B.toSet moduli, ∃ a, cosetFrameEmb moduli B a = y) ∧
    (∀ b ∈ B.blocks, ∀ v : Fin b.coords.length → ZMod b.prime,
      ∃ a : MultiPrimeAssignment moduli,
        restrictToCoords moduli b.prime b.coords a = v ∧
        ∀ b' ∈ B.blocks, b' ≠ b → restrictToCoords moduli b'.prime b'.coords a = 0) := by
  constructor
  · intro y hy
    choose coeff hcoeff using fun bi : Fin B.blocks.length => hy _ (List.getElem_mem bi.isLt)
    let a : MultiPrimeAssignment moduli := fun k =>
      match B.blocks.findIdx? fun b => decide (b.prime = moduli[k]) with
      | none => 0
      | some bi =>
        if hbi : bi < B.blocks.length then
          if hpos : B.blocks[bi].coords.idxOf k.val < B.blocks[bi].coords.length then
            ((coeff ⟨bi, hbi⟩ ⟨B.blocks[bi].coords.idxOf k.val, hpos⟩).val : ZMod moduli[k])
          else 0
        else 0
    refine ⟨a, cosetRestrict_ext hBwf hne fun b hb => ?_⟩
    obtain ⟨bi, hbi, rfl⟩ := List.mem_iff_getElem.mp hb
    change restrictToCoords moduli B.blocks[bi].prime B.blocks[bi].coords _ =
      restrictToCoords moduli B.blocks[bi].prime B.blocks[bi].coords _
    rw [cosetFrameEmb_restrict hBwf hne hb, hcoeff ⟨bi, hbi⟩]
    congr 1
    refine Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_
    obtain ⟨hlt, hmk⟩ := hBwf.block_coord_spec hb j
    have hnd := (hBwf.2.2 _ hb).1 ▸ (coordsOf_spec moduli B.blocks[bi].prime).1
    have hnd_p := hBwf.2.1 ▸ List.nodup_dedup moduli
    have hidx_f : B.blocks.findIdx? (fun b => decide (b.prime = moduli[B.blocks[bi].coords[j.val]]))
        = some bi := by
      cases hf : B.blocks.findIdx? (fun b => decide (b.prime = moduli[B.blocks[bi].coords[j.val]]))
      · exact absurd ((List.findIdx?_eq_none_iff.mp hf B.blocks[bi] hb).symm.trans
          (decide_eq_true hmk.symm)) Bool.false_ne_true
      · next bi' =>
        obtain ⟨hbi', hpred, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
        have hinj : (⟨bi', by simpa only [List.length_map] using hbi'⟩ :
            Fin (B.blocks.map (·.prime)).length) =
            ⟨bi, by simpa only [List.length_map] using hbi⟩ :=
          List.nodup_iff_injective_getElem.mp hnd_p
            (by simpa only [List.getElem_map] using (of_decide_eq_true hpred).trans hmk)
        exact congrArg some (congrArg Fin.val hinj)
    have : NeZero (moduli[B.blocks[bi].coords[j.val]]'hlt) := hne ⟨_, hlt⟩
    have : NeZero B.blocks[bi].prime := ⟨hmk ▸ (hne ⟨_, hlt⟩).out⟩
    simp only [restrictToCoords, dite_eq_left hlt, a, Fin.getElem_fin, hidx_f, dite_eq_left hbi,
      hnd.idxOf_getElem j.val j.isLt, dite_eq_left j.isLt, natCast_val_of_eq hmk,
      ZMod.natCast_zmod_val]
  · intro b hb v
    let a : MultiPrimeAssignment moduli := fun k =>
      if hk : b.coords.idxOf k.val < b.coords.length then
        ((v ⟨b.coords.idxOf k.val, hk⟩).val : ZMod moduli[k])
      else 0
    have hnd := (hBwf.2.2 b hb).1 ▸ (coordsOf_spec moduli b.prime).1
    refine ⟨a, funext fun j => ?_, fun b' hb' hne_b => funext fun j => ?_⟩
    · obtain ⟨hlt, hmk⟩ := hBwf.block_coord_spec hb j
      have : NeZero (moduli[b.coords[j.val]]'hlt) := hne ⟨_, hlt⟩
      have : NeZero b.prime := ⟨hmk ▸ (hne ⟨_, hlt⟩).out⟩
      simp only [restrictToCoords, dite_eq_left hlt, a, Fin.getElem_fin,
        hnd.idxOf_getElem j.val j.isLt, dite_eq_left j.isLt, natCast_val_of_eq hmk,
        ZMod.natCast_zmod_val]
    · obtain ⟨hlt, hmk⟩ := hBwf.block_coord_spec hb' j
      have hno : ¬ b.coords.idxOf b'.coords[j.val] < b.coords.length := fun hk => hne_b <|
        hBwf.block_eq_of_mem_coords hb' hb (List.getElem_mem j.isLt)
          (List.idxOf_lt_length_iff.mp hk)
      simp only [restrictToCoords, dite_eq_left hlt, a, Fin.getElem_fin, dite_eq_right hno,
        ZMod.val_zero, Nat.cast_zero, Pi.zero_apply]

/-- Algebraic laws of `cosetFrameEmb`: preservation of coordinatewise `m`-ary sums (when every
modulus divides `m - 1`), origin evaluation, single-axis evaluation, and range membership. -/
public theorem cosetFrameEmb_laws {m : ℕ} [NeZero m] {moduli : List ℕ} {B : MultiPrimeCoset}
    (hBwf : B.WellFormed moduli) (hne : ∀ k : Fin moduli.length, NeZero moduli[k])
    (hdvd : ∀ p ∈ moduli, p ∣ m - 1) :
    cosetFrameEmb moduli B 0 = B.witnessAssignment moduli ∧
    (∀ a, cosetFrameEmb moduli B a ∈ B.toSet moduli) ∧
    (∀ t : Fin m → MultiPrimeAssignment moduli,
      cosetFrameEmb moduli B (fun k => ∑ i : Fin m, t i k) =
        fun k => ∑ i : Fin m, cosetFrameEmb moduli B (t i) k) ∧
    (∀ {b : PrimeCosetBlock} (_ : b ∈ B.blocks) (r : Fin b.coords.length)
      (hlt : b.coords[r.val] < moduli.length) (c : ℕ),
      cosetFrameEmb moduli B
        (Pi.single (⟨b.coords[r.val], hlt⟩ : Fin moduli.length) (c : ZMod moduli[b.coords[r.val]]))
        = B.witnessAssignment moduli + c • cosetBasisVec moduli b r.val) := by
  refine ⟨cosetRestrict_ext hBwf hne fun b hb => ?_,
    fun a b hb => ⟨_, cosetFrameEmb_restrict hBwf hne hb a⟩,
    fun t => cosetRestrict_ext hBwf hne fun b hb => ?_, ?_⟩
  · change restrictToCoords moduli b.prime b.coords _ = restrictToCoords moduli b.prime b.coords _
    rw [cosetFrameEmb_restrict hBwf hne hb, restrictToCoords_witnessAssignment hBwf hb]
    have hz : restrictToCoords moduli b.prime b.coords 0 = 0 :=
      (cosetRestrictHom hBwf hne hb).map_zero
    simp only [hz, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  · have hsum_eq : (fun k => ∑ i : Fin m, t i k) = ∑ i : Fin m, t i :=
      funext fun k => (Finset.sum_apply k Finset.univ t).symm
    have hsum_eq' : (fun k => ∑ i : Fin m, cosetFrameEmb moduli B (t i) k) =
        ∑ i : Fin m, cosetFrameEmb moduli B (t i) :=
      funext fun k => (Finset.sum_apply k Finset.univ _).symm
    rw [hsum_eq, hsum_eq', map_sum]
    change restrictToCoords moduli b.prime b.coords _ =
      ∑ i : Fin m, restrictToCoords moduli b.prime b.coords _
    simp_rw [cosetFrameEmb_restrict hBwf hne hb, Finset.sum_add_distrib]
    have hm1 : ((m : ℕ) : ZMod b.prime) = 1 := by
      have h0 := (ZMod.natCast_eq_zero_iff (m - 1) b.prime).mpr
        (hdvd _ (List.mem_dedup.mp (hBwf.2.1 ▸ List.mem_map_of_mem hb)))
      rwa [Nat.cast_sub NeZero.one_le, Nat.cast_one, sub_eq_zero] at h0
    congr 1
    · funext j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Pi.smul_apply, nsmul_eq_mul,
        hm1, one_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      have := congrFun (map_sum (cosetRestrictHom hBwf hne hb) t Finset.univ) r
      simpa only [cosetRestrictHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Finset.sum_apply] using this
  · intro b hb r hlt c
    refine cosetRestrict_ext hBwf hne fun b' hb' => ?_
    rw [map_add, map_nsmul, cosetRestrict_basisVec hBwf hne hb hb' r.val]
    change restrictToCoords moduli b'.prime b'.coords _ =
      restrictToCoords moduli b'.prime b'.coords _ + _
    rw [cosetFrameEmb_restrict hBwf hne hb', restrictToCoords_witnessAssignment hBwf hb']
    congr 1
    have hnd := (hBwf.2.2 b hb).1 ▸ (coordsOf_spec moduli b.prime).1
    obtain ⟨_, hmk⟩ := hBwf.block_coord_spec hb r
    have : NeZero (moduli[b.coords[r.val]]'hlt) := hne ⟨_, hlt⟩
    have : NeZero b.prime := ⟨hmk ▸ (hne ⟨_, hlt⟩).out⟩
    by_cases he : b' = b
    · subst he
      rw [ite_eq_left rfl, Fintype.sum_eq_single r fun j hj => ?_]
      · funext l
        simp only [restrictToCoords, dite_eq_left hlt, Pi.single_eq_same,
          natCast_val_of_eq hmk, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
      · obtain ⟨hltj, _⟩ := hBwf.block_coord_spec hb' j
        have hneq : (⟨b'.coords[j.val], hltj⟩ : Fin moduli.length) ≠ ⟨b'.coords[r.val], hlt⟩ :=
          fun h => hj (Fin.ext (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
            (a₁ := j) (a₂ := r) (congrArg Fin.val h))))
        simp only [restrictToCoords, dite_eq_left hltj, Pi.single_eq_of_ne hneq, ZMod.val_zero,
          Nat.cast_zero, zero_smul]
    · rw [ite_eq_right he, smul_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      obtain ⟨hltj, hmkj⟩ := hBwf.block_coord_spec hb' j
      have hneq : (⟨b'.coords[j.val], hltj⟩ : Fin moduli.length) ≠ ⟨b.coords[r.val], hlt⟩ :=
        fun h => he <| hBwf.block_eq_of_mem_coords hb' hb (List.getElem_mem j.isLt)
          ((show b'.coords[j.val] = b.coords[r.val] from congrArg Fin.val h) ▸
            List.getElem_mem r.isLt)
      simp only [restrictToCoords, dite_eq_left hltj, Pi.single_eq_of_ne hneq, ZMod.val_zero,
        Nat.cast_zero, zero_smul]


end Cslib.Complexity.FinCSP.ZhukSolver
