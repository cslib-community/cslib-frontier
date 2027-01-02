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

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver.LinearFrame
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver.LinearOps
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import CslibFrontier.Foundations.Data.ZMod.ValEq

/-!
# Step 4 Affine-Frame Linear Loop and Lexicographic `(M, H)` Correctness

Internal correctness module for Step 4 cuts (`case4bCut`, `case4cCut`), `linearLoop`, and the full
lexicographic `(M, H)` induction of `computeLinearImage`, building on `ZhukSolver.LinearFrame`:
1. `case4bCut_spec`: Case 4b hyperplane pivot cutting (via
   `Irreducible.linked_of_failed_active_pin`, `Soundness.soundness_linear_hyperplane`,
   `IsEmptyFullOrCodimOne.nonempty_iff_exists_single`, and `multiPrimePivotCut_spec`).
2. `case4cCut_spec`: Case 4c active-pin shrunk-projection cutting (via `Deficit.image_pinGuard`,
   `multiPrimeAffineHull_spec`, and `MultiPrimeCoset.solveLinear_spec`).
3. `linearStep_spec`, `linearLoop_spec`, `stepBody_spec`, and `computeLinearImage_spec`: complete
   `(M, H)` induction establishing exact quotient-image correctness for
   `computeLinearImage d r_max tables M H`.

## Main definitions

No new public definitions.

## Main results

* `Cslib.Complexity.FinCSP.ZhukSolver.computeLinearImage_spec`

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Complexity.FinCSP.ZhukSolver

open Cslib.Logic Cslib.Logic.Polymorphism
open Cslib.ForMathlib.ZMod (natCast_val_of_eq val_inj_of_eq)


/-- Per-variable minimal linear quotient equivalence transported onto `J.domWNUAlg`. -/
theorem minLinearQuot_coord_equiv {d m r_max : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a} {J : MultiSortedCSP}
    (htab : ValidTemplateTables r_max w hw_idem tables) (hpoly : J.HasPolymorphism d w)
    (x : Fin J.numVars) (hnt : (J.domSet d x.val).Nontrivial)
    (h4 : (J.domWNUAlg d w hw_idem hpoly x).IsBinAbsFree ∧
      (J.domWNUAlg d w hw_idem hpoly x).IsCentralFree ∧
      ∀ (θ : SetRel (J.domSet d x.val) (J.domSet d x.val))
        (hθ : (J.domWNUAlg d w hw_idem hpoly x).IsCong θ),
        θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete) :
    ∃ cs : List (ℕ × List ℕ),
      (match tables.linearTable.lookup (canonDom d (J.domains.getD x.val [])) with
        | none => []
        | some l => l.map fun (p, tbl) => ⟨x.val, p, tbl⟩) =
        (cs.map (fun (p, tbl) => ⟨x.val, p, tbl⟩) : MultiLinearQuot) ∧
      (∀ c ∈ cs, c.1.Prime) ∧
      ∃ e : Quotient (IdemAlg.isCong_minLinearCong (J.domWNUAlg d w hw_idem hpoly x)).setoid ≃
          ∀ j : Fin cs.length, ZMod cs[j].1,
        (∀ a : J.domSet d x.val, ∀ j : Fin cs.length,
          e (Quotient.mk _ a) j = ((cs[j.val].2.getD a.val.val 0 : ℕ) : ZMod cs[j.val].1)) ∧
        (∀ u : Fin m → _,
          e ((IdemAlg.isCong_minLinearCong (J.domWNUAlg d w hw_idem hpoly x)).quotAlg.op
            (IdemAlg.wnuOp m) u) = fun j => ∑ i : Fin m, e (u i) j) := by
  have hsub : (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d (J.domains.getD x.val [])) :=
    fun n f a ha => match n, f with | _, ⟨rfl⟩ => hpoly.1 x.val x.isLt a ha
  have halg := domWNUAlg_eq_subtypeAlg hpoly x hsub
  have h4' := halg.symm ▸ h4
  obtain ⟨cs, hlu, _, hp, e, hev, heo⟩ :=
    (htab.linear_spec (J.domains.getD x.val []) hsub).2 hnt h4'.1 h4'.2.1 h4'.2.2
  have hlift : ∀ {A : IdemAlg (IdemAlg.wnuSig m) (J.domSet d x.val)}
      (_ : hsub.subtypeAlg = A),
      ∃ e' : Quotient (IdemAlg.isCong_minLinearCong A).setoid ≃
          ∀ j : Fin cs.length, ZMod cs[j].1,
        (∀ a : J.domSet d x.val, ∀ j : Fin cs.length,
          e' (Quotient.mk _ a) j = ((cs[j.val].2.getD a.val.val 0 : ℕ) : ZMod cs[j.val].1)) ∧
        (∀ u : Fin m → _,
          e' ((IdemAlg.isCong_minLinearCong A).quotAlg.op (IdemAlg.wnuOp m) u) =
            fun j => ∑ i : Fin m, e' (u i) j)
    | _, rfl => ⟨e, fun a j => by
        have : NeZero cs[j.val].1 := ⟨(hp _ (List.getElem_mem j.isLt)).1.ne_zero⟩
        have hv := hev a j
        simp only [Fin.getElem_fin] at hv
        rw [← hv]
        exact (ZMod.natCast_zmod_val _).symm, heo⟩
  exact ⟨cs, by simp only [hlu], fun c hc => (hp c hc).1, hlift halg⟩

/-- Per-variable lookup block concatenated by `buildMinLinearQuot`. -/
def minLinearQuotBlock (d : ℕ) (tables : TemplateTables) (J : MultiSortedCSP)
    (x : ℕ) : MultiLinearQuot :=
  match tables.linearTable.lookup (canonDom d (J.domains.getD x [])) with
  | none => []
  | some cs => cs.map fun (p, tbl) => ⟨x, p, tbl⟩

/-- Single-coordinate match in `minLinearQuot_pullback_spec`: if `q_min[k]` comes from entry `j`
of `cs` at variable `x` and `evalMultiLinear` agrees at `k`, then `y k` matches the table entry. -/
theorem minLinearQuot_eval_eq_of_val {d : ℕ} {J : MultiSortedCSP} {q_min : MultiLinearQuot}
    {x : Fin J.numVars} {p : ℕ} (hp : p.Prime) {tbl : List ℕ}
    {k : Fin (coordModuli q_min).length}
    (hk : k.val < q_min.length) (hq_k : q_min[k.val]'hk = ⟨x.val, p, tbl⟩)
    {y : MultiPrimeAssignment (coordModuli q_min)} {σ : Fin J.numVars → Fin d} :
    (((tbl.getD (σ x).val 0 : ℕ) : ZMod p) = ((y k).val : ZMod p)) ↔
      evalMultiLinear d J q_min σ k = y k := by
  have hme : (coordModuli q_min)[k] = p := by
    change (q_min.map LinearCoord.prime)[k.val] = _
    rw [List.getElem_map, hq_k]
  have : NeZero (coordModuli q_min)[k] := ⟨hme.symm ▸ hp.ne_zero⟩
  have hvar : (q_min[k.val]'hk).var < J.numVars := by
    rw [hq_k]
    exact x.isLt
  have hσx : σ ⟨(q_min[k.val]'hk).var, hvar⟩ = σ x :=
    congrArg σ (Fin.ext (congrArg LinearCoord.var hq_k))
  refine ⟨fun h => val_inj_of_eq hme ?_, fun h => ?_⟩
  · simp only [evalMultiLinear, dite_eq_left hvar]
    rwa [natCast_val_of_eq hme, hσx, hq_k]
  · rw [← h]
    dsimp only [evalMultiLinear]
    rw [dite_eq_left hvar, natCast_val_of_eq hme, hσx, hq_k]

/-- Pullback isomorphism from `MultiPrimeAssignment (coordModuli (buildMinLinearQuot d tables J))`
to the product of minimal linear congruence quotients of a satisfiable Type-4 instance `J`,
preserving `wnuOp m` on `m`-ary sums and identifying fibres with `evalMultiLinear`. -/
theorem minLinearQuot_pullback_spec {d m r_max : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a} {J : MultiSortedCSP}
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hpoly : J.HasPolymorphism d w)
    (htype4 : ∀ x : Fin J.numVars, (J.domSet d x.val).Nontrivial →
      (J.domWNUAlg d w hw_idem hpoly x).IsBinAbsFree ∧
      (J.domWNUAlg d w hw_idem hpoly x).IsCentralFree ∧
      ∀ (θ : SetRel (J.domSet d x.val) (J.domSet d x.val))
        (hθ : (J.domWNUAlg d w hw_idem hpoly x).IsCong θ),
        θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete)
    (hJne : ∀ x : Fin J.numVars, (J.domSet d x.val).Nonempty) :
    let q_min := buildMinLinearQuot d tables J
    ∃ ψ : MultiPrimeAssignment (coordModuli q_min) → ∀ x : Fin J.numVars,
        Quotient (IdemAlg.isCong_minLinearCong (J.domWNUAlg d w hw_idem hpoly x)).setoid,
      (∀ t : Fin m → MultiPrimeAssignment (coordModuli q_min),
        ψ (fun k => ∑ i : Fin m, t i k) =
          (IdemAlg.pi fun x =>
            (IdemAlg.isCong_minLinearCong (J.domWNUAlg d w hw_idem hpoly x)).quotAlg).op
              (IdemAlg.wnuOp m) (ψ ∘ t)) ∧
      (∀ (y : MultiPrimeAssignment (coordModuli q_min)) (σ : Fin J.numVars → Fin d),
        (∀ x : Fin J.numVars, ∃ hx : σ x ∈ J.domSet d x.val,
          Quotient.mk _ ⟨σ x, hx⟩ = ψ y x) ↔
        (∀ x : Fin J.numVars, σ x ∈ J.domSet d x.val) ∧ evalMultiLinear d J q_min σ = y) := by
  classical
  intro q_min
  let blk := minLinearQuotBlock d tables J
  have hcoord (x : Fin J.numVars) (hnt : (J.domSet d x.val).Nontrivial) :=
    minLinearQuot_coord_equiv htab hpoly x hnt (htype4 x hnt)
  have hblk_idx (x : Fin J.numVars) {cs : List (ℕ × List ℕ)}
      (hb : blk x.val = cs.map (fun (p, tbl) => ⟨x.val, p, tbl⟩)) (j : Fin cs.length) :
      ∃ hk : ((List.range x.val).flatMap blk).length + j.val < q_min.length,
        q_min[((List.range x.val).flatMap blk).length + j.val]'hk =
          ⟨x.val, cs[j.val].1, cs[j.val].2⟩ := by
    have hx' : x.val < (List.range J.numVars).length := by
      simpa only [List.length_range] using x.isLt
    have htake : (List.range J.numVars).take x.val = List.range x.val := by
      simp only [List.take_range, Nat.min_eq_left x.isLt.le]
    have hj' : j.val < (blk (List.range J.numVars)[x.val]).length := by
      simpa only [List.getElem_range, hb, List.length_map] using j.isLt
    have hlt := List.flatMap_prefix_add_lt (List.range J.numVars) blk hx' hj'
    have hget := List.getElem_flatMap_prefix_add (List.range J.numVars) blk hx' hj'
    simp only [htake, List.getElem_range] at hlt hget
    exact ⟨hlt, hget.trans (by simp only [hb, List.getElem_map])⟩
  let ψ_x (x : Fin J.numVars) (y : MultiPrimeAssignment (coordModuli q_min)) :
      Quotient (IdemAlg.isCong_minLinearCong (J.domWNUAlg d w hw_idem hpoly x)).setoid :=
    if hnt : (J.domSet d x.val).Nontrivial then
      let hc := (hcoord x hnt).choose_spec
      hc.2.2.choose.symm fun j =>
        ((y ⟨((List.range x.val).flatMap blk).length + j.val,
          by simpa only [coordModuli, List.length_map] using (hblk_idx x hc.1 j).1⟩).val :
          ZMod (hcoord x hnt).choose[j].1)
    else Quotient.mk _ ⟨(hJne x).choose, (hJne x).choose_spec⟩
  refine ⟨fun y x => ψ_x x y, fun t => funext fun x => ?_, fun y σ => ⟨fun h => ?_, ?_⟩⟩
  · dsimp only [IdemAlg.pi, ψ_x]
    split_ifs with hnt
    · set hc := (hcoord x hnt).choose_spec
      apply hc.2.2.choose.injective
      rw [hc.2.2.choose_spec.2]
      funext j
      obtain ⟨hk, hqe⟩ := hblk_idx x hc.1 j
      have hme : (coordModuli q_min)[((List.range x.val).flatMap blk).length + j.val]'(by
          simpa only [coordModuli, List.length_map] using hk) = (hcoord x hnt).choose[j.val].1 := by
        simp only [coordModuli, List.getElem_map, hqe]
      have : NeZero _ := ⟨hme.symm ▸ (hc.2.1 _ (List.getElem_mem j.isLt)).ne_zero⟩
      simp only [Equiv.apply_symm_apply, Function.comp_apply, dite_eq_left hnt, Fin.getElem_fin]
      have htr : ∀ {p q : ℕ} (_ : p = q) [NeZero p] (f : Fin m → ZMod p),
          ((∑ i : Fin m, f i).val : ZMod q) = ∑ i : Fin m, ((f i).val : ZMod q)
        | _, _, rfl, _, _ => by simp only [ZMod.natCast_zmod_val]
      exact htr hme _
    · have : Subsingleton (J.domSet d x.val) := (Set.not_nontrivial_iff.mp hnt).coe_sort
      exact Subsingleton.elim _ _
  · refine ⟨fun x => (h x).choose, funext fun k => ?_⟩
    have hk : k.val < q_min.length := by simpa only [coordModuli, List.length_map] using k.isLt
    obtain ⟨xv, hx, jv, hj, hkeq⟩ := List.exists_flatMap_prefix_add (List.range J.numVars) blk hk
    rw [List.length_range] at hx
    simp only [List.getElem_range, List.take_range, Nat.min_eq_left hx.le] at hj hkeq
    let x : Fin J.numVars := ⟨xv, hx⟩
    have hnt : (J.domSet d x.val).Nontrivial := by_contra fun hnn => by
      have hsub : (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d (J.domains.getD xv [])) :=
        fun n f a ha => match n, f with | _, ⟨rfl⟩ => hpoly.1 xv hx a ha
      have hlu := (htab.linear_spec (J.domains.getD xv []) hsub).1 (Set.not_nontrivial_iff.mp hnn)
      simp only [blk, minLinearQuotBlock, hlu, List.length_nil, Nat.not_lt_zero] at hj
    have hc := (hcoord x hnt).choose_spec
    have hj' : jv < (hcoord x hnt).choose.length := by
      have hlen : (blk xv).length = (hcoord x hnt).choose.length := by
        rw [show blk xv = _ from hc.1, List.length_map]
      exact hlen ▸ hj
    obtain ⟨hk', hqe⟩ := hblk_idx x hc.1 ⟨jv, hj'⟩
    have hq_k : q_min[k.val]'hk = ⟨xv, (hcoord x hnt).choose[jv].1,
        (hcoord x hnt).choose[jv].2⟩ :=
      (congrArg (fun i : Fin q_min.length => q_min[i])
        (show (⟨k.val, hk⟩ : Fin q_min.length) =
            ⟨((List.range xv).flatMap blk).length + jv, hk'⟩ from Fin.ext hkeq)).trans hqe
    have hqx := congrFun (congrArg hc.2.2.choose (h x).choose_spec) ⟨jv, hj'⟩
    dsimp only [ψ_x] at hqx
    rw [dite_eq_left hnt, Equiv.apply_symm_apply, hc.2.2.choose_spec.1] at hqx
    refine (minLinearQuot_eval_eq_of_val (x := x) (hc.2.1 _ (List.getElem_mem hj')) hk hq_k).mp ?_
    have hy_eq : (y ⟨((List.range xv).flatMap blk).length + jv,
        by simpa only [coordModuli, List.length_map] using hk'⟩).val = (y k).val :=
      congrArg (fun i : Fin (coordModuli q_min).length => (y i).val) (Fin.ext hkeq.symm)
    exact hqx.trans (congrArg Nat.cast hy_eq)
  · rintro ⟨hdom, hev⟩ x
    refine ⟨hdom x, ?_⟩
    dsimp only [ψ_x]
    split_ifs with hnt
    · have hc := (hcoord x hnt).choose_spec
      apply hc.2.2.choose.injective
      rw [Equiv.apply_symm_apply]
      funext j
      obtain ⟨hk, hqe⟩ := hblk_idx x hc.1 j
      rw [hc.2.2.choose_spec.1]
      exact (minLinearQuot_eval_eq_of_val (hc.2.1 _ (List.getElem_mem j.isLt)) hk hqe).mpr
        (congrFun hev _)
    · have : Subsingleton (J.domSet d x.val) := (Set.not_nontrivial_iff.mp hnt).coe_sort
      exact Subsingleton.elim _ _

/-- Single-coordinate inverse-intercept formula in `case4bCut`: searching `1 ≤ c < min p d` for
`γ_j * c = rhs` (`rhs ≠ 0`, `p ≤ d` prime) yields `rhs⁻¹ * γ_j` (or `0` when no `c` matches). -/
theorem case4b_alpha_entry_eq {d p : ℕ} [Fact p.Prime] (hle_d : p ≤ d)
    {test : ℕ → Bool} {g rhs : ZMod p} (hrhs0 : rhs ≠ 0)
    (htest : ∀ c : ℕ, test c = true ↔ g * (c : ZMod p) = rhs) :
    ((match ((List.range (min p d - 1)).map (· + 1)).find? test with
      | none => (Cslib.FieldOps.zmodBinOps p).zero
      | some c => (Cslib.FieldOps.zmodBinOps p).inv c : ℕ) : ZMod p) = rhs⁻¹ * g := by
  cases hf : ((List.range (min p d - 1)).map (· + 1)).find? test with
  | none =>
    rw [(Cslib.FieldOps.zmodBinOps_ringLawful (p := p)).toRing_zero]
    by_cases hg0 : g = 0
    · rw [hg0, mul_zero]
    · let v : ZMod p := g⁻¹ * rhs
      have hv0 : v ≠ 0 := mul_ne_zero (inv_ne_zero hg0) hrhs0
      have hv_pos : 0 < v.val := Nat.pos_of_ne_zero fun h => hv0 ((ZMod.val_eq_zero v).mp h)
      have hv_mem : v.val ∈ (List.range (min p d - 1)).map (· + 1) :=
        List.mem_map.mpr ⟨v.val - 1, List.mem_range.mpr (by have := v.val_lt; omega), by omega⟩
      have hok : test v.val = true := (htest v.val).mpr <| by
        simp only [ZMod.natCast_zmod_val, v, mul_inv_cancel_left₀ hg0]
      exact absurd hok (List.find?_eq_none.mp hf v.val hv_mem)
  | some c =>
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
    have hlt_p : t + 1 < p := by
      have := List.mem_range.mp ht
      omega
    have hc_nz : ((t + 1 : ℕ) : ZMod p) ≠ 0 := fun h =>
      absurd (Nat.le_of_dvd (Nat.succ_pos t) ((ZMod.natCast_eq_zero_iff (t + 1) p).mp h))
        (not_le_of_gt hlt_p)
    have heq := (htest (t + 1)).mp (List.find?_some hf)
    have hg0 : g ≠ 0 := fun h => hrhs0 (by rw [← heq, h, zero_mul])
    rw [(Cslib.FieldOps.zmodBinOps_lawful (p := p)).toField_inv hc_nz, ← heq, mul_inv,
      mul_comm g⁻¹, mul_assoc, inv_mul_cancel₀ hg0, mul_one]

/-- Reindex a single-prime filtered sum over `Fin moduli.length` onto `coordsOf moduli p`. -/
theorem sum_primeBlock_eq_coordsOf {p : ℕ} [NeZero p] {moduli : List ℕ}
    (γ : (k : Fin moduli.length) → moduli[k] = p → ZMod p) (a : MultiPrimeAssignment moduli) :
    let coords := coordsOf moduli p
    (∑ j : Fin coords.length,
        let h := ((coordsOf_spec moduli p).2 coords[j.val]).mp (List.getElem_mem j.isLt)
        γ ⟨coords[j.val], h.1⟩ h.2 * restrictToCoords moduli p coords a j) =
      ∑ k : Fin moduli.length, if hk : moduli[k] = p then γ k hk * (hk ▸ a k) else 0 := by
  intro coords
  have hfilt : (∑ k : Fin moduli.length,
        if hk : moduli[k] = p then γ k hk * (hk ▸ a k) else 0) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin moduli.length => moduli[k] = p),
        if hk : moduli[k] = p then γ k hk * (hk ▸ a k) else 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> rfl
  rw [hfilt]
  refine Finset.sum_nbij (fun j : Fin coords.length =>
      ⟨coords[j.val], (((coordsOf_spec moduli p).2 coords[j.val]).mp (List.getElem_mem j.isLt)).1⟩)
    (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (((coordsOf_spec moduli p).2 coords[j.val]).mp (List.getElem_mem j.isLt)).2⟩)
    (fun _ _ _ _ he => Fin.ext (congrArg Fin.val (List.nodup_iff_injective_getElem.mp
      (coordsOf_spec moduli p).1 (congrArg Fin.val he))))
    (fun k hk => by
      obtain ⟨jv, hj, hje⟩ := List.mem_iff_getElem.mp
        (((coordsOf_spec moduli p).2 k.val).mpr ⟨k.isLt, (Finset.mem_filter.mp hk).2⟩)
      exact ⟨⟨jv, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext hje⟩)
    fun j _ => by
      obtain ⟨hlt, hmj⟩ := ((coordsOf_spec moduli p).2 coords[j.val]).mp (List.getElem_mem j.isLt)
      have htr : ∀ {m₁ : ℕ} (h : m₁ = p) (x : ZMod m₁), (x.val : ZMod p) = h ▸ x
        | _, rfl, _ => ZMod.natCast_zmod_val _
      simp only [Fin.getElem_fin, dite_eq_left hmj, restrictToCoords, dite_eq_left hlt, htr hmj]

/-- Hyperplane coefficient recovery in `case4bCut`: given `IsEmptyFullOrCodimOne S` avoiding `0`
and hitting a nonzero axis vector in block `b₀` at coordinate `r₀`, the inverse-intercept vector
`α` has nonzero `r₀`-th entry and cuts out `S` exactly on `b₀`'s coordinates. -/
theorem case4b_alpha_spec {d : ℕ} {moduli : List ℕ} {B_sh : MultiPrimeCoset}
    (pass : ℕ → ℕ → ℕ → Bool) {S : Set (MultiPrimeAssignment moduli)}
    (hBwf : B_sh.WellFormed moduli) (hmod : ∀ p ∈ moduli, p.Prime ∧ p ≤ d)
    (hS : IsEmptyFullOrCodimOne S) (h0 : (0 : MultiPrimeAssignment moduli) ∉ S)
    (hpass : ∀ {b : PrimeCosetBlock} (_ : b ∈ B_sh.blocks) (j : Fin b.coords.length)
      (hlt : b.coords[j.val] < moduli.length) (c : ℕ),
      pass b.prime j.val c = true ↔
        Pi.single (⟨b.coords[j.val], hlt⟩ : Fin moduli.length) (c : ZMod moduli[b.coords[j.val]])
          ∈ S)
    {b₀ : PrimeCosetBlock} (hb₀ : b₀ ∈ B_sh.blocks) {r₀ c₀ : ℕ}
    (hr₀ : r₀ < b₀.coords.length)
    (hhit₀ : pass b₀.prime r₀ c₀ = true) :
    let ops := Cslib.FieldOps.zmodBinOps b₀.prime
    let α := (List.range b₀.coords.length).map fun j =>
      match ((List.range (min b₀.prime d - 1)).map (· + 1)).find? (pass b₀.prime j) with
      | none => ops.zero
      | some c => ops.inv c
    ((α.getD r₀ 0 : ℕ) : ZMod b₀.prime) ≠ 0 ∧
    ∀ a : MultiPrimeAssignment moduli,
      a ∈ S ↔ (∑ j : Fin b₀.coords.length, ((α.getD j.val 0 : ℕ) : ZMod b₀.prime) *
        restrictToCoords moduli b₀.prime b₀.coords a j) = 1 := by
  have hcoord_j (j : Fin b₀.coords.length) := hBwf.block_coord_spec hb₀ j
  obtain ⟨hltr₀, hmr₀⟩ := hcoord_j ⟨r₀, hr₀⟩
  have hmem₀ := (hpass hb₀ ⟨r₀, hr₀⟩ hltr₀ c₀).mp hhit₀
  rcases hS with rfl | rfl | ⟨p, hp, γ, rhs, _, hiff⟩
  · exact hmem₀.elim
  · exact (h0 trivial).elim
  have : Fact p.Prime := ⟨hp⟩
  have hrhs0 : rhs ≠ 0 := fun hr => h0 <| (hiff 0).mpr <| by
    have hz (k : Fin moduli.length) :
        (if hk : moduli[k] = p then γ k hk * (hk ▸ (0 : MultiPrimeAssignment moduli) k) else 0) =
          0 := by
      split_ifs with hk
      · cases hk
        exact mul_zero _
      · rfl
    simp only [hz, Finset.sum_const_zero, hr]
  have hsingle (j : Fin b₀.coords.length) (c : ℕ) :
      Pi.single (⟨b₀.coords[j.val], (hcoord_j j).1⟩ : Fin moduli.length)
          (c : ZMod (moduli[b₀.coords[j.val]]'(hcoord_j j).1)) ∈ S ↔
        (if h : b₀.prime = p then γ ⟨b₀.coords[j.val], (hcoord_j j).1⟩ ((hcoord_j j).2.trans h) *
          (c : ZMod p) else 0) = rhs := by
    rw [hiff]
    refine Eq.congr_left ((Fintype.sum_eq_single ⟨b₀.coords[j.val], (hcoord_j j).1⟩
        fun k hk => ?_).trans ?_)
    · split_ifs with hkp
      · rw [Pi.single_eq_of_ne hk]
        cases hkp
        exact mul_zero _
      · rfl
    · have htr : ∀ {m₁ : ℕ} (h : m₁ = p) (n : ℕ), (h ▸ (n : ZMod m₁) : ZMod p) = (n : ZMod p)
        | _, rfl, _ => rfl
      split_ifs with h1 h2 h2
      · rw [Pi.single_eq_same, htr h1 c]
      · exact absurd ((hcoord_j j).2.symm.trans h1) h2
      · exact absurd ((hcoord_j j).2.trans h2) h1
      · rfl
  have hbp : b₀.prime = p := by_contra fun hne => by
    have h0' := (hsingle ⟨r₀, hr₀⟩ c₀).mp hmem₀
    simp only [dite_eq_right hne] at h0'
    exact hrhs0 h0'.symm
  have hle_d : b₀.prime ≤ d := (hmod _ (hmr₀ ▸ List.getElem_mem hltr₀)).2
  rcases b₀ with ⟨p₀, coords, cos⟩
  dsimp only at hbp hle_d hcoord_j hsingle hb₀ hr₀ hhit₀ ⊢
  subst hbp
  have hα_eq (j : Fin coords.length) :
      ((((List.range coords.length).map fun i =>
        match ((List.range (min p₀ d - 1)).map (· + 1)).find? (pass p₀ i) with
        | none => (Cslib.FieldOps.zmodBinOps p₀).zero
        | some c => (Cslib.FieldOps.zmodBinOps p₀).inv c).getD j.val 0 : ℕ) : ZMod p₀) =
      rhs⁻¹ * γ ⟨coords[j.val], (hcoord_j j).1⟩ (hcoord_j j).2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt,
      Option.map_some, Option.getD_some]
    exact case4b_alpha_entry_eq hle_d hrhs0 fun c => by
      simpa only [↓reduceDIte] using (hpass hb₀ j (hcoord_j j).1 c).trans (hsingle j c)
  refine ⟨?_, fun a => ?_⟩
  · rw [hα_eq ⟨r₀, hr₀⟩]
    have h0' := (hsingle ⟨r₀, hr₀⟩ c₀).mp ((hpass hb₀ ⟨r₀, hr₀⟩ (hcoord_j ⟨r₀, hr₀⟩).1 c₀).mp hhit₀)
    simp only [↓reduceDIte] at h0'
    exact mul_ne_zero (inv_ne_zero hrhs0) fun h => hrhs0 (by rw [← h0', h, zero_mul])
  · rw [hiff]
    have hbc : coords = coordsOf moduli p₀ := (hBwf.2.2 _ hb₀).1
    dsimp only
    rw [Finset.sum_congr rfl fun j _ => (congrArg (· * _) (hα_eq j)).trans (mul_assoc _ _ _),
      ← Finset.mul_sum]
    have hsum := sum_primeBlock_eq_coordsOf γ a
    dsimp only at hsum
    subst hbc
    rw [hsum]
    exact ⟨fun h => by rw [h, inv_mul_cancel₀ hrhs0], fun h => by
      simpa only [mul_inv_cancel_left₀ hrhs0, mul_one] using congrArg (rhs * ·) h⟩

/-- Empty-search consequence of `IsEmptyFullOrCodimOne`: when `0 ∉ S` and no nonzero single-axis
frame point lies in `S`, `S` is disjoint from the whole coset. -/
theorem case4b_none_empty {d : ℕ} {moduli : List ℕ} {B_sh : MultiPrimeCoset}
    (pass : ℕ → ℕ → ℕ → Bool) {S : Set (MultiPrimeAssignment moduli)}
    (hBwf : B_sh.WellFormed moduli) (hmod : ∀ p ∈ moduli, p.Prime ∧ p ≤ d)
    (hS : IsEmptyFullOrCodimOne S) (h0 : (0 : MultiPrimeAssignment moduli) ∉ S)
    (hpass : ∀ {b : PrimeCosetBlock} (_ : b ∈ B_sh.blocks) (j : Fin b.coords.length)
      (hlt : b.coords[j.val] < moduli.length) (c : ℕ),
      pass b.prime j.val c = true ↔
        Pi.single (⟨b.coords[j.val], hlt⟩ : Fin moduli.length) (c : ZMod moduli[b.coords[j.val]])
          ∈ S)
    (hnone : ∀ b ∈ B_sh.blocks, ∀ j < b.coords.length,
      ∀ c ∈ (List.range (min b.prime d - 1)).map (· + 1), pass b.prime j c = false) :
    ∀ a, a ∉ S := fun a ha => by
  obtain ⟨k, c, hc_nz, hck⟩ := (hS.nonempty_iff_exists_single h0).mp ⟨a, ha⟩
  obtain ⟨b, hb, j, hjk⟩ := hBwf.exists_block_of_coord k
  obtain ⟨hlt, hmk⟩ := hBwf.block_coord_spec hb j
  have hke : (⟨b.coords[j.val], hlt⟩ : Fin moduli.length) = k := Fin.ext hjk
  have hp_d : b.prime ≤ d := (hmod _ (hmk ▸ List.getElem_mem hlt)).2
  have : NeZero moduli[k] := ⟨(hmod _ (List.getElem_mem k.isLt)).1.ne_zero⟩
  have hc_pos : 0 < c.val := Nat.pos_of_ne_zero fun h => hc_nz ((ZMod.val_eq_zero c).mp h)
  have hme_k : moduli[k] = b.prime :=
    (congrArg (fun i : Fin moduli.length => moduli[i]) hke.symm).trans hmk
  have hc_lt : c.val < b.prime := hme_k ▸ c.val_lt
  have hc_mem : c.val ∈ (List.range (min b.prime d - 1)).map (· + 1) :=
    List.mem_map.mpr ⟨c.val - 1, List.mem_range.mpr (by omega), by omega⟩
  have htr : ∀ {i₁ i₂ : Fin moduli.length} (_ : i₁ = i₂) [NeZero moduli[i₂]]
      (x : ZMod moduli[i₂]),
      (Pi.single i₁ (x.val : ZMod moduli[i₁]) : MultiPrimeAssignment moduli) = Pi.single i₂ x
    | _, _, rfl, _, _ => by rw [ZMod.natCast_zmod_val]
  have htrue : pass b.prime j.val c.val = true := (hpass hb j hlt c.val).mpr (htr hke c ▸ hck)
  exact Bool.false_ne_true ((hnone b hb j.val j.isLt c.val hc_mem).symm.trans htrue)

/-- Apply `MultiSortedCSP.soundness_linear_hyperplane` to the feasible frame-parameter set of a
satisfiable active-linked Type-4 instance `J` pulled back along `cosetFrameEmb`. -/
theorem case4b_isEmptyFullOrCodimOne {d m r_max : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {J : MultiSortedCSP} {B_sh : MultiPrimeCoset}
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hwf : J.WellFormed d) (hcc : J.IsCycleConsistent d) (hirr : J.IsIrreducible d)
    (hlink : J.IsActiveLinked d) (hpoly : J.HasPolymorphism d w)
    (htype4 : ∀ x : Fin J.numVars, (J.domSet d x.val).Nontrivial →
      (J.domWNUAlg d w hw_idem hpoly x).IsBinAbsFree ∧
      (J.domWNUAlg d w hw_idem hpoly x).IsCentralFree ∧
      ∀ (θ : SetRel (J.domSet d x.val) (J.domSet d x.val))
        (hθ : (J.domWNUAlg d w hw_idem hpoly x).IsCong θ),
        θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete)
    (hcond3 : ∀ (x : Fin J.numVars) (a : J.domSet d x.val),
      ∃ σ ∈ J.allCoversSolutionSet d w hw_idem hwf hpoly, σ x = a.val)
    (hBwf : B_sh.WellFormed (coordModuli (buildMinLinearQuot d tables J)))
    (hmod : ∀ p ∈ coordModuli (buildMinLinearQuot d tables J), p.Prime ∧ p ∣ m - 1)
    (hcruc : ∀ y ∈ B_sh.toSet (coordModuli (buildMinLinearQuot d tables J)),
      let U_y : Set (Fin J.numVars → Fin d) :=
        {σ | (∀ x, σ x ∈ J.domSet d x.val) ∧
          evalMultiLinear d J (buildMinLinearQuot d tables J) σ = y}
      J.solutionSet d ∩ U_y = ∅ → J.IsCrucialFor d w hw_idem hwf hpoly U_y)
    (hJne : (J.solutionSet d).Nonempty) :
    let q_min := buildMinLinearQuot d tables J
    IsEmptyFullOrCodimOne {a : MultiPrimeAssignment (coordModuli q_min) |
      cosetFrameEmb (coordModuli q_min) B_sh a ∈ evalMultiLinear d J q_min '' J.solutionSet d} := by
  intro q_min
  let moduli := coordModuli q_min
  have hne : ∀ k : Fin moduli.length, NeZero moduli[k] :=
    fun k => ⟨(hmod _ (List.getElem_mem k.isLt)).1.ne_zero⟩
  obtain ⟨ψ, hψ_hom, hψ_fib⟩ := minLinearQuot_pullback_spec htab hpoly htype4 fun x =>
    ⟨hJne.choose x, hJne.choose_spec.1 x⟩
  obtain ⟨_, hmem_emb, hsum_emb, _⟩ := cosetFrameEmb_laws hBwf hne fun p hp => (hmod p hp).2
  have hspec_x (x : Fin J.numVars) :
      (J.domWNUAlg d w hw_idem hpoly x).IsSpecialWNUTerm (IdemAlg.wnuTerm m) :=
    domWNUAlg_eq_subtypeAlg hpoly x
      (fun n f a ha => match n, f with | _, ⟨rfl⟩ => hpoly.1 x.val x.isLt a ha) ▸ hspec.subtype _
  have hBAF (x : Fin J.numVars) : (J.domWNUAlg d w hw_idem hpoly x).IsBinAbsFree := by
    rcases Set.subsingleton_or_nontrivial (J.domSet d x.val) with hss | hnt
    · exact fun B ⟨b, hb⟩ hU _ => hU (Set.eq_univ_of_forall fun y =>
        Subtype.ext (hss y.property b.property) ▸ hb)
    · exact (htype4 x hnt).1
  have hU_eq (a : MultiPrimeAssignment moduli) :
      {σ : Fin J.numVars → Fin d | ∀ x : Fin J.numVars, ∃ hx : σ x ∈ J.domSet d x.val,
        Quotient.mk _ ⟨σ x, hx⟩ = (ψ ∘ cosetFrameEmb moduli B_sh) a x} =
      {σ | (∀ x, σ x ∈ J.domSet d x.val) ∧
        evalMultiLinear d J q_min σ = cosetFrameEmb moduli B_sh a} :=
    Set.ext fun σ => hψ_fib _ σ
  have hraw := J.soundness_linear_hyperplane hw_idem hwf hcc hirr hlink hpoly hspec_x hBAF hcond3
    (q := fun k : Fin moduli.length => moduli[k]) (fun k => (hmod _ (List.getElem_mem k.isLt)).1)
    (ψ ∘ cosetFrameEmb moduli B_sh)
    (fun t => by
      change ψ (cosetFrameEmb moduli B_sh (fun r => ∑ i : Fin m, t i r)) = _
      rw [hsum_emb t]
      exact hψ_hom (cosetFrameEmb moduli B_sh ∘ t))
    (fun a => hU_eq a ▸ hcruc _ (hmem_emb a))
  convert hraw using 1
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.Nonempty, Set.mem_inter_iff]
  exact exists_congr fun σ => ⟨fun ⟨h1, h2⟩ => ⟨h1, (hψ_fib _ σ).mpr ⟨h1.1, h2⟩⟩,
    fun ⟨h1, h2⟩ => ⟨h1, ((hψ_fib _ σ).mp h2).2⟩⟩

/-- Case 4b hyperplane cut correctness: when `J` is active-linked and universally crucial for missed
fibres of `B_sh` with `B_sh.witnessAssignment` excluded, `case4bCut` returns `none` iff
`Sol(J) ∩ B_sh = ∅` and otherwise returns `some B'` containing `π_min(Sol(J)) ∩ B_sh` with
strictly smaller `sumFinrank` (via `MultiSortedCSP.soundness_linear_hyperplane` and
`IsEmptyFullOrCodimOne.nonempty_iff_exists_single`). -/
theorem case4bCut_spec {d m r_max M : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    {J : MultiSortedCSP} {B_sh : MultiPrimeCoset}
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hrecM : SolverOracleSpec d r_max (M + 1) (max 1 (d ^ r_max)) w recM)
    (hwf : J.WellFormed d) (hcc : J.IsCycleConsistent d) (hirr : J.IsIrreducible d)
    (hlink : J.IsActiveLinked d)
    (hnd : ∀ c ∈ J.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max)
    (hpoly : J.HasPolymorphism d w) (hM : MaxDomCard d (M + 2) J)
    (htype4 : ∀ x : Fin J.numVars, (J.domSet d x.val).Nontrivial →
      (J.domWNUAlg d w hw_idem hpoly x).IsBinAbsFree ∧
      (J.domWNUAlg d w hw_idem hpoly x).IsCentralFree ∧
      ∀ (θ : SetRel (J.domSet d x.val) (J.domSet d x.val))
        (hθ : (J.domWNUAlg d w hw_idem hpoly x).IsCong θ),
        θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete)
    (hcond3 : ∀ (x : Fin J.numVars) (a : J.domSet d x.val),
      ∃ σ ∈ J.allCoversSolutionSet d w hw_idem hwf hpoly, σ x = a.val)
    (hBwf : B_sh.WellFormed (coordModuli (buildMinLinearQuot d tables J)))
    (hBent : cosetEntriesLt d B_sh)
    (hcruc : ∀ y ∈ B_sh.toSet (coordModuli (buildMinLinearQuot d tables J)),
      let U_y : Set (Fin J.numVars → Fin d) :=
        {σ | (∀ x, σ x ∈ J.domSet d x.val) ∧
          evalMultiLinear d J (buildMinLinearQuot d tables J) σ = y}
      J.solutionSet d ∩ U_y = ∅ → J.IsCrucialFor d w hw_idem hwf hpoly U_y)
    (h0_miss : B_sh.witnessAssignment (coordModuli (buildMinLinearQuot d tables J)) ∉
      evalMultiLinear d J (buildMinLinearQuot d tables J) '' J.solutionSet d) :
    let q_min := buildMinLinearQuot d tables J
    match case4bCut d recM q_min B_sh J with
    | none =>
      B_sh.toSet (coordModuli q_min) ∩ (evalMultiLinear d J q_min '' J.solutionSet d) = ∅
    | some B' =>
      B'.WellFormed (coordModuli q_min) ∧
      cosetEntriesLt d B' ∧
      cosetSumFinrank B' < cosetSumFinrank B_sh ∧
      B'.toSet (coordModuli q_min) ⊆ B_sh.toSet (coordModuli q_min) ∧
      B_sh.toSet (coordModuli q_min) ∩ (evalMultiLinear d J q_min '' J.solutionSet d) ⊆
        B'.toSet (coordModuli q_min) := by
  intro q_min
  let moduli := coordModuli q_min
  have hpass_y (y : List ℕ) :=
    framePointPasses_iff_mem_image y hspec htab hrecM hwf hnd hpoly hM htype4
  rcases (J.solutionSet d).eq_empty_or_nonempty with hemp | ⟨σ_w, hσ_w⟩
  · have hnone : ∀ b r c,
        framePointPasses recM q_min J (evalFramePoint B_sh b r c) = false := fun b r c =>
      Bool.eq_false_iff.mpr fun h => by
        obtain ⟨σ, hσ, _⟩ := (hpass_y _).mp h
        exact Set.notMem_empty σ (hemp ▸ hσ)
    have hfh : (B_sh.blocks.findSome? fun b => (List.range b.coords.length).findSome? fun r =>
        ((List.range (min b.prime d - 1)).map (· + 1)).findSome? fun c =>
          if framePointPasses recM q_min J (evalFramePoint B_sh b.prime r c) then some (b, r)
          else none) = none := by
      simp only [hnone, Bool.false_eq_true, ↓reduceIte, List.findSome?_eq_none_iff, implies_true]
    simp only [case4bCut, hfh, hemp, Set.image_empty, Set.inter_empty]
  obtain ⟨hq, hdvd_q, _⟩ := buildMinLinearQuot_spec htab hpoly htype4
  have hmod : ∀ p ∈ moduli, p.Prime ∧ p ≤ d ∧ p ∣ m - 1 := fun _ hp => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    exact ⟨(hq c hc).2.1, (hq c hc).2.2.1, hdvd_q c hc⟩
  have hne : ∀ k : Fin moduli.length, NeZero moduli[k] :=
    fun k => ⟨(hmod _ (List.getElem_mem k.isLt)).1.ne_zero⟩
  obtain ⟨h0_emb, hmem_emb, _, hsingle_emb⟩ :=
    cosetFrameEmb_laws hBwf hne fun p hp => (hmod p hp).2.2
  obtain ⟨hsurj_emb, hlift_emb⟩ := exists_cosetFrameEmb_eq hBwf hne
  let S : Set (MultiPrimeAssignment moduli) :=
    {a | cosetFrameEmb moduli B_sh a ∈ evalMultiLinear d J q_min '' J.solutionSet d}
  have hS_hyp : IsEmptyFullOrCodimOne S :=
    case4b_isEmptyFullOrCodimOne hspec htab hwf hcc hirr hlink hpoly htype4 hcond3 hBwf
      (fun p hp => ⟨(hmod p hp).1, (hmod p hp).2.2⟩) hcruc ⟨σ_w, hσ_w⟩
  have h0_not : (0 : MultiPrimeAssignment moduli) ∉ S := fun h => h0_miss (h0_emb ▸ h)
  let pass (p j c : ℕ) : Bool := framePointPasses recM q_min J (evalFramePoint B_sh p j c)
  have hpass_s {b : PrimeCosetBlock} (hb : b ∈ B_sh.blocks) (j : Fin b.coords.length)
      (hlt : b.coords[j.val] < moduli.length) (c : ℕ) :
      pass b.prime j.val c = true ↔
        Pi.single (⟨b.coords[j.val], hlt⟩ : Fin moduli.length) (c : ZMod moduli[b.coords[j.val]])
          ∈ S := by
    have hpy := hpass_y (evalFramePoint B_sh b.prime j.val c)
    dsimp only at hpy
    rw [show pass b.prime j.val c = _ from rfl, hpy,
      evalFramePoint_eq_witness_add hBwf hne hb j.val c, ← hsingle_emb hb j hlt c]
    exact Iff.rfl
  dsimp only [case4bCut]
  cases hf : B_sh.blocks.findSome? (fun b => (List.range b.coords.length).findSome? fun r =>
      ((List.range (min b.prime d - 1)).map (· + 1)).findSome? fun c =>
        if framePointPasses recM q_min J (evalFramePoint B_sh b.prime r c) then some (b, r)
        else none) with
  | none =>
    refine Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hyB, hyI⟩ => ?_
    obtain ⟨a, rfl⟩ := hsurj_emb y hyB
    refine case4b_none_empty pass hBwf (fun p hp => ⟨(hmod p hp).1, (hmod p hp).2.1⟩)
      hS_hyp h0_not hpass_s (fun b hb r hr c hc => Bool.eq_false_iff.mpr fun ht => ?_) a hyI
    have hbn := List.findSome?_eq_none_iff.mp hf b hb
    have hrn := List.findSome?_eq_none_iff.mp hbn r (List.mem_range.mpr hr)
    simpa only [show framePointPasses recM q_min J (evalFramePoint B_sh b.prime r c) = true from ht,
      ↓reduceIte, reduceCtorEq] using List.findSome?_eq_none_iff.mp hrn c hc
  | some pr =>
    rcases pr with ⟨_, _⟩
    obtain ⟨_, b, _, hbl, h1, _⟩ := List.findSome?_eq_some_iff.mp hf
    obtain ⟨_, r, _, hrl, h2, _⟩ := List.findSome?_eq_some_iff.mp h1
    obtain ⟨_, c₀, _, _, h3, _⟩ := List.findSome?_eq_some_iff.mp h2
    have hb : b ∈ B_sh.blocks := hbl ▸ List.mem_append_right _ List.mem_cons_self
    have hr : r < b.coords.length :=
      List.mem_range.mp (hrl ▸ List.mem_append_right _ List.mem_cons_self)
    cases hhp : framePointPasses recM q_min J (evalFramePoint B_sh b.prime r c₀) with
    | false => simp only [hhp, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h3
    | true =>
      simp only [hhp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h3
      rcases h3 with ⟨rfl, rfl⟩
      have hbp_m : b.prime ∈ moduli := List.mem_dedup.mp (hBwf.2.1 ▸ List.mem_map_of_mem hb)
      obtain ⟨hα_nz, hα_iff⟩ := case4b_alpha_spec pass hBwf
        (fun p hp => ⟨(hmod p hp).1, (hmod p hp).2.1⟩) hS_hyp h0_not hpass_s hb hr hhp
      obtain ⟨hwf', hent', hsub', hlt', hmem'⟩ := multiPrimePivotCut_spec (hmod _ hbp_m).1
        hBwf hBent ((hBwf.2.2 b hb).1 ▸ hr) hα_nz
      refine ⟨hwf', hent', hlt' fun hw_in => ?_, hsub', fun y ⟨hyB, hyI⟩ => ?_⟩
      · obtain ⟨_, a₀, ha_sum, ha_eq⟩ := (hmem' b hb rfl _).mp hw_in
        obtain ⟨a, ha_b, ha_o⟩ := hlift_emb b hb a₀
        have hemb_w : cosetFrameEmb moduli B_sh a = B_sh.witnessAssignment moduli :=
          cosetRestrict_ext hBwf hne fun b' hb' => by
            rw [cosetRestrictHom_apply, cosetRestrictHom_apply,
              cosetFrameEmb_restrict hBwf hne hb']
            by_cases he : b' = b
            · subst he
              rw [ha_b, ← ha_eq]
            · rw [ha_o b' hb' he, restrictToCoords_witnessAssignment hBwf hb']
              simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
        exact h0_miss (hemb_w ▸ (hα_iff a).mpr (ha_b ▸ ha_sum))
      · obtain ⟨a, rfl⟩ := hsurj_emb y hyB
        exact (hmem' b hb rfl _).mpr ⟨hmem_emb a, _, (hα_iff a).mp hyI,
          cosetFrameEmb_restrict hBwf hne hb a⟩

/-- Project a `MultiPrimeAssignment (coordModuli q_min)` onto the active coordinate indices
`activeIdx`, casting each residue into the corresponding entry of `activeModuli`. -/
def projActiveCoords (q_min : MultiLinearQuot) (activeIdx : List ℕ)
    (y : MultiPrimeAssignment (coordModuli q_min)) :
    MultiPrimeAssignment (activeIdx.map fun k => (q_min.getD k default).prime) :=
  fun j =>
    let k := activeIdx.getD j.val 0
    if h : k < q_min.length then
      ((y ⟨k, by simpa only [coordModuli, List.length_map] using h⟩).val :
        ZMod (activeIdx.map fun k => (q_min.getD k default).prime)[j])
    else 0

/-- Evaluate `projActiveCoords q_min activeIdx (evalMultiLinear d J q_min σ)` at coordinate `j`
for an in-range prime coordinate `activeIdx[j]`. -/
theorem projActiveCoords_evalMultiLinear {d : ℕ} {J : MultiSortedCSP} {q_min : MultiLinearQuot}
    {activeIdx : List ℕ} (hq : ∀ c ∈ q_min, c.var < J.numVars ∧ c.prime.Prime)
    {j : Fin (activeIdx.map fun k => (q_min.getD k default).prime).length}
    (hk : activeIdx[j.val]'(by simpa only [List.length_map] using j.isLt) < q_min.length)
    (σ : Fin J.numVars → Fin d) :
    projActiveCoords q_min activeIdx (evalMultiLinear d J q_min σ) j =
      (((q_min[activeIdx[j.val]'(by simpa only [List.length_map] using j.isLt)]).table.getD
        (σ ⟨_, (hq _ (List.getElem_mem hk)).1⟩).val 0 : ℕ) :
        ZMod (activeIdx.map fun k => (q_min.getD k default).prime)[j]) := by
  have hj : j.val < activeIdx.length := by simpa only [List.length_map] using j.isLt
  have hkz : activeIdx.getD j.val 0 = activeIdx[j.val] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have hkl : activeIdx[j.val] < (coordModuli q_min).length := by
    simpa only [coordModuli, List.length_map] using hk
  have : NeZero (coordModuli q_min)[activeIdx[j.val]] := by
    simpa only [coordModuli, List.getElem_map] using ⟨(hq _ (List.getElem_mem hk)).2.ne_zero⟩
  have hme : (coordModuli q_min)[activeIdx[j.val]] =
      (activeIdx.map fun k => (q_min.getD k default).prime)[j] := by
    simp only [coordModuli, Fin.getElem_fin, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some]
  simp only [projActiveCoords, evalMultiLinear, Fin.getElem_fin, hkz, dite_eq_left hk,
    dite_eq_left (hq _ (List.getElem_mem hk)).1]
  have hme' : (coordModuli q_min)[activeIdx.getD j.val 0]'(by simpa only [hkz] using hkl) =
      (activeIdx.map fun k => (q_min.getD k default).prime)[j.val] := by
    simpa only [hkz, Fin.getElem_fin] using hme
  have : NeZero ((coordModuli q_min)[activeIdx.getD j.val 0]'(by simpa only [hkz] using hkl)) := by
    simpa only [hkz]
  exact natCast_val_of_eq hme' _

/-- Structural validity of the remapped child quotient `q_a` on `pinChild d J x₀ a activeVars`. -/
theorem case4c_child_quot_valid {d m : ℕ} {w : (Fin m → Fin d) → Fin d}
    {J : MultiSortedCSP} {q_min : MultiLinearQuot} {activeIdx : List ℕ} {x₀ : ℕ} {a : Fin d}
    (hwf : J.WellFormed d) (hq : IsValidLinearQuot d J w q_min)
    (hx₀ : x₀ < J.numVars) (hguard : pinGuard d J x₀ = true) (ha : a ∈ J.domSet d x₀)
    (hact : ∀ k ∈ activeIdx, k < q_min.length ∧
      ∃ c ∈ J.constraints, (q_min.getD k default).var ∈ c.scope) :
    let p := pinChild d J x₀ a.val (activeIdx.map fun k => (q_min.getD k default).var)
    let q_a := (List.range activeIdx.length).map fun j =>
      let c := q_min.getD (activeIdx.getD j 0) default
      ⟨p.2.getD j 0, c.prime, c.table⟩
    IsValidLinearQuot d p.1 w q_a := by
  intro p q_a c hc
  obtain ⟨_, _, hSmem, _, _, _, _, _⟩ :=
    MultiSortedCSP.shrunkSubinstance_spec.{0} d J hwf hx₀ ha
  set S := J.shrunkVars ((J.fixVar x₀ a.val).cycleConsistentClosure d)
  obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hc
  have hj := List.mem_range.mp hjR
  obtain ⟨hk_lt, cs, hcs, hvcs⟩ := hact _ (List.getElem_mem hj)
  have hkc : q_min.getD (activeIdx.getD j 0) default = q_min[activeIdx[j]] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      List.getElem?_eq_getElem hk_lt]
  have hrem : p.2.getD j 0 = S.idxOf (q_min[activeIdx[j]]).var := by
    simp only [p, pinChild, S, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
      List.getElem?_eq_getElem hk_lt]
  have hvS : q_min[activeIdx[j]].var ∈ S := (pinGuard_spec hwf hx₀).mp hguard a ha cs hcs _ (by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt,
      Option.getD_some] using hvcs)
  have hidx : S.idxOf q_min[activeIdx[j]].var < S.length := List.idxOf_lt_length_of_mem hvS
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := hq _ (List.getElem_mem hk_lt)
  refine ⟨hrem ▸ hidx, hkc ▸ h1, hkc ▸ h2, hkc ▸ h3, hkc ▸ h4, fun f hf => ?_⟩
  rw [hkc]
  refine h5 f fun i => ((hSmem _).mp hvS).2.1 ?_
  have hfi := hf i
  dsimp only at hfi
  rw [hrem] at hfi
  have hdi : f i ∈ ((J.fixVar x₀ a.val).cycleConsistentClosure d).domSet d (S[S.idxOf
      q_min[activeIdx[j]].var]) := by
    have hidx' : S.idxOf q_min[activeIdx[j]].var <
        (J.shrunkVars ((J.fixVar x₀ a.val).cycleConsistentClosure d)).length := hidx
    simpa only [p, pinChild, S, MultiSortedCSP.shrunkSubinstance, MultiSortedCSP.projectVars,
      MultiSortedCSP.domSet, domListSet, Set.mem_ofPred_eq, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hidx', Option.map_some, Option.getD_some]
      using hfi
  simpa only [List.getElem_idxOf hidx] using hdi

/-- Single-child oracle specification for `case4cCut`: for each canonical domain value `a` of `x₀`
under `pinGuard d J x₀ = true`, the remapped shrunk-subinstance query `recM J_a q_a` yields a
well-formed coset over `activeModuli` and matches the exact active readout image of
`J_a.solutionSet d`. -/
theorem case4c_child_spec {d m r_max M : ℕ}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    {J : MultiSortedCSP} {q_min : MultiLinearQuot} {activeIdx : List ℕ} {x₀ a : ℕ}
    (hrecM : SolverOracleSpec d r_max (M + 1) (max 1 (d ^ r_max)) w recM)
    (hwf : J.WellFormed d) (hnd : ∀ c ∈ J.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max)
    (hpoly : J.HasPolymorphism d w) (hM : MaxDomCard d (M + 2) J)
    (hq : IsValidLinearQuot d J w q_min) (hx₀ : x₀ < J.numVars) (hguard : pinGuard d J x₀ = true)
    (ha : a ∈ canonDom d (J.domains.getD x₀ []))
    (hact : ∀ k ∈ activeIdx, k < q_min.length ∧
      ∃ c ∈ J.constraints, (q_min.getD k default).var ∈ c.scope) :
    let activeModuli := activeIdx.map fun k => (q_min.getD k default).prime
    let S := J.shrunkVars ((J.fixVar x₀ a).cycleConsistentClosure d)
    let p := pinChild d J x₀ a (activeIdx.map fun k => (q_min.getD k default).var)
    let q_a := (List.range activeIdx.length).map fun j =>
      let c := q_min.getD (activeIdx.getD j 0) default
      ⟨p.2.getD j 0, c.prime, c.table⟩
    (∀ C, recM p.1 q_a = some C → C.WellFormed activeModuli) ∧
    ∀ z : MultiPrimeAssignment activeModuli,
      z ∈ MultiPrimeCoset.optToSet activeModuli (recM p.1 q_a) ↔
        ∃ τ ∈ p.1.solutionSet d, ∀ j : Fin activeModuli.length,
          let c := q_min.getD (activeIdx.getD j.val 0) default
          ∃ hlt : S.idxOf c.var < p.1.numVars,
            ((c.table.getD (τ ⟨S.idxOf c.var, hlt⟩).val 0 : ℕ) : ZMod activeModuli[j]) = z j := by
  intro activeModuli S p q_a
  obtain ⟨ha_lt, ha_dom⟩ := mem_canonDom.mp ha
  obtain ⟨hJwf, _, _, hJlt, _, _, _, hJpoly⟩ :=
    MultiSortedCSP.shrunkSubinstance_spec.{0} d J hwf hx₀ (a := ⟨a, ha_lt⟩) ha_dom
  have hJnd := MultiSortedCSP.shrunkSubinstance_nodup_and_length (d := d) hnd x₀ a
  have hJM : MaxDomCard d (M + 1) p.1 := fun i => Nat.lt_succ_iff.mp <| lt_of_lt_of_le (hJlt i) <|
    hM ⟨_, List.mem_range.mp (List.mem_filter.mp (List.getElem_mem i.isLt)).1⟩
  have hqa_wf := case4c_child_quot_valid hwf hq hx₀ hguard (a := ⟨a, ha_lt⟩) ha_dom hact
  obtain ⟨heq, hsome⟩ := hrecM p.1 q_a hJwf hJnd (hJpoly hw_idem hpoly) hJM
    (Deficit.initial_any fun c' hc' => (hJnd c' hc').2) hqa_wf
  have hmod : coordModuli q_a = activeModuli := List.ext_getElem
    (by simp only [coordModuli, q_a, activeModuli, List.length_map, List.length_range])
    fun j hj _ => by
      have hj' : j < activeIdx.length := by
        simpa only [coordModuli, q_a, List.length_map, List.length_range] using hj
      simp only [coordModuli, q_a, activeModuli, List.getElem_map, List.getElem_range,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
  refine ⟨fun C hC => hmod ▸ (hsome C hC).1, fun z => ?_⟩
  have hqa_j (j : Fin (coordModuli q_a).length) :
      let c := q_min.getD (activeIdx.getD j.val 0) default
      q_a[j.val]'(by simpa only [coordModuli, List.length_map] using j.isLt) =
        ⟨S.idxOf c.var, c.prime, c.table⟩ ∧ S.idxOf c.var < p.1.numVars := by
    have hj' : j.val < activeIdx.length := by
      simpa only [coordModuli, q_a, List.length_map, List.length_range] using j.isLt
    have hrem : p.2.getD j.val 0 = S.idxOf (q_min.getD (activeIdx.getD j.val 0) default).var := by
      simp only [p, pinChild, S, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some]
    have hq_eq : q_a[j.val]'(by simpa only [q_a, List.length_map, List.length_range] using hj') =
        ⟨S.idxOf (q_min.getD (activeIdx.getD j.val 0) default).var,
          (q_min.getD (activeIdx.getD j.val 0) default).prime,
          (q_min.getD (activeIdx.getD j.val 0) default).table⟩ := by
      simp only [q_a, List.getElem_map, List.getElem_range, hrem]
    have hlt := (hqa_wf _ (List.getElem_mem (n := j.val)
      (by simpa only [q_a, List.length_map, List.length_range] using hj'))).1
    rw [hq_eq] at hlt
    exact ⟨hq_eq, hlt⟩
  have hiff : ∀ {m₁ : List ℕ} (hm : m₁ = coordModuli q_a)
      (hres : MultiPrimeCoset.optToSet (coordModuli q_a) (recM p.1 q_a) =
        evalMultiLinear d p.1 q_a '' p.1.solutionSet d)
      (hval : ∀ (τ : Fin p.1.numVars → Fin d) (j : Fin (coordModuli q_a).length),
        let c := q_min.getD (activeIdx.getD j.val 0) default
        ∃ hlt : S.idxOf c.var < p.1.numVars,
          evalMultiLinear d p.1 q_a τ j =
            ((c.table.getD (τ ⟨S.idxOf c.var, hlt⟩).val 0 : ℕ) : ZMod (coordModuli q_a)[j]))
      (w₀ : MultiPrimeAssignment m₁),
      w₀ ∈ MultiPrimeCoset.optToSet m₁ (recM p.1 q_a) ↔
        ∃ τ ∈ p.1.solutionSet d, ∀ j : Fin m₁.length,
          let c := q_min.getD (activeIdx.getD j.val 0) default
          ∃ hlt : S.idxOf c.var < p.1.numVars,
            ((c.table.getD (τ ⟨S.idxOf c.var, hlt⟩).val 0 : ℕ) : ZMod m₁[j]) = w₀ j := by
    rintro _ rfl hres hval w₀
    rw [hres]
    refine exists_congr fun τ => and_congr_right fun _ =>
      ⟨fun h j =>
          let ⟨hlt, hv⟩ := hval τ j
          ⟨hlt, hv ▸ congrFun h j⟩,
        fun h => funext fun j =>
          let ⟨hlt, hv⟩ := hval τ j
          let ⟨_, hw⟩ := h j
          hv.trans hw⟩
  exact hiff hmod.symm heq (fun τ j => let ⟨hq_eq, hlt⟩ := hqa_j j
    ⟨hlt, by simp only [evalMultiLinear, hq_eq, dite_eq_left hlt]⟩) z

/-- Exact union identity for `case4cCut`'s child cosets via `Deficit.image_pinGuard`. -/
theorem case4c_childCosets_union_eq {d m r_max M : ℕ}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    {J : MultiSortedCSP} {q_min : MultiLinearQuot} {activeIdx : List ℕ} {x₀ : ℕ}
    (hrecM : SolverOracleSpec d r_max (M + 1) (max 1 (d ^ r_max)) w recM)
    (hwf : J.WellFormed d) (hloc : J.isLocallyNonempty = true)
    (hnd : ∀ c ∈ J.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max)
    (hpoly : J.HasPolymorphism d w) (hM : MaxDomCard d (M + 2) J)
    (hq : IsValidLinearQuot d J w q_min) (hx₀ : x₀ < J.numVars) (hguard : pinGuard d J x₀ = true)
    (hact : ∀ k ∈ activeIdx, k < q_min.length ∧
      ∃ c ∈ J.constraints, (q_min.getD k default).var ∈ c.scope) :
    let activeModuli := activeIdx.map fun k => (q_min.getD k default).prime
    let childCosets := (canonDom d (J.domains.getD x₀ [])).flatMap fun a =>
      let (J_a, remappedVars) := pinChild d J x₀ a
        (activeIdx.map fun k => (q_min.getD k default).var)
      let q_a := (List.range activeIdx.length).map fun j =>
        let c := q_min.getD (activeIdx.getD j 0) default
        ⟨remappedVars.getD j 0, c.prime, c.table⟩
      match recM J_a q_a with
      | none => []
      | some C_a => [C_a]
    (⋃ C ∈ childCosets, C.toSet activeModuli) =
      (projActiveCoords q_min activeIdx ∘ evalMultiLinear d J q_min) '' J.solutionSet d := by
  intro activeModuli childCosets
  have hget_c (j : ℕ) (hj : j < activeIdx.length) :
      q_min.getD (activeIdx.getD j 0) default =
        q_min[activeIdx[j]]'((hact _ (List.getElem_mem hj)).1) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      List.getElem?_eq_getElem (hact _ (List.getElem_mem hj)).1]
  let v : Fin activeIdx.length → Fin J.numVars := fun j =>
    ⟨(q_min[activeIdx[j.val]]'(hact _ (List.getElem_mem j.isLt)).1).var,
      (hq _ (List.getElem_mem _)).1⟩
  let readout : (Fin activeIdx.length → Fin d) → MultiPrimeAssignment activeModuli := fun f j =>
    let hj : j.val < activeIdx.length := by simpa only [activeModuli, List.length_map] using j.isLt
    (((q_min[activeIdx[j.val]]'(hact _ (List.getElem_mem hj)).1).table.getD (f ⟨j.val, hj⟩).val 0 :
      ℕ) : ZMod activeModuli[j])
  have hread_eq (σ : Fin J.numVars → Fin d) :
      projActiveCoords q_min activeIdx (evalMultiLinear d J q_min σ) = readout (σ ∘ v) :=
    funext fun j => projActiveCoords_evalMultiLinear (fun c hc => ⟨(hq c hc).1, (hq c hc).2.1⟩)
      (hact _ (List.getElem_mem (by simpa only [activeModuli, List.length_map] using j.isLt))).1 σ
  ext z
  simp only [Set.mem_iUnion, exists_prop, childCosets, List.mem_flatMap, Set.mem_image,
    Function.comp_apply, hread_eq]
  rw [image_pinGuard hwf hloc hx₀ hguard v fun j => by
    obtain ⟨c, hc, hv⟩ := (hact _ (List.getElem_mem j.isLt)).2
    exact ⟨c, hc, by simpa only [v, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hact _ (List.getElem_mem j.isLt)).1, Option.getD_some] using hv⟩]
  constructor
  · rintro ⟨C, ⟨a, ha, hCa⟩, hzC⟩
    cases hr : recM _ _ with
    | none =>
      rw [hr] at hCa
      cases hCa
    | some C₀ =>
      rw [hr, List.mem_singleton] at hCa
      obtain ⟨τ, hτ, hval⟩ := ((case4c_child_spec hw_idem hrecM hwf hnd hpoly hM hq hx₀ hguard
        ha hact).2 z).mp (by
          dsimp only
          rw [hr, MultiPrimeCoset.optToSet]
          exact hCa ▸ hzC)
      refine ⟨⟨⟨a, (mem_canonDom.mp ha).1⟩, (mem_canonDom.mp ha).2⟩, τ, hτ, funext fun j => ?_⟩
      obtain ⟨_, he⟩ := hval j
      have hj : j.val < activeIdx.length := by
        simpa only [activeModuli, List.length_map] using j.isLt
      have hc := hget_c j.val hj
      dsimp only [readout, v]
      rw [← he]
      congr 1
      simp only [hc]
      rfl
  · rintro ⟨⟨⟨a, ha_lt⟩, ha_dom⟩, τ, hτ, hz_eq⟩
    have ha := mem_canonDom.mpr ⟨ha_lt, ha_dom⟩
    have hzO := ((case4c_child_spec hw_idem hrecM hwf hnd hpoly hM hq hx₀ hguard ha hact).2 z).mpr
      ⟨τ, hτ, fun j => by
        have hj : j.val < activeIdx.length := by
          simpa only [activeModuli, List.length_map] using j.isLt
        obtain ⟨c, hc, hv⟩ := (hact _ (List.getElem_mem hj)).2
        have hv' : (q_min.getD (activeIdx.getD j.val 0) default).var ∈ c.scope := by
          rw [hget_c j.val hj]
          simpa only [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (hact _ (List.getElem_mem hj)).1, Option.getD_some] using hv
        have hlt : (J.shrunkVars ((J.fixVar x₀ a).cycleConsistentClosure d)).idxOf
            (q_min.getD (activeIdx.getD j.val 0) default).var <
            (J.shrunkSubinstance d x₀ a).numVars :=
          List.idxOf_lt_length_of_mem
            ((pinGuard_spec hwf hx₀).mp hguard ⟨a, ha_lt⟩ ha_dom c hc _ hv')
        dsimp only [pinChild]
        refine ⟨hlt, ?_⟩
        rw [← hz_eq]
        dsimp only [readout, v]
        congr 1
        simp only [hget_c j.val hj]⟩
    cases hr : recM _ _ with
    | none =>
      rw [hr] at hzO
      cases hzO
    | some C₀ =>
      exact ⟨C₀, ⟨a, ha, by
        rw [hr]
        exact List.mem_singleton_self _⟩, by rwa [hr] at hzO⟩

/-- Active-coordinate affine-hull specification for `case4cCut`: `multiPrimeAffineHull` over the
shrunk-pin child cosets computes the exact active projection image of `J.solutionSet d`. -/
theorem case4c_hull_spec {d m r_max M : ℕ}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    {J : MultiSortedCSP} {q_min : MultiLinearQuot} {activeIdx : List ℕ} {x₀ : ℕ}
    (hm : 2 ≤ m) (hrecM : SolverOracleSpec d r_max (M + 1) (max 1 (d ^ r_max)) w recM)
    (hwf : J.WellFormed d) (hloc : J.isLocallyNonempty = true)
    (hnd : ∀ c ∈ J.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max)
    (hpoly : J.HasPolymorphism d w) (hM : MaxDomCard d (M + 2) J)
    (hq : IsValidLinearQuot d J w q_min)
    (hx₀ : x₀ < J.numVars) (hguard : pinGuard d J x₀ = true)
    (hact : ∀ k ∈ activeIdx, k < q_min.length ∧
      ∃ c ∈ J.constraints, (q_min.getD k default).var ∈ c.scope) :
    let activeModuli := activeIdx.map fun k => (q_min.getD k default).prime
    let childCosets := (canonDom d (J.domains.getD x₀ [])).flatMap fun a =>
      let (J_a, remappedVars) := pinChild d J x₀ a
        (activeIdx.map fun k => (q_min.getD k default).var)
      let q_a := (List.range activeIdx.length).map fun j =>
        let c := q_min.getD (activeIdx.getD j 0) default
        ⟨remappedVars.getD j 0, c.prime, c.table⟩
      match recM J_a q_a with
      | none => []
      | some C_a => [C_a]
    MultiPrimeCoset.optToSet activeModuli (multiPrimeAffineHull activeModuli childCosets) =
      (projActiveCoords q_min activeIdx ∘ evalMultiLinear d J q_min) '' J.solutionSet d ∧
    ∀ A_W, multiPrimeAffineHull activeModuli childCosets = some A_W →
      A_W.WellFormed activeModuli := by
  intro activeModuli childCosets
  have hmod_p : ∀ p ∈ activeModuli, p.Prime ∧ p ≤ d := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    have hke : q_min.getD k default = q_min[k]'(hact k hk).1 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hact k hk).1,
        Option.getD_some]
    rw [hke]
    obtain ⟨_, h1, h2, _, _, _⟩ := hq _ (List.getElem_mem _)
    exact ⟨h1, h2⟩
  have hcs_wf : ∀ C ∈ childCosets, C.WellFormed activeModuli := by
    rintro C hC
    obtain ⟨a, ha, hCa⟩ := List.mem_flatMap.mp hC
    dsimp only at hCa
    cases hr : recM _ _ with
    | none =>
      rw [hr] at hCa
      cases hCa
    | some C₀ =>
      rw [hr] at hCa
      exact List.mem_singleton.mp hCa ▸ (case4c_child_spec hw_idem hrecM hwf hnd hpoly hM hq
        hx₀ hguard ha hact).1 C₀ hr
  have hunion := case4c_childCosets_union_eq hw_idem hrecM hwf hloc hnd hpoly hM hq hx₀ hguard hact
  have hclosed : ∀ u : Fin m → MultiPrimeAssignment activeModuli,
      (∀ i, u i ∈ ⋃ C ∈ childCosets, C.toSet activeModuli) →
      (fun j => ∑ i : Fin m, u i j) ∈ ⋃ C ∈ childCosets, C.toSet activeModuli := by
    intro u hu
    rw [hunion] at hu ⊢
    choose σ hσ hsu using hu
    have : NeZero m := ⟨by omega⟩
    obtain ⟨τ, hτ, hτeq⟩ := evalMultiLinear_closed_sum hpoly
      (fun c hc _ => (hq c hc).2.2.2.2.2) (fun i => evalMultiLinear d J q_min (σ i))
      fun i => ⟨σ i, hσ i, rfl⟩
    refine ⟨τ, hτ, funext fun j => ?_⟩
    have hj : j.val < activeIdx.length := by simpa only [activeModuli, List.length_map] using j.isLt
    have hkz : activeIdx.getD j.val 0 = activeIdx[j.val] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have hk : activeIdx.getD j.val 0 < q_min.length := hkz.symm ▸ (hact _ (List.getElem_mem hj)).1
    let idx : Fin (coordModuli q_min).length :=
      ⟨activeIdx.getD j.val 0, by simpa only [coordModuli, List.length_map] using hk⟩
    have : NeZero (coordModuli q_min)[idx] := by
      simpa only [idx, coordModuli, Fin.getElem_fin, List.getElem_map] using
        ⟨(hq _ (List.getElem_mem hk)).2.1.ne_zero⟩
    have hpe : (coordModuli q_min)[idx] = activeModuli[j] := by
      simp only [idx, activeModuli, coordModuli, Fin.getElem_fin, List.getElem_map,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem (hkz ▸ hk), Option.getD_some]
    have htr : ∀ {p₁ p₂ : ℕ} [NeZero p₁] (_ : p₁ = p₂) {x : ZMod p₁} {y : Fin m → ZMod p₁},
        x = ∑ i, y i → (x.val : ZMod p₂) = ∑ i, ((y i).val : ZMod p₂)
      | _, _, _, rfl, _, _, h => by simp only [ZMod.natCast_zmod_val, h]
    simp only [Function.comp_apply, ← hsu, projActiveCoords, dite_eq_left hk]
    exact htr hpe ((congrFun hτeq idx).trans (Finset.sum_apply idx Finset.univ _))
  obtain ⟨heq, hwfA⟩ := multiPrimeAffineHull_spec hm hmod_p hcs_wf hclosed
  exact ⟨heq.trans hunion, fun A hA => (hwfA A hA).1⟩

/-- Well-formedness and block-satisfaction equivalence for lifting `A_W.blocks` from `activeModuli`
back to `coordModuli q_min` along `activeIdx`. -/
theorem case4c_lifted_blocks_spec {q_min : MultiLinearQuot}
    {activeIdx : List ℕ} {Bblks : List PrimeCosetBlock} {A_W : MultiPrimeCoset}
    (hq : ∀ c ∈ q_min, c.prime.Prime) (hact_nd : activeIdx.Nodup)
    (hact_lt : ∀ k ∈ activeIdx, k < q_min.length)
    (hBwf : MultiPrimeCoset.WellFormed (coordModuli q_min) ⟨coordModuli q_min, Bblks⟩)
    (hAwf : A_W.WellFormed (activeIdx.map fun k => (q_min.getD k default).prime)) :
    let activeModuli := activeIdx.map fun k => (q_min.getD k default).prime
    let liftedBlocks := A_W.blocks.map fun b =>
      ⟨b.prime, b.coords.map fun idx => activeIdx.getD idx 0, b.coset⟩
    MultiPrimeInstance.WellFormed ⟨coordModuli q_min, [], Bblks ++ liftedBlocks⟩ ∧
    ∀ y : MultiPrimeAssignment (coordModuli q_min),
      (∀ b ∈ liftedBlocks, b.Holds (coordModuli q_min) y) ↔
        projActiveCoords q_min activeIdx y ∈ A_W.toSet activeModuli := by
  intro activeModuli liftedBlocks
  have hmp : ∀ p ∈ coordModuli q_min, p.Prime := fun _ hp =>
    let ⟨c, hc, h⟩ := List.mem_map.mp hp
    h ▸ hq c hc
  have hidx_eq {idx : ℕ} (hi : idx < activeIdx.length) :
      activeIdx.getD idx 0 = activeIdx[idx] ∧ activeIdx[idx] < q_min.length ∧
      (coordModuli q_min)[activeIdx[idx]]'(by
        simpa only [coordModuli, List.length_map] using hact_lt _ (List.getElem_mem hi)) =
        activeModuli[idx]'(by simpa only [activeModuli, List.length_map] using hi) := by
    have hk := hact_lt _ (List.getElem_mem hi)
    exact ⟨by simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some],
      hk, by simp only [coordModuli, activeModuli, List.getElem_map, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk, Option.getD_some]⟩
  refine ⟨⟨hmp, (fun _ h => nomatch h), fun b hb => ?_⟩, fun y => ?_⟩
  · rcases List.mem_append.mp hb with hbB | hbL
    · obtain ⟨hbc, hbw⟩ := hBwf.2.2 b hbB
      exact ⟨hmp _ (List.mem_dedup.mp (hBwf.2.1 ▸ List.mem_map_of_mem hbB)),
        hbc ▸ (coordsOf_spec _ _).1, fun k hk => ((coordsOf_spec _ _).2 k).mp (hbc ▸ hk), hbw⟩
    · obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hbL
      obtain ⟨hbc, hbw⟩ := hAwf.2.2 b₀ hb₀
      have hcs := coordsOf_spec activeModuli b₀.prime
      have hbp : b₀.prime.Prime := by
        obtain ⟨k, hk, hke⟩ := List.mem_map.mp
          (List.mem_dedup.mp (hAwf.2.1 ▸ List.mem_map_of_mem hb₀))
        rw [← hke, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hact_lt k hk),
          Option.getD_some]
        exact hq _ (List.getElem_mem (hact_lt k hk))
      refine ⟨hbp, List.Nodup.map_on (fun i₁ hi₁ i₂ hi₂ heq => ?_) (hbc ▸ hcs.1), fun k hk => ?_,
        by simpa only [List.length_map] using hbw⟩
      · have h1 : i₁ < activeIdx.length := by
          simpa only [activeModuli, List.length_map] using ((hcs.2 _).mp (hbc ▸ hi₁)).1
        have h2 : i₂ < activeIdx.length := by
          simpa only [activeModuli, List.length_map] using ((hcs.2 _).mp (hbc ▸ hi₂)).1
        rw [(hidx_eq h1).1, (hidx_eq h2).1] at heq
        exact congrArg Fin.val (List.nodup_iff_injective_getElem.mp hact_nd
          (a₁ := ⟨i₁, h1⟩) (a₂ := ⟨i₂, h2⟩) heq)
      · obtain ⟨idx, hi, rfl⟩ := List.mem_map.mp hk
        obtain ⟨hil, hme⟩ := (hcs.2 idx).mp (hbc ▸ hi)
        obtain ⟨hge, hkl, hpe⟩ := hidx_eq (by simpa only [activeModuli, List.length_map] using hil)
        exact ⟨by simpa only [hge, coordModuli, List.length_map] using hkl,
          by simpa only [hge] using hpe.trans hme⟩
  · simp only [liftedBlocks, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      MultiPrimeCoset.toSet, PrimeCosetBlock.Holds, Cslib.FieldOps.AffineCoset.toSet]
    refine forall₂_congr fun b₀ hb₀ => ?_
    obtain ⟨hbc, _⟩ := hAwf.2.2 b₀ hb₀
    have hcs := coordsOf_spec activeModuli b₀.prime
    have hre (r : Fin b₀.coords.length) :
        restrictToCoords (coordModuli q_min) b₀.prime
          (b₀.coords.map fun idx => activeIdx.getD idx 0) y
          ((finCongr (List.length_map _)).symm r) =
        restrictToCoords activeModuli b₀.prime b₀.coords
          (projActiveCoords q_min activeIdx y) r := by
      have hmemr : b₀.coords[r.val] ∈ coordsOf activeModuli b₀.prime := by
        rw [← hbc]
        exact List.getElem_mem r.isLt
      obtain ⟨hil, hme⟩ := (hcs.2 _).mp hmemr
      have hil' : b₀.coords[r.val] < activeIdx.length := by
        simpa only [activeModuli, List.length_map] using hil
      obtain ⟨hge, hkl, hpe⟩ := hidx_eq hil'
      have hkl' : activeIdx[b₀.coords[r.val]] < (coordModuli q_min).length := by
        simpa only [coordModuli, List.length_map] using hkl
      have hkl_m : activeIdx.getD b₀.coords[r.val] 0 < (coordModuli q_min).length := hge ▸ hkl'
      have hkl_q : activeIdx.getD b₀.coords[r.val] 0 < q_min.length := hge ▸ hkl
      have : NeZero activeModuli[b₀.coords[r.val]] := by
        rw [← hpe]
        exact ⟨(hmp _ (List.getElem_mem hkl')).ne_zero⟩
      have hval : ((finCongr (List.length_map (as := b₀.coords)
          (f := fun idx => activeIdx.getD idx 0))).symm r).val = r.val := rfl
      simp only [restrictToCoords, projActiveCoords, hval, List.getElem_map,
        dite_eq_left hkl_m, dite_eq_left hil, dite_eq_left hkl_q, natCast_val_of_eq hme]
      exact congrArg (fun idx : Fin (coordModuli q_min).length => ((y idx).val : ZMod b₀.prime))
        (Fin.ext ((List.getElem_map _).trans rfl))
    let e := finCongr (List.length_map (as := b₀.coords) (f := fun idx => activeIdx.getD idx 0))
    refine ⟨fun ⟨a, ha⟩ => ⟨a ∘ e.symm, funext fun r => ?_⟩,
      fun ⟨a, ha⟩ => ⟨a ∘ e, funext fun r => ?_⟩⟩
    · have h := congrFun ha (e.symm r)
      rw [hre r] at h
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Cslib.FieldOps.decodeVec,
        Function.comp_apply, e, finCongr_symm, finCongr_apply, Fin.val_cast] at h ⊢
      exact h.trans (congrArg _ (Fintype.sum_equiv e _ _ fun c =>
        congrArg (fun x => a x • _) (Fin.ext rfl)))
    · have h := congrFun ha (e r)
      rw [← hre (e r), Equiv.symm_apply_apply] at h
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Cslib.FieldOps.decodeVec,
        Function.comp_apply, e, finCongr_apply, Fin.val_cast] at h ⊢
      exact h.trans (congrArg _ (Fintype.sum_equiv e.symm _ _ fun c =>
        congrArg (fun x => a x • _) (Fin.ext rfl)))

/-- Lifting `A_W`'s active-coordinate blocks back to `B_sh.moduli` and intersecting via
`MultiPrimeCoset.solveLinear` yields `B_sh.toSet ∩ (evalMultiLinear d J q_min '' J.solutionSet d)`
by patching inactive variables from `hBdom`. -/
theorem case4c_lift_solve_spec {d : ℕ} {J : MultiSortedCSP} {q_min : MultiLinearQuot}
    {activeIdx : List ℕ} {B_sh A_W : MultiPrimeCoset}
    (hq : ∀ c ∈ q_min, c.var < J.numVars ∧ c.prime.Prime)
    (hact_nd : activeIdx.Nodup)
    (hact_iff : ∀ k, k ∈ activeIdx ↔
      k < q_min.length ∧ ∃ c ∈ J.constraints, (q_min.getD k default).var ∈ c.scope)
    (hBwf : B_sh.WellFormed (coordModuli q_min))
    (hBdom : B_sh.toSet (coordModuli q_min) ⊆ evalMultiLinear d J q_min ''
      {σ | ∀ x : Fin J.numVars, σ x ∈ J.domSet d x.val})
    (hAwf : A_W.WellFormed (activeIdx.map fun k => (q_min.getD k default).prime))
    (hAeq : A_W.toSet (activeIdx.map fun k => (q_min.getD k default).prime) =
      (projActiveCoords q_min activeIdx ∘ evalMultiLinear d J q_min) '' J.solutionSet d) :
    let liftedBlocks := A_W.blocks.map fun b =>
      ⟨b.prime, b.coords.map fun idx => activeIdx.getD idx 0, b.coset⟩
    MultiPrimeCoset.optToSet (coordModuli q_min)
        (MultiPrimeCoset.solveLinear ⟨B_sh.moduli, [], B_sh.blocks ++ liftedBlocks⟩) =
      B_sh.toSet (coordModuli q_min) ∩ (evalMultiLinear d J q_min '' J.solutionSet d) := by
  let activeModuli := activeIdx.map fun k => (q_min.getD k default).prime
  rcases B_sh with ⟨_, Bblks⟩
  obtain ⟨rfl, hBmap, hBblks⟩ := hBwf
  obtain ⟨hinst_wf, hhold⟩ := case4c_lifted_blocks_spec (fun c hc => (hq c hc).2) hact_nd
    (fun k hk => ((hact_iff k).mp hk).1) ⟨rfl, hBmap, hBblks⟩ hAwf
  dsimp only
  rw [MultiPrimeCoset.solveLinear_spec _ hinst_wf]
  ext y
  simp only [MultiPrimeInstance.solutionSet, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    true_and, List.mem_append, or_imp, forall_and, Set.mem_inter_iff, Set.mem_ofPred_eq,
    MultiPrimeCoset.toSet]
  have hhy : (∀ b ∈ A_W.blocks.map fun b : PrimeCosetBlock =>
      PrimeCosetBlock.mk b.prime (b.coords.map fun idx => activeIdx.getD idx 0) b.coset,
      b.Holds (coordModuli q_min) y) ↔
      projActiveCoords q_min activeIdx y ∈ A_W.toSet activeModuli := hhold y
  rw [hhy, hAeq]
  refine and_congr_right fun hyB => ⟨?_, fun ⟨σ, hσ, h⟩ => ⟨σ, hσ, h ▸ rfl⟩⟩
  rintro ⟨σ₁, hσ₁, hp₁⟩
  obtain ⟨σ₂, hσ₂, hp₂⟩ := hBdom hyB
  let σ : Fin J.numVars → Fin d := fun x =>
    if J.constraints.any (fun c => c.scope.any (· == x.val)) then σ₁ x else σ₂ x
  refine ⟨σ, ⟨fun x => by
    dsimp only [σ]
    split_ifs
    · exact hσ₁.1 x
    · exact hσ₂ x, fun c hc => ?_⟩, funext fun k => ?_⟩
  · obtain ⟨hscope, hrel⟩ := hσ₁.2 c hc
    refine ⟨hscope, ?_⟩
    convert hrel using 1
    funext i
    have hact_x : J.constraints.any (fun c' => c'.scope.any (· == c.scope[i.val])) = true :=
      List.any_eq_true.mpr ⟨c, hc,
        List.any_eq_true.mpr ⟨_, List.getElem_mem i.isLt, beq_self_eq_true _⟩⟩
    simp only [σ, hact_x, ↓reduceIte]
  · have hk : k.val < q_min.length := by simpa only [coordModuli, List.length_map] using k.isLt
    have hvar := (hq _ (List.getElem_mem hk)).1
    by_cases hka : k.val ∈ activeIdx
    · obtain ⟨idx, hi, hik⟩ := List.mem_iff_getElem.mp hka
      obtain ⟨c, hc, hvc⟩ := ((hact_iff k.val).mp hka).2
      have hact_x : J.constraints.any (fun c' => c'.scope.any (· == q_min[k.val].var)) = true :=
        List.any_eq_true.mpr ⟨c, hc, List.any_eq_true.mpr ⟨_, by
          simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
            Option.getD_some] using hvc, beq_self_eq_true _⟩⟩
      have hge : activeIdx.getD idx 0 = k.val := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hik]
      have hpk : (coordModuli q_min)[k] = q_min[k.val].prime := List.getElem_map LinearCoord.prime
      have hpe : (coordModuli q_min)[k] =
          activeModuli[idx]'(by simpa only [activeModuli, List.length_map] using hi) := by
        rw [hpk]
        simp only [activeModuli, List.getElem_map, hik, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hk, Option.getD_some]
      have : NeZero (coordModuli q_min)[k] :=
        hpk ▸ ⟨(hq _ (List.getElem_mem hk)).2.ne_zero⟩
      have hv := congrFun hp₁ ⟨idx, by simpa only [activeModuli, List.length_map] using hi⟩
      have hfv : (⟨activeIdx.getD idx 0, by simpa only [hge] using k.isLt⟩ :
          Fin (coordModuli q_min).length) = k := Fin.ext hge
      dsimp only [Function.comp_apply, projActiveCoords] at hv
      rw [dite_eq_left (hge ▸ hk), dite_eq_left (hge ▸ hk)] at hv
      have hsub_i : ∀ i : Fin (coordModuli q_min).length,
          ((evalMultiLinear d J q_min σ₁ i).val : ZMod (activeModuli[idx]'(by
            simpa only [activeModuli, List.length_map] using hi))) =
            ((y i).val : ZMod (activeModuli[idx]'(by
              simpa only [activeModuli, List.length_map] using hi))) → i = k →
          ((evalMultiLinear d J q_min σ₁ k).val : ZMod (activeModuli[idx]'(by
            simpa only [activeModuli, List.length_map] using hi))) =
            ((y k).val : ZMod (activeModuli[idx]'(by
              simpa only [activeModuli, List.length_map] using hi)))
        | _, heq, rfl => heq
      have hv' := hsub_i _ hv hfv
      simp only [evalMultiLinear, dite_eq_left hvar] at hv'
      simp only [evalMultiLinear, dite_eq_left hvar, σ, hact_x, ↓reduceIte]
      exact val_inj_of_eq hpe hv'
    · have hin : J.constraints.any (fun c' => c'.scope.any (· == q_min[k.val].var)) = false := by
        rw [List.any_eq_false]
        intro c hc h
        obtain ⟨u, hu, heq⟩ := List.any_eq_true.mp h
        exact hka ((hact_iff k.val).mpr ⟨hk, c, hc, by
          simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
            ← beq_iff_eq.mp heq] using hu⟩)
      rw [← hp₂]
      simp only [evalMultiLinear, dite_eq_left hvar, σ, hin, Bool.false_eq_true, ↓reduceIte]

/-- Case 4c active-pin cut correctness: when `pinGuard d J x₀ = true` and `B_sh` enforces
per-variable unary domain images with `B_sh.witnessAssignment` excluded from `π_min(Sol(J))`,
`case4cCut` computes the exact active-coordinate union hull via `Deficit.image_pinGuard` and
intersects it with `B_sh` via `MultiPrimeCoset.solveLinear`, strictly dropping `sumFinrank`. -/
theorem case4cCut_spec {d m r_max M : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    {J : MultiSortedCSP} {B_sh : MultiPrimeCoset} {x₀ : ℕ}
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hrecM : SolverOracleSpec d r_max (M + 1) (max 1 (d ^ r_max)) w recM)
    (hwf : J.WellFormed d) (hloc : J.isLocallyNonempty = true)
    (hnd : ∀ c ∈ J.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max)
    (hpoly : J.HasPolymorphism d w) (hM : MaxDomCard d (M + 2) J)
    (htype4 : ∀ x : Fin J.numVars, (J.domSet d x.val).Nontrivial →
      (J.domWNUAlg d w hw_idem hpoly x).IsBinAbsFree ∧
      (J.domWNUAlg d w hw_idem hpoly x).IsCentralFree ∧
      ∀ (θ : SetRel (J.domSet d x.val) (J.domSet d x.val))
        (hθ : (J.domWNUAlg d w hw_idem hpoly x).IsCong θ),
        θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete)
    (hx₀ : x₀ < J.numVars) (hguard : pinGuard d J x₀ = true)
    (hBwf : B_sh.WellFormed (coordModuli (buildMinLinearQuot d tables J)))
    (hBdom : B_sh.toSet (coordModuli (buildMinLinearQuot d tables J)) ⊆
      evalMultiLinear d J (buildMinLinearQuot d tables J) ''
        {σ | ∀ x : Fin J.numVars, σ x ∈ J.domSet d x.val})
    (h0_miss : B_sh.witnessAssignment (coordModuli (buildMinLinearQuot d tables J)) ∉
      evalMultiLinear d J (buildMinLinearQuot d tables J) '' J.solutionSet d) :
    let q_min := buildMinLinearQuot d tables J
    match case4cCut d recM q_min B_sh J x₀ with
    | none =>
      B_sh.toSet (coordModuli q_min) ∩ (evalMultiLinear d J q_min '' J.solutionSet d) = ∅
    | some B' =>
      B'.WellFormed (coordModuli q_min) ∧
      cosetEntriesLt d B' ∧
      cosetSumFinrank B' < cosetSumFinrank B_sh ∧
      B'.toSet (coordModuli q_min) ⊆ B_sh.toSet (coordModuli q_min) ∧
      B_sh.toSet (coordModuli q_min) ∩ (evalMultiLinear d J q_min '' J.solutionSet d) ⊆
        B'.toSet (coordModuli q_min) := by
  intro q_min
  obtain ⟨hq, _, _⟩ := buildMinLinearQuot_spec htab hpoly htype4
  set activeIdx := (List.range q_min.length).filter fun k =>
    J.constraints.any fun c => c.scope.any (· == (q_min.getD k default).var)
  have hact_nd : activeIdx.Nodup := List.nodup_range.filter _
  have hact_iff (k : ℕ) : k ∈ activeIdx ↔
      k < q_min.length ∧ ∃ c ∈ J.constraints, (q_min.getD k default).var ∈ c.scope := by
    simp only [activeIdx, List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq,
      exists_eq_right]
  obtain ⟨hhull_eq, hhull_wf⟩ := case4c_hull_spec hw_idem hspec.1.1 hrecM hwf hloc hnd hpoly hM
    hq hx₀ hguard fun k hk => (hact_iff k).mp hk
  dsimp only [case4cCut]
  generalize hA : multiPrimeAffineHull _ _ = hullRes
  have hAeq : multiPrimeAffineHull (activeIdx.map fun k => (q_min.getD k default).prime)
      ((canonDom d (J.domains.getD x₀ [])).flatMap fun a =>
        let (J_a, remappedVars) := pinChild d J x₀ a
          (activeIdx.map fun k => (q_min.getD k default).var)
        let q_a := (List.range activeIdx.length).map fun j =>
          let c := q_min.getD (activeIdx.getD j 0) default
          ⟨remappedVars.getD j 0, c.prime, c.table⟩
        match recM J_a q_a with
        | none => []
        | some C_a => [C_a]) = hullRes := hA
  cases hullRes with
  | none =>
    rw [hAeq, MultiPrimeCoset.optToSet] at hhull_eq
    refine Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, σ, hσ, _⟩ => ?_
    exact (show projActiveCoords q_min activeIdx (evalMultiLinear d J q_min σ) ∈ (∅ : Set _) from
      hhull_eq ▸ ⟨σ, hσ, rfl⟩)
  | some A_W =>
    rw [hAeq, MultiPrimeCoset.optToSet] at hhull_eq
    dsimp only
    have hsolve := case4c_lift_solve_spec (fun c hc => ⟨(hq c hc).1, (hq c hc).2.1⟩) hact_nd
      hact_iff hBwf hBdom (hhull_wf A_W hAeq) hhull_eq
    dsimp only at hsolve
    generalize hres : MultiPrimeCoset.solveLinear _ = solveRes
    have hres_eq : MultiPrimeCoset.solveLinear ⟨B_sh.moduli, [], B_sh.blocks ++ A_W.blocks.map
        fun b => ⟨b.prime, b.coords.map fun idx => activeIdx.getD idx 0, b.coset⟩⟩ =
        solveRes := hres
    cases solveRes with
    | none =>
      rw [hres_eq, MultiPrimeCoset.optToSet] at hsolve
      exact hsolve.symm
    | some B' =>
      rw [hres_eq, MultiPrimeCoset.optToSet] at hsolve
      have hB'wf : B'.WellFormed (coordModuli q_min) :=
        hBwf.1 ▸ MultiPrimeCoset.wellFormed_solveLinear _ hres_eq
      have hmod : ∀ p ∈ B_sh.moduli, p - 1 + 1 ≤ d := fun _ hp => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (hBwf.1 ▸ hp)
        have := (hq c hc).2.1.pos
        have := (hq c hc).2.2.1
        omega
      have hprime : ∀ p ∈ coordModuli q_min, p.Prime := fun _ hp =>
        let ⟨c, hc, h⟩ := List.mem_map.mp hp
        h ▸ (hq c hc).2.1
      have hB'sub : B'.toSet (coordModuli q_min) ⊆ B_sh.toSet (coordModuli q_min) :=
        hsolve ▸ Set.inter_subset_left
      exact ⟨hB'wf, cosetEntriesLt_solveLinear hmod hres_eq,
        cosetSumFinrank_lt_of_ssubset hprime hB'wf hBwf ⟨hB'sub, fun h =>
          h0_miss (hsolve ▸ h (MultiPrimeCoset.witnessAssignment_mem hBwf)).2⟩,
        hB'sub, hsolve.symm.subset⟩

/-- Single-round invariant of `linearStep`: maintains `π_min(Sol(K_crit)) ⊆ B.toSet`, and either
marks `done` (when `B.toSet = π_min(Sol(K_crit))`), returns `none` (when `Sol(K_crit) = ∅`), or
strictly decreases `B.sumFinrank`. -/
theorem linearStep_spec {d m r_max M : ℕ} [NeZero m]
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
    (hBent : cosetEntriesLt d B)
    (hBdom : B.toSet (coordModuli (buildMinLinearQuot d tables K_crit)) ⊆
      evalMultiLinear d K_crit (buildMinLinearQuot d tables K_crit) ''
        {σ | ∀ x : Fin K_crit.numVars, σ x ∈ K_crit.domSet d x.val})
    (hBsup : evalMultiLinear d K_crit (buildMinLinearQuot d tables K_crit) ''
      K_crit.solutionSet d ⊆ B.toSet (coordModuli (buildMinLinearQuot d tables K_crit))) :
    let q_min := buildMinLinearQuot d tables K_crit
    match linearStep d r_max tables recM K_crit q_min (some (false, B)) with
    | none => K_crit.solutionSet d = ∅
    | some (true, B') =>
      B'.WellFormed (coordModuli q_min) ∧ cosetEntriesLt d B' ∧
      B'.toSet (coordModuli q_min) = evalMultiLinear d K_crit q_min '' K_crit.solutionSet d
    | some (false, B') =>
      B'.WellFormed (coordModuli q_min) ∧ cosetEntriesLt d B' ∧
      cosetSumFinrank B' < cosetSumFinrank B ∧
      B'.toSet (coordModuli q_min) ⊆ B.toSet (coordModuli q_min) ∧
      evalMultiLinear d K_crit q_min '' K_crit.solutionSet d ⊆ B'.toSet (coordModuli q_min) := by
  intro q_min
  cases hpass : allFramePass recM q_min B K_crit with
  | true =>
    simp only [linearStep, hpass, ↓reduceIte]
    have hsub := (allFramePass_iff_covers_coset hspec htab hrecM hwf hnd hpoly hM htype4 hBwf).mp
      hpass
    exact ⟨hBwf, hBent, Set.Subset.antisymm hsub hBsup⟩
  | false =>
    simp only [linearStep, hpass, Bool.false_eq_true, ↓reduceIte]
    have hgw := greedyWeaken_spec hspec htab hrecM hwf hloc hcc hirr hnd hcs_nd hpoly hM htype4
      hcond3 hcritK hBwf hpass
    dsimp only at hgw
    generalize greedyWeaken d r_max tables recM (buildMinLinearQuot d tables K_crit) B K_crit = J
      at hgw ⊢
    obtain ⟨hwfJ, hpolyJ, hweakJ, hlocJ, hccJ, hirrJ, hndJ, hcond3J, hfailJ, hconnJ, hcrucJ⟩ := hgw
    rcases J with ⟨nvJ, domsJ, csJ⟩
    have hsol_sub := (MultiSortedCSP.isWeakeningOf_spec hweakJ).2.1
    obtain ⟨hnumJ, hdomJ, _⟩ := hweakJ
    dsimp only at hnumJ hdomJ
    subst hnumJ hdomJ
    let J : MultiSortedCSP := ⟨K_crit.numVars, K_crit.domains, csJ⟩
    obtain ⟨hBsh_wf, hBsh_ent, hBsh_eq, hBsh_fr, h0_miss⟩ :=
      shiftOriginToFailingFrame_spec hspec htab hrecM hwfJ hndJ hpolyJ hM htype4 hBwf hBent hfailJ
    set B_sh := shiftOriginToFailingFrame recM q_min B J
    let ms := coordModuli q_min
    let Im := evalMultiLinear d K_crit q_min
    have hBsh_sup : Im '' K_crit.solutionSet d ⊆ B_sh.toSet ms := hBsh_eq.symm ▸ hBsup
    have hBsh_dom : B_sh.toSet ms ⊆
        evalMultiLinear d J q_min '' {σ | ∀ x : Fin K_crit.numVars, σ x ∈ K_crit.domSet d x.val} :=
      hBsh_eq.symm ▸ hBdom
    have h4b (hlink : J.IsActiveLinked d) :=
      case4bCut_spec hspec htab hrecM hwfJ hccJ hirrJ hlink hndJ hpolyJ hM htype4 hcond3J
        hBsh_wf hBsh_ent (fun y hy => hcrucJ y (hBsh_eq ▸ hy)) h0_miss
    have hsplit {r : Option MultiPrimeCoset}
        (h : match r with
          | none => B_sh.toSet ms ∩ (Im '' J.solutionSet d) = ∅
          | some B' => B'.WellFormed ms ∧ cosetEntriesLt d B' ∧
            cosetSumFinrank B' < cosetSumFinrank B_sh ∧ B'.toSet ms ⊆ B_sh.toSet ms ∧
            B_sh.toSet ms ∩ (Im '' J.solutionSet d) ⊆ B'.toSet ms) :
        (r = none → K_crit.solutionSet d = ∅) ∧
        (∀ B', r = some B' → B'.WellFormed ms ∧ cosetEntriesLt d B' ∧
          cosetSumFinrank B' < cosetSumFinrank B ∧ B'.toSet ms ⊆ B.toSet ms ∧
          Im '' K_crit.solutionSet d ⊆ B'.toSet ms) := by
      cases r with
      | none => exact ⟨(fun _ => Set.eq_empty_iff_forall_notMem.mpr fun σ hσ =>
          Set.eq_empty_iff_forall_notMem.mp h _ ⟨hBsh_sup ⟨σ, hσ, rfl⟩, ⟨σ, hsol_sub σ hσ, rfl⟩⟩),
          fun _ hr => nomatch hr⟩
      | some B' =>
        refine ⟨(fun hr => nomatch hr), fun _ hr => ?_⟩
        cases hr
        exact ⟨h.1, h.2.1, hBsh_fr ▸ h.2.2.1, hBsh_eq ▸ h.2.2.2.1,
          (Set.subset_inter hBsh_sup (Set.image_mono fun σ hσ => hsol_sub σ hσ)).trans h.2.2.2.2⟩
    dsimp only at ⊢
    cases hact : csJ.findSome? fun c => c.scope.head? with
    | none =>
      have hs := hsplit (h4b ⟨hconnJ, fun c hc x hx => absurd
        (List.head?_eq_none_iff.mp (List.findSome?_eq_none_iff.mp hact c hc) ▸ hx)
        List.not_mem_nil⟩)
      cases hres : case4bCut d recM q_min B_sh J with
      | none => exact hs.1 hres
      | some B' => exact hs.2 B' hres
    | some x₀ =>
      obtain ⟨c₀, hc₀, hhd⟩ := List.exists_of_findSome?_eq_some hact
      have hx₀ : x₀ ∈ c₀.scope := List.mem_of_mem_head? hhd
      have hx₀_lt : x₀ < K_crit.numVars := (hwfJ.2.2 c₀ hc₀).1 x₀ hx₀
      dsimp only
      split_ifs with hguard
      · have hs := hsplit (case4cCut_spec hspec htab hrecM hwfJ hlocJ hndJ hpolyJ hM htype4
          hx₀_lt hguard hBsh_wf hBsh_dom h0_miss)
        cases hres : case4cCut d recM q_min B_sh J x₀ with
        | none => exact hs.1 hres
        | some B' => exact hs.2 B' hres
      · have hs := hsplit (h4b ⟨hconnJ, MultiSortedCSP.linked_of_failed_active_pin hwfJ hccJ.1
          hconnJ hc₀ hx₀ fun hall => hguard ((pinGuard_spec hwfJ hx₀_lt).mpr hall)⟩)
        cases hres : case4bCut d recM q_min B_sh J with
        | none => exact hs.1 hres
        | some B' => exact hs.2 B' hres

/-- Exactness of `linearLoop` on an `OuterFixedPoint` critical decomposition `K_crit`. -/
theorem linearLoop_spec {d m r_max M H : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    {K K_fin : MultiSortedCSP} {q : MultiLinearQuot}
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hrecM : SolverOracleSpec d r_max (M + 1) (max 1 (d ^ r_max)) w recM)
    (hq : IsValidLinearQuot d K_fin w q)
    (hfp : OuterFixedPoint r_max (M + 2) (H + 1) tables w hw_idem K K_fin q) :
    let res := linearLoop d r_max tables recM (critDecomposeCSP d r_max tables K_fin) q
    MultiPrimeCoset.optToSet (coordModuli q) res =
      evalMultiLinear d K_fin q '' K_fin.solutionSet d ∧
    ∀ C, res = some C → C.WellFormed (coordModuli q) ∧ cosetEntriesLt d C := by
  dsimp only [linearLoop]
  set K_crit := critDecomposeCSP d r_max tables K_fin
  set q_min := buildMinLinearQuot d tables K_crit
  set f := linearStep d r_max tables recM K_crit q_min
  obtain ⟨hwfC, hpolyC, _, _, hweakC, hsolC, hccC, hirrC, hndC, hcond3C⟩ := hfp.cond3
  have hlocC := (MultiSortedCSP.isWeakeningOf_spec hweakC).2.2.2.2.1 hfp.wf hfp.loc
  obtain ⟨hqmin, _, hmin⟩ := buildMinLinearQuot_spec htab hpolyC hfp.type4
  let ms := coordModuli q_min
  let Im := evalMultiLinear d K_crit q_min
  let DomIm := Im '' {σ | ∀ x : Fin K_crit.numVars, σ x ∈ K_crit.domSet d x.val}
  let I₀ : MultiSortedCSP := ⟨K_crit.numVars, K_crit.domains, []⟩
  have h0_eq : quotientSolutionSet d I₀ q_min = DomIm :=
    (solveMultiLinear_spec (I := I₀) hspec.1.1 ⟨hwfC.1, hwfC.2.1, fun _ h => by cases h⟩
      (fun _ h => by cases h) (fun _ h => by cases h) ⟨hpolyC.1, fun _ h => by cases h⟩
      hqmin).1.symm.trans (solveMultiLinear_empty_constraints_spec hspec.1.1 hwfC hpolyC hqmin).1
  have hsol_sub : Im '' K_crit.solutionSet d ⊆ quotientSolutionSet d K_crit q_min := by
    rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨(h0_eq.symm.subset ⟨σ, hσ.1, rfl⟩).1, fun c hc =>
      ⟨fun i => σ ⟨c.scope[i.val], (hσ.2 c hc).1 i⟩, (hσ.2 c hc).2, fun i k hvar => ?_⟩⟩
    have hlt : (q_min[k.val]'(by simpa only [coordModuli, List.length_map] using k.isLt)).var <
        K_crit.numVars := hvar ▸ (hσ.2 c hc).1 i
    dsimp only [Im, evalMultiLinear]
    rw [dite_eq_left hlt, show (⟨_, hlt⟩ : Fin K_crit.numVars) =
      ⟨c.scope[i.val], (hσ.2 c hc).1 i⟩ from Fin.ext hvar]
  have hnone (he : K_crit.solutionSet d = ∅) :
      evalMultiLinear d K_fin q '' K_fin.solutionSet d = ∅ :=
    Set.image_eq_empty.mpr (hsolC.symm.trans he)
  have hsm := solveMultiLinear_spec (I := K_crit) hspec.1.1 hwfC (fun c hc => (hndC c hc).1)
    (fun c hc t ht => (hccC.1.1 c hc t ht).1) hpolyC hqmin
  cases hres : solveMultiLinear K_crit q_min with
  | none =>
    rw [hres, MultiPrimeCoset.optToSet] at hsm
    dsimp only
    exact ⟨(hnone (Set.image_eq_empty.mp
      (Set.subset_empty_iff.mp (hsm.1.symm ▸ hsol_sub)))).symm, fun _ h => nomatch h⟩
  | some B₀ =>
    rw [hres, MultiPrimeCoset.optToSet] at hsm
    obtain ⟨hB₀wf, hB₀ent, hB₀fr⟩ := hsm.2 B₀ rfl
    have hiter : ∀ k B,
        (B.WellFormed ms ∧ cosetEntriesLt d B ∧ B.toSet ms ⊆ DomIm ∧
          Im '' K_crit.solutionSet d ⊆ B.toSet ms) → cosetSumFinrank B < k →
        match f^[k] (some (false, B)) with
        | none => K_crit.solutionSet d = ∅
        | some (true, B') =>
          B'.WellFormed ms ∧ cosetEntriesLt d B' ∧ B'.toSet ms = Im '' K_crit.solutionSet d
        | some (false, _) => False := by
      intro k B hB hlt
      induction k generalizing B with
      | zero => exact absurd hlt (Nat.not_lt_zero _)
      | succ k ih =>
        rw [Function.iterate_succ_apply]
        have hstep := linearStep_spec (K_crit := K_crit) hspec htab hrecM hwfC hlocC hccC hirrC
          hndC List.nodup_eraseDups hpolyC hfp.maxDom hfp.type4 hcond3C
          (fun c hc => ((critDecomposeCSP_spec htab hfp.wf hfp.poly hfp.nodup_ar
            hfp.cc.1).2.2.2.2.2 c hc).2.2) hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
        dsimp only at hstep
        rw [show linearStep d r_max tables recM K_crit
          (buildMinLinearQuot d tables K_crit) (some (false, B)) = f (some (false, B))
          from rfl] at hstep
        cases hs : f (some (false, B)) with
        | none =>
          rw [hs] at hstep
          exact (Function.iterate_fixed (f := f) (x := none) rfl k).symm ▸ hstep
        | some p =>
          rw [hs] at hstep
          rcases p with ⟨done, B'⟩
          cases done
          · exact ih B' ⟨hstep.1, hstep.2.1, hstep.2.2.2.1.trans hB.2.2.1, hstep.2.2.2.2⟩
              (Nat.lt_of_lt_of_le hstep.2.2.1 (Nat.le_of_lt_succ hlt))
          · exact (Function.iterate_fixed (f := f) (x := some (true, B')) rfl k).symm ▸ hstep
    have hfin := hiter (q_min.length + 1) B₀
      ⟨hB₀wf, hB₀ent, fun y hy => h0_eq ▸ ⟨(hsm.1 ▸ hy).1, fun _ h => by cases h⟩,
        hsm.1.symm ▸ hsol_sub⟩ (Nat.lt_succ_of_le hB₀fr)
    dsimp only
    cases hst : f^[q_min.length + 1] (some (false, B₀)) with
    | none =>
      rw [hst] at hfin
      exact ⟨(hnone hfin).symm, fun _ h => nomatch h⟩
    | some p =>
      rw [hst] at hfin
      rcases p with ⟨done, B'⟩
      cases done
      · exact False.elim hfin
      · obtain ⟨C, hproj, hCwf, hCent, hCeq⟩ :=
          multiPrimeLinearProject_spec hw_idem hspec.1.1 hpolyC hqmin
            (fun x hnt a b h => (hmin x hnt a b).mp h) hq hfin.1 hfin.2.2
        dsimp only
        rw [hproj]
        exact ⟨hCeq.trans (congrArg (evalMultiLinear d K_fin q '' ·) hsolC),
          fun _ hC => Option.some.inj hC ▸ ⟨hCwf, hCent⟩⟩

/-- Exactness of `stepBody` given lower-rank recursive oracles `recM` and `recH`. -/
theorem stepBody_spec {d m r_max M H : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {recM recH : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hrecM : SolverOracleSpec d r_max (M + 1) (max 1 (d ^ r_max)) w recM)
    (hrecH : SolverOracleSpec d r_max (M + 2) H w recH) :
    SolverOracleSpec d r_max (M + 2) (H + 1) w (stepBody d r_max tables recM recH) := by
  intro K q hwf hnd hpoly hM hH hq
  have hout := outerLoop_spec hspec htab hrecM hrecH hwf hnd hpoly hM hH hq
  dsimp only [stepBody]
  cases ho : outerLoop d r_max tables recM recH K with
  | none =>
    rw [ho] at hout
    refine ⟨?_, fun _ hC => nomatch hC⟩
    rw [hout, Set.image_empty]
    rfl
  | some K_fin =>
    rw [ho] at hout
    obtain ⟨hnum, hdom, hwfF, hndF, hpolyF, hlocF, hMF, hHF, hprojF, hcase⟩ := hout
    have hqF : IsValidLinearQuot d K_fin w q := fun c hc =>
      let ⟨h1, h2, h3, h4, h5, h6⟩ := hq c hc
      ⟨hnum.symm ▸ h1, h2, h3, h4, h5, fun a ha => h6 a fun k => hdom _ (ha k)⟩
    simp only [hlocF, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hfull : isAllFull d r_max K_fin = true
    · simp only [hfull, ↓reduceIte]
      have hbase := baseCase_computeLinearImage_spec hspec.1.1 hwfF (fun c hc => (hndF c hc).2)
        hpolyF hMF hHF hqF (Or.inr (Or.inr (Or.inr hfull)))
      simpa only [hlocF, hfull, Bool.and_self, ↓reduceIte, hprojF] using hbase
    · have hfullF : isAllFull d r_max K_fin = false := Bool.eq_false_of_not_eq_true hfull
      simp only [hfullF, Bool.false_eq_true, ↓reduceIte]
      rcases hcase with hfull' | hfp
      · exact absurd hfull' hfull
      · obtain ⟨h1, h2⟩ := linearLoop_spec hspec htab hrecM hqF hfp
        exact ⟨h1.trans hprojF, h2⟩

/-- Exactness of `computeLinearImage d r_max tables M H` for all `(M, H)` by nested induction on
`(M, H)` (from `baseCase_computeLinearImage_spec` and `stepBody_spec`). -/
public theorem computeLinearImage_spec {d m r_max : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (htab : ValidTemplateTables r_max w hw_idem tables) :
    ∀ M H : ℕ, SolverOracleSpec d r_max M H w (computeLinearImage d r_max tables M H) := by
  intro M
  induction M with
  | zero =>
    intro H K q hwf hnd hpoly hM hH hq
    simp only [computeLinearImage]
    exact baseCase_computeLinearImage_spec hspec.1.1 hwf (fun c hc => (hnd c hc).2) hpoly hM hH hq
      (Or.inr (Or.inl (Nat.zero_le 1)))
  | succ M ihM =>
    cases M with
    | zero =>
      intro H K q hwf hnd hpoly hM hH hq
      simp only [Nat.zero_add, computeLinearImage]
      exact baseCase_computeLinearImage_spec hspec.1.1 hwf (fun c hc => (hnd c hc).2) hpoly hM hH hq
        (Or.inr (Or.inl le_rfl))
    | succ M' =>
      intro H
      induction H with
      | zero =>
        intro K q hwf hnd hpoly hM hH hq
        simp only [Nat.add_assoc, computeLinearImage]
        exact baseCase_computeLinearImage_spec hspec.1.1 hwf (fun c hc => (hnd c hc).2) hpoly hM hH
          hq (Or.inr (Or.inr (Or.inl rfl)))
      | succ H' ihH =>
        intro K q hwf hnd hpoly hM hH hq
        rw [show M' + 1 + 1 = M' + 2 from rfl, computeLinearImage]
        by_cases hloc : K.isLocallyNonempty = false
        · have h := baseCase_computeLinearImage_spec (M := M' + 2) (H := H' + 1) hspec.1.1 hwf
            (fun c hc => (hnd c hc).2) hpoly hM hH hq (Or.inl hloc)
          simpa only [hloc, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using h
        · have hlocT : K.isLocallyNonempty = true := Bool.eq_true_of_not_eq_false hloc
          by_cases hfull : isAllFull d r_max K = true
          · have h := baseCase_computeLinearImage_spec (M := M' + 2) (H := H' + 1) hspec.1.1 hwf
              (fun c hc => (hnd c hc).2) hpoly hM hH hq (Or.inr (Or.inr (Or.inr hfull)))
            simpa only [hlocT, Bool.not_true, Bool.false_eq_true, Bool.true_and, ↓reduceIte,
              hfull] using h
          · have hfullF : isAllFull d r_max K = false := Bool.eq_false_of_not_eq_true hfull
            simp only [hlocT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfullF]
            exact stepBody_spec hspec htab (ihM (max 1 (d ^ r_max))) ihH K q hwf hnd hpoly hM hH hq


end Cslib.Complexity.FinCSP.ZhukSolver
