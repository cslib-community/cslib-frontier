/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ExpandedCovering
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.NonlinearStrategy.ArcClosure
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.Covers
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.Expanded
public import CslibFrontier.Logics.Polymorphism.StrongSubalgTypes.Basic

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.BridgeLemma
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.Replica
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.TreeCover

/-!
# Critical Weakening Families, PC Box Obstruction, and Crucial Union

Internal support module shared by `Soundness.MainInduction` and `Soundness.PCSoundness`:
1. `CritWeakening` and `SolvesRelaxed`: critical weakening records and single-constraint
   `uniqueCover` relaxation witnesses.
2. `no_pc_box_linear_weakening`: refutes a subdirect connected linear-type weakening that is
   feasible in a global strong box `D` yet crucial in the arc-consistency closure of a box
   obtained by simultaneous polynomially complete steps from `D`.
3. `subcase2_exists_crucial_union`: constructs the disjoint union with universal blocking trees
   and extracts a crucial expanded covering `M` whose constraints either originate from an `Ω`
   summand or are supported on a spliceable covering tree.
4. `bridge_of_dividing_box_step`: telescopes a dividing linear congruence `σ` across a subset
   `Vz ⊆ SK⁻¹(z)` of a subdirect expanded covering and transports the resulting congruence bridge
   across a permuted constraint copy back to `I`.
5. `exists_bridge_to_active_root`: constructs a congruence bridge and witnessing path in `I` from
   a dividing fibre step to an active coordinate of a subdirect connected linear-type critical
   weakening that loses feasibility on closing the fibre.

## Main definitions

* `Cslib.Complexity.FinCSP.CritWeakening`
* `Cslib.Complexity.FinCSP.SolvesRelaxed`

## Main results

* `Cslib.Complexity.FinCSP.no_pc_box_linear_weakening`
* `Cslib.Complexity.FinCSP.subcase2_exists_crucial_union`
* `Cslib.Complexity.FinCSP.bridge_of_dividing_box_step`
* `Cslib.Complexity.FinCSP.exists_bridge_to_active_root`

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.Polymorphism Cslib.Logic.Polymorphism.IdemAlg

public section

/-- A critical weakening of `I` used in the covering family `Ω` (`exists_omega_family`): same
variables and domains as `I`, duplicate-free critical constraints, well-formed, `w`-invariant, and
1-consistent. -/
structure CritWeakening {m : ℕ} [NeZero m] (d : ℕ) (I : MultiSortedCSP)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a) where
  /-- Constraint list of the weakening. -/
  cs : List MultiConstraint
  /-- Underlying `MultiSortedCSP` with the same `numVars` and `domains` as `I`. -/
  toCSP : MultiSortedCSP := ⟨I.numVars, I.domains, cs⟩
  /-- `toCSP` matches `⟨I.numVars, I.domains, cs⟩`. -/
  eq_mk : toCSP = ⟨I.numVars, I.domains, cs⟩
  /-- Well-formedness of `toCSP`. -/
  wf : toCSP.WellFormed d
  /-- Polymorphism invariance of `toCSP`. -/
  poly : toCSP.HasPolymorphism d w
  /-- 1-consistency of `toCSP`. -/
  oneC : toCSP.Is1Consistent d
  /-- `toCSP` is a constraint weakening of `I`. -/
  weak : toCSP.IsWeakeningOf d I
  /-- Every constraint has duplicate-free scope and is critical. -/
  crit : ∀ k : Fin toCSP.constraints.length,
    let c := toCSP.constraints[k]
    c.scope.Nodup ∧
    IsCriticalRel (c.scopeAlg d toCSP w hw_idem poly (wf.2.2 c (List.getElem_mem k.isLt)).1)
      (c.domRelSet d toCSP)

/-- Single-constraint `uniqueCover` relaxation predicate on a `CritWeakening`: `σ` satisfies every
constraint `j ≠ k` and satisfies `uniqueCover` at `k`. -/
@[expose] def SolvesRelaxed {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    (J : CritWeakening d I w hw_idem) (k : Fin J.toCSP.constraints.length)
    (σ : Fin I.numVars → Fin d) : Prop :=
  ∃ hdom : ∀ x : Fin J.toCSP.numVars, σ (x.cast J.weak.1) ∈ J.toCSP.domSet d x.val,
    (∀ j : Fin J.toCSP.constraints.length, j ≠ k →
      let c := J.toCSP.constraints[j]
      let hc := (J.wf.2.2 c (List.getElem_mem j.isLt)).1
      (fun i : Fin c.scope.length =>
        σ (Fin.cast J.weak.1 ⟨c.scope[i.val], hc _ (List.getElem_mem i.isLt)⟩)) ∈ c.relSet d) ∧
    let c := J.toCSP.constraints[k]
    let hc := (J.wf.2.2 c (List.getElem_mem k.isLt)).1
    (fun i : Fin c.scope.length =>
      ⟨σ (Fin.cast J.weak.1 ⟨c.scope[i.val], hc _ (List.getElem_mem i.isLt)⟩), hdom _⟩) ∈
      c.uniqueCover d J.toCSP w hw_idem J.poly hc

end

/-! ### PC box obstruction for subdirect connected linear-type weakenings -/

/-- Deduplicate the distinguished `J'`-constraint copy `c₀` to index `0` of `K₀` and lift a
`uniqueCover`-relaxed solution of `J'` in `D_bot` to a split-cover witness on `K`. -/
theorem dedup_bot_constraint_split {d m : ℕ} [NeZero m] {J J' K₀ : MultiSortedCSP}
    (hweak : J'.IsWeakeningOf d J)
    {SK : Fin K₀.numVars → Fin J.numVars} {ιJ' : Fin J'.numVars → Fin K₀.numVars}
    {T : Fin J.numVars → MultiSortedCSP}
    {ιT : ∀ y : Fin J'.numVars, Fin (T (y.cast hweak.1)).numVars → Fin K₀.numVars}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    {hwfJ' : J'.WellFormed d} {hpolyJ' : J'.HasPolymorphism d w}
    (hwfK₀ : K₀.WellFormed d) (hpolyK₀ : K₀.HasPolymorphism d w)
    (heK₀ : IsExpandedCovering d K₀ J SK)
    (hSKJ : ∀ y, SK (ιJ' y) = y.cast hweak.1)
    {D_bot : Fin J.numVars → Set (Fin d)} (hDbot : IsOneConsistentFamily d J D_bot)
    (hliftK₀ : ∀ τ : Fin J'.numVars → Fin d, (∀ y, τ y ∈ D_bot (y.cast hweak.1)) →
      ∃ σ : Fin K₀.numVars → Fin d, σ ∘ ιJ' = τ ∧
        (∀ y, (σ ∘ ιT y) ∈ (T (y.cast hweak.1)).solutionSet d) ∧ ∀ z, σ z ∈ D_bot (SK z))
    (hK₀cases : ∀ c ∈ K₀.constraints,
      (∃ cJ ∈ J'.constraints, ∃ hlen : c.scope.length = cJ.scope.length,
        (∀ i : Fin cJ.scope.length, ∃ h : cJ.scope[i.val] < J'.numVars,
          c.scope[i.val]'(by omega) = (ιJ' ⟨cJ.scope[i.val], h⟩).val) ∧
        ∀ t : Fin cJ.scope.length → Fin d,
          t ∈ cJ.relSet d ↔ (fun i : Fin c.scope.length => t (i.cast hlen)) ∈ c.relSet d) ∨
      ∃ y : Fin J'.numVars,
        (∀ i : Fin c.scope.length, ∃ h : c.scope[i.val] < K₀.numVars,
          ∃ v : Fin (T (y.cast hweak.1)).numVars, ιT y v = ⟨c.scope[i.val], h⟩) ∧
        ∀ σ : Fin K₀.numVars → Fin d, (σ ∘ ιT y) ∈ (T (y.cast hweak.1)).solutionSet d →
          ∃ h : ∀ i : Fin c.scope.length, c.scope[i.val] < K₀.numVars,
            (fun i : Fin c.scope.length => σ ⟨c.scope[i.val], h i⟩) ∈ c.relSet d)
    (hcr : J'.IsCrucialFor d w hw_idem hwfJ' hpolyJ' {τ | ∀ v, τ v ∈ D_bot (v.cast hweak.1)})
    (hconn : IsConnectedLinearType J' w hw_idem hwfJ' hpolyJ')
    (k₀' : Fin J'.constraints.length) (i₀' : Fin J'.constraints[k₀'].scope.length)
    (c₀ : MultiConstraint) (hc₀K₀ : c₀ ∈ K₀.constraints)
    (hlen₀ : c₀.scope.length = J'.constraints[k₀'].scope.length)
    (hsc₀ : ∀ i : Fin J'.constraints[k₀'].scope.length,
      ∃ h : J'.constraints[k₀'].scope[i.val] < J'.numVars,
        c₀.scope[i.val]'(by omega) = (ιJ' ⟨J'.constraints[k₀'].scope[i.val], h⟩).val)
    (hrel₀ : ∀ t : Fin J'.constraints[k₀'].scope.length → Fin d,
      t ∈ J'.constraints[k₀'].relSet d ↔
        (fun i : Fin c₀.scope.length => t (i.cast hlen₀)) ∈ c₀.relSet d) :
    ∃ (cs : List MultiConstraint)
      (hwfK : (⟨K₀.numVars, K₀.domains, c₀ :: cs⟩ : MultiSortedCSP).WellFormed d)
      (hpolyK : (⟨K₀.numVars, K₀.domains, c₀ :: cs⟩ : MultiSortedCSP).HasPolymorphism d w),
      let K : MultiSortedCSP := ⟨K₀.numVars, K₀.domains, c₀ :: cs⟩
      let k₀ : Fin K.constraints.length := ⟨0, Nat.succ_pos _⟩
      let i₀ : Fin K.constraints[k₀].scope.length := i₀'.cast hlen₀.symm
      K.solutionSet d = K₀.solutionSet d ∧
      (K.constraints[k₀].scopeAlg d K w hw_idem hpolyK
        (hwfK.2.2 _ (List.getElem_mem k₀.isLt)).1 i₀).IsIrredCong
          (conAt (K.constraints[k₀].domRelSet d K) i₀) ∧
      (K.constraints[k₀].scopeAlg d K w hw_idem hpolyK
        (hwfK.2.2 _ (List.getElem_mem k₀.isLt)).1 i₀).IsLinearCong
          (conAt (K.constraints[k₀].domRelSet d K) i₀) ∧
      ∃ (τ : Fin K.numVars → Fin d) (hdom : ∀ x, τ x ∈ K.domSet d x.val)
        (a₁ : K.domSet d K.constraints[k₀].scope[i₀.val]),
        (∀ v, τ v ∈ D_bot (SK v)) ∧
        (∀ j : Fin K.constraints.length, j ≠ k₀ →
          (fun i : Fin K.constraints[j].scope.length =>
            τ ⟨_, (hwfK.2.2 _ (List.getElem_mem j.isLt)).1 _ (List.getElem_mem i.isLt)⟩) ∈
            K.constraints[j].relSet d) ∧
        Function.update (fun i : Fin K.constraints[k₀].scope.length =>
          τ ⟨_, (hwfK.2.2 _ (List.getElem_mem k₀.isLt)).1 _ (List.getElem_mem i.isLt)⟩)
          i₀ a₁.val ∈ K.constraints[k₀].relSet d ∧
        (⟨τ ⟨_, (hwfK.2.2 _ (List.getElem_mem k₀.isLt)).1 _ (List.getElem_mem i₀.isLt)⟩,
          hdom _⟩, a₁) ∈ (K.constraints[k₀].scopeAlg d K w hw_idem hpolyK
            (hwfK.2.2 _ (List.getElem_mem k₀.isLt)).1 i₀).irredCongCover
            (conAt (K.constraints[k₀].domRelSet d K) i₀) := by
  classical
  let cJ₀ := J'.constraints[k₀']
  have hcJ₀_sc := (hwfJ'.2.2 cJ₀ (List.getElem_mem k₀'.isLt)).1
  have hdomJ'J : ∀ x, J'.domSet d x = J.domSet d x := (J'.isWeakeningOf_spec hweak).1
  let sameC₀ (c : MultiConstraint) : Prop :=
    ∃ h : c.scope = c₀.scope, ∀ t : Fin c₀.scope.length → Fin d,
      t ∈ c₀.relSet d ↔ (fun i : Fin c.scope.length => t (i.cast (congrArg List.length h))) ∈
        c.relSet d
  let cs := K₀.constraints.filter fun c => decide ¬sameC₀ c
  let K : MultiSortedCSP := ⟨K₀.numVars, K₀.domains, c₀ :: cs⟩
  have hsubK : ∀ c ∈ K.constraints, c ∈ K₀.constraints := fun c hc =>
    (List.mem_cons.mp hc).elim (fun h => h ▸ hc₀K₀) fun h => (List.mem_filter.mp h).1
  have hwfK : K.WellFormed d := ⟨hwfK₀.1, hwfK₀.2.1, fun c hc => hwfK₀.2.2 c (hsubK c hc)⟩
  have hpolyK : K.HasPolymorphism d w := ⟨hpolyK₀.1, fun c hc => hpolyK₀.2 c (hsubK c hc)⟩
  have hsolK_eq : K.solutionSet d = K₀.solutionSet d := Set.ext fun τ =>
    ⟨fun ⟨hdom, hcs⟩ => ⟨hdom, fun c hc => by
        by_cases h : sameC₀ c
        · obtain ⟨hs, ht⟩ := hcs c₀ (List.mem_cons_self ..)
          obtain ⟨hscope, hrel⟩ := h
          refine ⟨fun i : Fin c.scope.length => by
            have := hs (i.cast (congrArg List.length hscope))
            simpa only [Fin.val_cast, hscope] using this, ?_⟩
          have hmem := (hrel _).mp ht
          convert hmem using 1
          exact funext fun i => congrArg τ (Fin.ext (by simp only [Fin.val_cast, hscope]))
        · exact hcs c (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hc, decide_eq_true h⟩))⟩,
      fun ⟨hdom, hcs⟩ => ⟨hdom, fun c hc => hcs c (hsubK c hc)⟩⟩
  let k₀ : Fin K.constraints.length := ⟨0, Nat.succ_pos _⟩
  let i₀ : Fin c₀.scope.length := i₀'.cast hlen₀.symm
  let e : Fin c₀.scope.length ≃ Fin cJ₀.scope.length := finCongr hlen₀
  have hdom₀' (i : Fin c₀.scope.length) :
      K.domSet d c₀.scope[i.val] = J'.domSet d cJ₀.scope[(e i).val] := by
    obtain ⟨h, hsc⟩ := hsc₀ (e i)
    exact (congrArg (K.domSet d) hsc).trans ((heK₀.1 (ιJ' ⟨cJ₀.scope[(e i).val], h⟩)).trans
      ((congrArg (J.domSet d) (congrArg Fin.val (hSKJ _))).trans (hdomJ'J _).symm))
  have hrect₀ := hconn.1 cJ₀ (List.getElem_mem k₀'.isLt) i₀'
  have htrans := fun P => copy_coordinate e hdom₀' hrel₀ hcJ₀_sc
    (hwfK.2.2 c₀ (List.getElem_mem k₀.isLt)).1 hpolyJ' hpolyK hw_idem P i₀
  obtain ⟨hR'sub, hR'ss⟩ := cover_enlargement_strict_subalg
    (cJ₀.scopeAlg d J' w hw_idem hpolyJ' hcJ₀_sc) i₀' (hcr.2 k₀').2.1 hrect₀
  obtain ⟨ρ, hρbot, hdomρ, hρother, a', hupdρ, hcovρ⟩ := (hcr.2 k₀').2.2 _ hR'sub hR'ss
  obtain ⟨τ, hτJ', hτT, hτbot⟩ := hliftK₀ ρ hρbot
  have hτdom : ∀ v, τ v ∈ K.domSet d v.val := fun v =>
    (heK₀.1 v).symm.subset (hDbot.2.1 (SK v) (hτbot v))
  refine ⟨cs, hwfK, hpolyK, hsolK_eq,
    (htrans fun _ A R => A.IsIrredCong R).mpr
      (isIrredCong_conAt_of_isCriticalRel_isRectangularAt _ (hcr.2 k₀').2.1 hrect₀),
    (htrans fun _ A R => A.IsLinearCong R).mpr (hconn.2.1 k₀' i₀'),
    τ, hτdom, ⟨a'.val, (hdom₀' i₀).symm.subset a'.property⟩, hτbot, fun j hj => ?_, ?_, ?_⟩
  · have hjmem : K.constraints[j] ∈ cs := by
      cases j with
      | mk jn hlt =>
        cases jn with
        | zero => exact (hj (Fin.ext rfl)).elim
        | succ m => exact List.getElem_mem (Nat.lt_of_succ_lt_succ hlt)
    have hjf := List.mem_filter.mp hjmem
    rcases hK₀cases _ hjf.1 with ⟨cJ, hcJ, hlen, hsc, hrel⟩ | ⟨y, _, hsat⟩
    · obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hcJ
      have hne : (⟨j', hj'⟩ : Fin J'.constraints.length) ≠ k₀' := fun heq => by
        subst heq
        have hscEq : K.constraints[j].scope = c₀.scope :=
          List.ext_getElem (hlen.trans hlen₀.symm) fun i _ _ =>
            (hsc ⟨i, by omega⟩).choose_spec.trans (hsc₀ ⟨i, by omega⟩).choose_spec.symm
        refine of_decide_eq_true hjf.2 ⟨hscEq, fun t => ?_⟩
        have h1 : (fun i => t (i.cast hlen₀.symm)) ∈ cJ₀.relSet d ↔ t ∈ c₀.relSet d := by
          convert hrel₀ (fun i => t (i.cast hlen₀.symm)) using 2
          exact funext fun i => by simp only [Fin.cast_cast, Fin.cast_eq_self]
        exact h1.symm.trans (hrel (fun i => t (i.cast hlen₀.symm)))
      have heq_t : (fun i : Fin K.constraints[j].scope.length =>
          τ ⟨K.constraints[j].scope[i.val], (hwfK.2.2 _ (List.getElem_mem j.isLt)).1 _
            (List.getElem_mem i.isLt)⟩) = (fun i => ρ ⟨J'.constraints[j'].scope[i.val],
          (hwfJ'.2.2 _ (List.getElem_mem hj')).1 _ (List.getElem_mem i.isLt)⟩) ∘
          (fun i => i.cast hlen) := funext fun i =>
        (congrArg τ (Fin.ext (hsc (i.cast hlen)).choose_spec)).trans (congrFun hτJ' _)
      exact heq_t ▸ (hrel _).mp (hρother ⟨j', hj'⟩ hne)
    · exact (hsat τ (hτT y)).2
  · have hmem := (hrel₀ _).mp (show (fun j : Fin cJ₀.scope.length =>
        (Function.update (β := fun i : Fin cJ₀.scope.length => J'.domSet d cJ₀.scope[i.val])
          (fun i => ⟨ρ ⟨cJ₀.scope[i.val], hcJ₀_sc _ (List.getElem_mem i.isLt)⟩, hdomρ _⟩)
          i₀' a' j).val) ∈ cJ₀.relSet d from hupdρ)
    change Function.update (fun i : Fin c₀.scope.length => τ ⟨c₀.scope[i.val],
      (hwfK.2.2 c₀ (List.getElem_mem k₀.isLt)).1 _ (List.getElem_mem i.isLt)⟩) i₀ a'.val ∈
      c₀.relSet d
    convert hmem using 1
    funext i
    rcases eq_or_ne i i₀ with rfl | hi
    · simp only [Function.update_self, i₀, Fin.cast_cast, Fin.cast_eq_self]
    · have hne' : i.cast hlen₀ ≠ i₀' := fun h =>
        hi (Fin.ext (by simpa only [i₀, Fin.val_cast] using congrArg Fin.val h))
      simp only [Function.update_of_ne hi, Function.update_of_ne hne']
      exact (congrArg τ (Fin.ext (hsc₀ (i.cast hlen₀)).choose_spec)).trans (congrFun hτJ' _)
  · obtain ⟨u, v, hu, hv, huv⟩ := (htrans fun E A R => ∃ u v : E,
      u.val = ρ ⟨cJ₀.scope[i₀'.val], hcJ₀_sc _ (List.getElem_mem i₀'.isLt)⟩ ∧
      v.val = a'.val ∧ (u, v) ∈ A.irredCongCover R).mpr ⟨_, a', rfl, rfl, hcovρ⟩
    have h1 : u = ⟨τ ⟨c₀.scope[i₀.val], (hwfK.2.2 c₀ (List.getElem_mem k₀.isLt)).1 _
        (List.getElem_mem i₀.isLt)⟩, hτdom _⟩ :=
      Subtype.ext (hu.trans ((congrArg τ (Fin.ext (hsc₀ i₀').choose_spec)).trans
        (congrFun hτJ' _)).symm)
    exact h1 ▸ (Subtype.ext hv : v = ⟨a'.val, (hdom₀' i₀).symm.subset a'.property⟩) ▸ huv

/-- A satisfiable, 1-consistent weakening crucial in a nonempty box has at least one constraint
with scope length at least `2`. -/
theorem exists_coord_of_crucial_weakening {d m : ℕ} [NeZero m] {J J' : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {hwfJ' : J'.WellFormed d} {hpolyJ' : J'.HasPolymorphism d w}
    (h1J' : J'.Is1Consistent d) (hweak : J'.IsWeakeningOf d J)
    {D_bot : Fin J.numVars → Set (Fin d)} (hDbot : IsOneConsistentFamily d J D_bot)
    (hsolJ' : (J'.solutionSet d).Nonempty)
    (hcr : J'.IsCrucialFor d w hw_idem hwfJ' hpolyJ' {τ | ∀ v, τ v ∈ D_bot (v.cast hweak.1)}) :
    ∃ (k₀' : Fin J'.constraints.length), Nonempty (Fin J'.constraints[k₀'].scope.length) := by
  have hne_cs : J'.constraints ≠ [] := fun hnil => by
    choose τ hτ using fun v : Fin J'.numVars => hDbot.1 (v.cast hweak.1)
    exact Set.notMem_empty τ (hcr.1 ▸ ⟨⟨fun v => ((J'.isWeakeningOf_spec hweak).1 v.val).symm.subset
      (hDbot.2.1 (v.cast hweak.1) (hτ v)), fun _ hc => nomatch (hnil ▸ hc)⟩, hτ⟩)
  let k₀' : Fin J'.constraints.length := ⟨0, List.length_pos_iff.mpr hne_cs⟩
  obtain ⟨t, ht⟩ := ((MultiSortedCSP.isLocallyNonempty_iff hwfJ').mp
    (isLocallyNonempty_of_solutionSet_nonempty hwfJ'.1.le hsolJ')).2 _ (List.getElem_mem k₀'.isLt)
  have hcrit := (hcr.2 k₀').2.1
  have hlen : 2 ≤ J'.constraints[k₀'].scope.length := by
    simpa only [Fintype.card_fin] using hcrit.1.two_le_card hcrit.2.1.2.1 fun _ =>
      ⟨fun i => ⟨t i, (h1J'.1 _ (List.getElem_mem k₀'.isLt) t ht).1 i⟩, ht⟩
  exact ⟨k₀', ⟨⟨0, by omega⟩⟩⟩

/-- Telescope from a global box to a box obtained by simultaneous PC steps, keeping the lower box
inside the single-coordinate obstruction so a relaxed assignment survives. -/
theorem pc_box_telescope {d m : ℕ} [NeZero m] {K : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} {hi : ∀ a, w (fun _ => a) = a}
    {pk : K.HasPolymorphism d w} {D E : Fin K.numVars → Set (Fin d)}
    (gs : ∀ v, (K.domWNUAlg d w hi pk v).IsGlobalStrongSubalg Set.univ {a | a.val ∈ D v})
    (sub : ∀ v, E v ⊆ D v)
    (pc : ∀ v, D v ≠ E v → ∃ ξ, (K.domWNUAlg d w hi pk v).IsTypedStrongStep .pc ξ
      {a | a.val ∈ D v} {a | a.val ∈ E v})
    (hit : (K.solutionSet d ∩ {t | ∀ v, t v ∈ D v}).Nonempty)
    (miss : K.solutionSet d ∩ {t | ∀ v, t v ∈ E v} = ∅) :
    ∃ (B : Fin K.numVars → Set (Fin d)) (z : Fin K.numVars)
      (ξ : SetRel (K.domSet d z.val) (K.domSet d z.val)),
      (∀ v, (K.domWNUAlg d w hi pk v).IsGlobalStrongSubalg Set.univ {a | a.val ∈ B v}) ∧
      (K.domWNUAlg d w hi pk z).IsTypedStrongStep .pc ξ {a | a.val ∈ B z} {a | a.val ∈ E z} ∧
      (K.solutionSet d ∩ {t | ∀ v, t v ∈ B v}).Nonempty ∧
      K.solutionSet d ∩ {t | ∀ v, t v ∈ Function.update B z (E z) v} = ∅ ∧
      ∀ v, E v ⊆ Function.update B z (E z) v := by
  classical
  let Z := Finset.univ.filter (fun v => D v ≠ E v)
  have diff (v) (h : v ∈ Z) := (Finset.mem_filter.mp h).2
  obtain ⟨A, az, sat, z, hz, no⟩ := exists_single_var_box_step Z (fun v hv =>
    Classical.byContradiction fun ne => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩)) hit miss
  obtain ⟨mem, out⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨ξ, step⟩ := pc z (diff z mem)
  refine ⟨fun v => if v ∈ A then E v else D v, z, ξ, ?_, ?_, sat, no, ?_⟩
  · intro v
    by_cases hv : v ∈ A
    · simp only [hv, ↓reduceIte]
      obtain ⟨η, hη⟩ := pc v (diff v (az hv))
      have g := isGlobalStrongStep_iff_exists_isTypedStrongStep.mpr ⟨.pc, η, hη⟩
      exact (gs v).trans (.step g (.refl g.2.1 g.2.2.2.1))
    simpa only [hv, ↓reduceIte] using gs v
  · simpa only [out, ↓reduceIte] using step
  intro v
  by_cases h : v = z
  · subst v
    rw [Function.update_self]
  rw [Function.update_of_ne h]
  split
  · exact Set.Subset.rfl
  exact sub v

/-- A connected linear-type subdirect weakening feasible in the initial reduction cannot be
crucial in the arc-consistency closure after simultaneous PC steps. -/
public theorem no_pc_box_linear_weakening {d m : ℕ} [NeZero m] {J J' : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfJ : J.WellFormed d) (h1J : J.Is1Consistent d) (hpolyJ : J.HasPolymorphism d w)
    (hwfJ' : J'.WellFormed d) (h1J' : J'.Is1Consistent d) (hpolyJ' : J'.HasPolymorphism d w)
    (hweak : J'.IsWeakeningOf d J)
    (htJ' : ∀ x, (J'.domWNUAlg d w hw_idem hpolyJ' x).HasTaylorTerm)
    {D D_top : Fin J.numVars → Set (Fin d)}
    (hD : IsGlobalStrongReduction J w hw_idem hpolyJ D) (sub : ∀ v, D_top v ⊆ D v)
    (pc : ∀ v, D v ≠ D_top v → ∃ ξ, (J.domWNUAlg d w hw_idem hpolyJ v).IsTypedStrongStep .pc ξ
      {a | a.val ∈ D v} {a | a.val ∈ D_top v})
    (sat : (J'.solutionSet d ∩ {t | ∀ v, t v ∈ D (v.cast hweak.1)}).Nonempty) :
    let D_bot := arcConsistentClosure d J D_top
    IsOneConsistentFamily d J D_bot →
    J'.IsCrucialFor d w hw_idem hwfJ' hpolyJ' {τ | ∀ v, τ v ∈ D_bot (v.cast hweak.1)} →
    IsSubdirectSolutionSet d J' →
    IsConnectedLinearType J' w hw_idem hwfJ' hpolyJ' → False := by
  intro D_bot hDbot hcr hsd hconn
  classical
  have hsolJ' := sat.mono Set.inter_subset_left
  have hJloc : J.isLocallyNonempty = true := isLocallyNonempty_of_isOneConsistentFamily hwfJ hDbot
  have hdomJ'J : ∀ x, J'.domSet d x = J.domSet d x := (J'.isWeakeningOf_spec hweak).1
  obtain ⟨k₀', ⟨i₀'⟩⟩ := exists_coord_of_crucial_weakening h1J' hweak hDbot hsolJ' hcr
  have heJ'J : IsExpandedCovering d J' J (Fin.cast hweak.1) :=
    IsExpandedCovering.of_isWeakeningOf hwfJ' hweak fun c hc => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      exact (hcr.2 ⟨k, hk⟩).1
  choose T φ u₀ hwfT h1T hTloc hacycT _ hcovT hφ₀ hblkT using fun y : Fin J.numVars =>
    exists_universal_blocking_tree hwfJ hJloc h1J y ({()} : Finset Unit) (fun _ => D_top)
  obtain ⟨K₀, SK, ιJ', ιT, hwfK₀, _, heK₀, _, hSKJ, hSKT, _, _, hιJ', hcover, hdisj,
    hsolK₀, hliftK₀, hJ'toK₀, hK₀cases, hpolyK₀⟩ :=
    exists_bot_attachment hwfJ h1J hwfJ' h1J' heJ'J T φ u₀ hφ₀ hwfT hacycT hcovT
  obtain ⟨c₀, hc₀K₀, hlen₀, hsc₀, hrel₀⟩ := hJ'toK₀ _ (List.getElem_mem k₀'.isLt)
  obtain ⟨cs, hwfK, hpolyK, hsolK_eq, hirrK, hlinK, τ_sp, hτdom, a₁, hτbot, hτother, hτupd,
    hτcov⟩ := dedup_bot_constraint_split hweak hw_idem hwfK₀ (hpolyK₀ hpolyJ' hpolyJ) heK₀ hSKJ
      hDbot (hliftK₀ D_bot hDbot) hK₀cases hcr hconn k₀' i₀' c₀ hc₀K₀ hlen₀ hsc₀ hrel₀
  let K : MultiSortedCSP := ⟨K₀.numVars, K₀.domains, c₀ :: cs⟩
  have hsdK : IsSubdirectSolutionSet d K := fun z a => by
    obtain ⟨σ₀, hσ₀, hσ₀z⟩ := bot_attachment_isSubdirect heJ'J.1 heK₀.1 hSKT hφ₀ hwfT h1T hTloc
      hacycT hcovT hιJ' hcover hdisj (fun σ h1 h2 => (hsolK₀ σ).mpr ⟨h1, h2⟩) hsd z a
    exact ⟨σ₀, hsolK_eq.symm ▸ hσ₀, hσ₀z⟩
  have hit : (K.solutionSet d ∩ {t | ∀ v, t v ∈ D (SK v)}).Nonempty := by
    obtain ⟨s, hs, box⟩ := sat
    obtain ⟨t, e, trees, ht⟩ := hliftK₀ D hD.1 s box
    exact ⟨t, hsolK_eq.symm ▸ (hsolK₀ t).mpr ⟨e.symm ▸ hs, trees⟩, ht⟩
  have miss : K.solutionSet d ∩ {t | ∀ v, t v ∈ D_top (SK v)} = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨t, ht, box⟩
    obtain ⟨hj, trees⟩ := (hsolK₀ t).mp (hsolK_eq ▸ ht)
    refine Set.notMem_empty (t ∘ ιJ') (hcr.1 ▸ ⟨hj, fun y => ?_⟩)
    rw [Function.comp_apply, hιJ']
    apply hblkT _ () (Finset.mem_singleton_self _) _ (trees y)
    intro l
    rw [← hSKT y l]
    exact box _
  have gs (v : Fin K.numVars) := domWNUAlg_prop_of_domEq (hpolyI := hpolyJ) (hpolyJ := hpolyK)
    hw_idem (heK₀.1 v) (fun _ A => A.IsGlobalStrongSubalg Set.univ {a | a.val ∈ D (SK v)})
    (hD.2 (SK v))
  have step (v : Fin K.numVars) (h : D (SK v) ≠ D_top (SK v)) :=
    domWNUAlg_prop_of_domEq (hpolyI := hpolyJ) (hpolyJ := hpolyK) hw_idem (heK₀.1 v)
      (fun _ A => ∃ ξ, A.IsTypedStrongStep .pc ξ {a | a.val ∈ D (SK v)}
        {a | a.val ∈ D_top (SK v)}) (pc _ h)
  obtain ⟨B, z, ξ, hD₁, hk_step, hD₁_sat, hB_unsat, le⟩ :=
    pc_box_telescope (K := K) (D := D ∘ SK) (E := D_top ∘ SK) gs (fun v => sub (SK v)) step hit miss
  have hτ_in (v) := le v (arcRound_iter_subset (I := J) D_top (J.numVars * d + 1) _ (hτbot v))
  exact ((exists_bridge_of_subdirect_step hw_idem hwfK hpolyK
    (fun v => hasTaylorTerm_domWNUAlg_of_domEq hw_idem
      ((heK₀.1 v).trans (hdomJ'J (SK v).val).symm) (htJ' ((SK v).cast hweak.1.symm)))
    hsdK hD₁ ⟨0, Nat.succ_pos _⟩ (i₀'.cast hlen₀.symm) hirrK z hk_step hD₁_sat hB_unsat
    ⟨τ_sp, hτdom, a₁, hτ_in, hτother, hτupd, hτcov⟩).2.1 rfl).2 hlinK

/-! ### Disjoint union with blocking trees and crucial extraction for Subcase 2 -/

section OmegaSum

variable {d m : ℕ} [NeZero m] {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
  {hi : ∀ a, w (fun _ => a) = a}

/-- A coordinate map back to one member of `Ω`, on the projected scope. -/
private def OmegaSource (Ω : List (CritWeakening d I w hi)) {n : ℕ} (S : Fin n → Fin I.numVars)
    (c : MultiConstraint) (hc : ∀ i : Fin c.scope.length, c.scope[i.val] < n) : Prop :=
  ∃ (idx : Fin Ω.length) (b : MultiConstraint), b ∈ Ω[idx].toCSP.constraints ∧
    ∃ g : Fin c.scope.length → Fin b.scope.length,
      (∀ i, (S ⟨c.scope[i.val], hc i⟩).val = b.scope[(g i).val]) ∧
      ∀ t, t ∈ b.relSet d → t ∘ g ∈ c.relSet d

/-- Taking the disjoint sum of `Ω` first yields a single surjective, subdirect `BoxTest`
missing every box in `U`, whose constraints all originate from `Ω`. -/
theorem omega_sum_test (z : Fin I.numVars) (a : I.domSet d z.val)
    (U : Finset (Fin I.numVars → Set (Fin d))) (hne : U.Nonempty)
    (Ω : List (CritWeakening d I w hi))
    (cov : ∀ B ∈ U, ∃ J ∈ Ω,
      J.toCSP.solutionSet d ∩ {s | ∀ x, s x ∈ B (x.cast J.weak.1)} = ∅)
    (sd : ∀ J ∈ Ω, IsSubdirectSolutionSet d J.toCSP) :
    ∃ J : BoxTest I w, Function.Surjective J.proj ∧ IsSubdirectSolutionSet d J.obj ∧
      (∀ B ∈ U, ¬ J.Hit B) ∧ ∀ c (hc : c ∈ J.obj.constraints),
        OmegaSource Ω J.proj c (fun i => (J.wf.2.2 _ hc).1 _ (List.getElem_mem i.isLt)) := by
  let L (i : Fin Ω.length) := Ω[i].toCSP
  let S (i : Fin Ω.length) := Fin.cast Ω[i].weak.1
  have exp (i) : IsExpandedCovering d (L i) I (S i) :=
    IsExpandedCovering.of_isWeakeningOf Ω[i].wf Ω[i].weak fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      exact (Ω[i].crit ⟨j, hj⟩).1
  obtain ⟨K, p, u, wf, one, e, pr, _, _, onto, sol, glue, _, src, pol⟩ :=
    exists_disjointUnion_expanded L S (fun i => Ω[i].wf) (fun i => Ω[i].oneC) exp
  let J : BoxTest I w := ⟨K, p, wf, one, pol (fun i => Ω[i].poly), e⟩
  refine ⟨J, ?_, ?_, ?_, ?_⟩
  · obtain ⟨B, hb⟩ := hne
    obtain ⟨P, hp, _⟩ := cov B hb
    obtain ⟨j, hj, _⟩ := List.mem_iff_getElem.mp hp
    let i : Fin Ω.length := ⟨j, hj⟩
    exact fun x => ⟨u i (x.cast Ω[i].weak.1.symm), (pr _ _).trans (Fin.ext rfl)⟩
  · intro x b
    obtain ⟨i, v, rfl⟩ := onto x
    have hsd (j : Fin Ω.length) : IsSubdirectSolutionSet d (L j) := sd _ (List.getElem_mem j.isLt)
    have init (j : Fin Ω.length) : ∃ t, t ∈ (L j).solutionSet d := by
      let y := z.cast Ω[j].weak.1.symm
      obtain ⟨t, ht, _⟩ := hsd j y ⟨a.val, ((exp j).1 y).symm.subset a.property⟩
      exact ⟨t, ht⟩
    choose f hf using init
    have eq := (e.1 (u i v)).trans (congrArg (fun l => I.domSet d l.val) (pr i v))
    obtain ⟨t, ht, et⟩ := hsd i v ⟨b.val, ((exp i).1 v).symm.subset (eq.subset b.property)⟩
    obtain ⟨r, hr, er⟩ := glue (Function.update f i t) fun j => by
      by_cases h : j = i
      · subst j
        rw [Function.update_self]
        exact ht
      rw [Function.update_of_ne h]
      exact hf j
    exact ⟨r, hr, (congrFun ((er i).trans (Function.update_self ..)) v).trans et⟩
  · rintro B hb ⟨s, hs, box⟩
    obtain ⟨P, hp, no⟩ := cov B hb
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    let i : Fin Ω.length := ⟨j, hj⟩
    refine Set.notMem_empty (s ∘ u i) (no ▸ ⟨(sol s).mp hs i, fun x => ?_⟩)
    exact (congrArg B (pr i x)).subset (box _)
  · intro c hc
    obtain ⟨i, b, hb, l, sc, rel⟩ := src c hc
    refine ⟨i, b, hb, Fin.cast l, fun j => ?_, fun t ht => (rel t).mp ht⟩
    obtain ⟨h, he⟩ := sc (j.cast l)
    exact congrArg Fin.val ((congrArg p (Fin.ext he)).trans (pr i ⟨_, h⟩))

end OmegaSum

/-- A tree supports a constraint when it contains its scope and every tree solution accepts it,
even for arbitrary assignments outside the tree. -/
private def TreeSupports (d : ℕ) {n : ℕ} (T : MultiSortedCSP) (v : Fin T.numVars → Fin n)
    (c : MultiConstraint) (hc : ∀ i : Fin c.scope.length, c.scope[i.val] < n) : Prop :=
  (∀ i, ∃ l, v l = ⟨c.scope[i.val], hc i⟩) ∧
    ∀ t : Fin n → Fin d, t ∘ v ∈ T.solutionSet d →
      (fun i => t ⟨c.scope[i.val], hc i⟩) ∈ c.relSet d

/-- Replacing the interior of one tree fixes every core root and every other tree, so only the
selected tree's constraints need to be rechecked. -/
theorem splice_supported_tree {d : ℕ} {M : MultiSortedCSP} (wf : M.WellFormed d)
    {Y : Type} (T : Y → MultiSortedCSP) (r : ∀ y, Fin (T y).numVars)
    (v : ∀ y, Fin (T y).numVars → Fin M.numVars)
    (inj : ∀ y, Function.Injective (v y))
    (sep : ∀ y l a b, v y a = v l b → y = l)
    (src : ∀ c (h : c ∈ M.constraints),
      (∀ i : Fin c.scope.length, ∃ y, v y (r y) =
        ⟨c.scope[i.val], (wf.2.2 _ h).1 _ (List.getElem_mem i.isLt)⟩) ∨
      ∃ y, TreeSupports d (T y) (v y) c (fun i => (wf.2.2 _ h).1 _ (List.getElem_mem i.isLt)))
    (k : Fin M.constraints.length) (y : Y)
    (support : TreeSupports d (T y) (v y) M.constraints[k]
      (fun i => (wf.2.2 _ (List.getElem_mem k.isLt)).1 _ (List.getElem_mem i.isLt)))
    (ρ : Fin M.numVars → Fin d) (ψ : Fin (T y).numVars → Fin d)
    (hs : ψ ∈ (T y).solutionSet d) (hr : ψ (r y) = ρ (v y (r y)))
    (hd : ∀ x, ρ x ∈ M.domSet d x.val)
    (ht : ∀ a, ψ a ∈ M.domSet d (v y a).val)
    (rest : ∀ j : Fin M.constraints.length, j ≠ k →
      let c := M.constraints[j]
      let hc := (wf.2.2 c (List.getElem_mem j.isLt)).1
      (fun i : Fin c.scope.length => ρ ⟨c.scope[i.val], hc _ (List.getElem_mem i.isLt)⟩) ∈
        c.relSet d) :
    (fun x => if h : ∃ w, w ≠ r y ∧ v y w = x then ψ h.choose else ρ x) ∈ M.solutionSet d := by
  let t := fun x => if h : ∃ w, w ≠ r y ∧ v y w = x then ψ h.choose else ρ x
  have onTree : t ∘ v y = ψ := by
    funext a
    change t (v y a) = ψ a
    unfold t
    split
    next h => exact congrArg ψ (inj y h.choose_spec.2)
    next h =>
      have e : a = r y := Classical.byContradiction fun ne => h ⟨a, ne, rfl⟩
      rw [e, hr]
  have outside (l) (b) (h : l ≠ y ∨ b = r l) : t (v l b) = ρ (v l b) := by
    apply dite_eq_right
    rintro ⟨a, ne, eq⟩
    have e := sep _ _ _ _ eq
    subst l
    exact ne ((inj y eq).trans (h.resolve_left (not_not.mpr rfl)))
  refine ⟨fun x => ?_, fun c hc => ?_⟩
  · change t x ∈ _
    unfold t
    split
    next h => exact (congrArg (fun a => M.domSet d a.val) h.choose_spec.2).subset (ht _)
    next => exact hd x
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  let i : Fin M.constraints.length := ⟨j, hj⟩
  let b := M.constraints[i]
  let hb := fun l : Fin b.scope.length => (wf.2.2 b (List.getElem_mem i.isLt)).1 _
    (List.getElem_mem l.isLt)
  refine ⟨hb, ?_⟩
  change (fun l => t ⟨b.scope[l.val], hb l⟩) ∈ b.relSet d
  have ok : t ∘ v y ∈ (T y).solutionSet d := onTree.symm ▸ hs
  by_cases e : i = k
  · subst k
    exact support.2 t ok
  have same (eq : (fun l => t ⟨b.scope[l.val], hb l⟩) = (fun l => ρ ⟨b.scope[l.val], hb l⟩)) :
      (fun l => t ⟨b.scope[l.val], hb l⟩) ∈ b.relSet d := by
    rw [eq]
    exact rest i e
  rcases src b (List.getElem_mem i.isLt) with roots | ⟨l, hl⟩
  · apply same
    funext a
    obtain ⟨u, hu⟩ := roots a
    exact hu ▸ outside u (r u) (Or.inr rfl)
  by_cases he : l = y
  · subst l
    exact hl.2 t ok
  apply same
  funext a
  obtain ⟨u, hu⟩ := hl.1 a
  exact hu ▸ outside l u (Or.inl he)

/-- A weakened constraint after tree attachment still either comes from a summand on core roots
or is supported on a single attached tree. -/
theorem source_after_attachment {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} {hi : ∀ a, w (fun _ => a) = a}
    {Ω : List (CritWeakening d I w hi)} {J : BoxTest I w}
    (core : ∀ c (hc : c ∈ J.obj.constraints),
      OmegaSource Ω J.proj c (fun i => (J.wf.2.2 _ hc).1 _ (List.getElem_mem i.isLt)))
    {K : MultiSortedCSP} {p : Fin K.numVars → Fin I.numVars}
    {u : Fin J.obj.numVars → Fin K.numVars} (pr : ∀ y, p (u y) = J.proj y)
    {T : Fin I.numVars → MultiSortedCSP} {r : ∀ x, Fin (T x).numVars}
    {v : ∀ y : Fin J.obj.numVars, Fin (T (J.proj y)).numVars → Fin K.numVars}
    (root : ∀ y, u y = v y (r (J.proj y)))
    (src : ∀ b ∈ K.constraints,
      (∃ a ∈ J.obj.constraints, ∃ e : b.scope.length = a.scope.length,
        (∀ i : Fin a.scope.length, ∃ h : a.scope[i.val] < J.obj.numVars,
          b.scope[i.val]'(by omega) = (u ⟨a.scope[i.val], h⟩).val) ∧
        ∀ t : Fin a.scope.length → Fin d,
          t ∈ a.relSet d ↔ (fun i : Fin b.scope.length => t (i.cast e)) ∈ b.relSet d) ∨
      ∃ y : Fin J.obj.numVars,
        (∀ i : Fin b.scope.length, ∃ h : b.scope[i.val] < K.numVars,
          ∃ l, v y l = ⟨b.scope[i.val], h⟩) ∧
        ∀ s : Fin K.numVars → Fin d, (s ∘ v y) ∈ (T (J.proj y)).solutionSet d →
          ∃ h : ∀ i : Fin b.scope.length, b.scope[i.val] < K.numVars,
            (fun i => s ⟨b.scope[i.val], h i⟩) ∈ b.relSet d)
    {cs : List MultiConstraint}
    (wk : MultiSortedCSP.IsWeakeningOf d ⟨K.numVars, K.domains, cs⟩ K)
    (c : MultiConstraint) (hc : c ∈ cs) (h : ∀ i : Fin c.scope.length, c.scope[i.val] < K.numVars) :
    (OmegaSource Ω p c h ∧ ∀ i, ∃ y, v y (r (J.proj y)) = ⟨c.scope[i.val], h i⟩) ∨
      ∃ y, TreeSupports d (T (J.proj y)) (v y) c h := by
  obtain ⟨b, hb, g, sg, rg⟩ := wk.2.2 c hc
  rcases src b hb with ⟨a, ha, e, sc, rel⟩ | ⟨y, all, ok⟩
  · left
    choose hv hv' using sc
    let x (i : Fin c.scope.length) : Fin J.obj.numVars :=
      ⟨a.scope[(g i).val]'(e ▸ (g i).isLt), hv ((g i).cast e)⟩
    have ux (i) : u (x i) = ⟨c.scope[i.val], h i⟩ :=
      Fin.ext ((hv' ((g i).cast e)).symm.trans (sg i))
    refine ⟨?_, fun i => ⟨x i, (root _).symm.trans (ux i)⟩⟩
    obtain ⟨idx, a₀, ha₀, f, sf, rf⟩ := core a ha
    refine ⟨idx, a₀, ha₀, f ∘ Fin.cast e ∘ g, fun i => ?_, fun t ht =>
      rg _ ((rel _).mp (rf t ht))⟩
    rw [← ux i, pr]
    exact sf ((g i).cast e)
  · right
    refine ⟨y, fun i => ?_, fun s hs => ?_⟩
    · obtain ⟨_, l, hl⟩ := all (g i)
      exact ⟨l, hl.trans (Fin.ext (sg i))⟩
    obtain ⟨hh, ht⟩ := ok s hs
    have e : (fun i => s ⟨c.scope[i.val], h i⟩) = (fun j => s ⟨b.scope[j.val], hh j⟩) ∘ g :=
      funext fun i => congrArg s (Fin.ext (sg i).symm)
    rw [e]
    exact rg _ ht

/-- Subcase 2 step 2: form the disjoint union `K = ⋀_{idx} bot(Ω[idx])` with universal blocking
trees, weaken `K` to a crucial expanded covering `M` for the `σ`-coherent target box `U_Δ`, and
classify every constraint of `M` as either weakened from some `Ω[idx]` core constraint or embedded
inside a spliceable covering tree `T x₀`. -/
public theorem subcase2_exists_crucial_union {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (h1 : I.Is1Consistent d) (hpoly : I.HasPolymorphism d w)
    {D₁ : Fin I.numVars → Set (Fin d)} (hD₁ : IsOneConsistentFamily d I D₁)
    (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (ℬ₀ : Finset (Fin I.numVars → Set (Fin d))) (hℬ₀_ne : ℬ₀.Nonempty)
    (hB₀_spec : ∀ B : Fin I.numVars → Set (Fin d), B ∈ ℬ₀ ↔
      ∃ a₀ : I.domSet d z.val, a₀.val ∈ D₁ z ∧
        let cls := {a : Fin d | ∃ ha : a ∈ I.domSet d z.val, a ∈ D₁ z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
        B = arcConsistentClosure d I (Function.update D₁ z cls) ∧ ∀ x, (B x).Nonempty)
    (Ω : List (CritWeakening d I w hw_idem))
    (hΩ_cov : ∀ B ∈ ℬ₀, ∃ J ∈ Ω,
      J.toCSP.solutionSet d ∩ {σ | ∀ x, σ x ∈ B (x.cast J.weak.1)} = ∅)
    (hΩ_sd : ∀ J ∈ Ω, IsSubdirectSolutionSet d J.toCSP) :
    ∃ (T : Fin I.numVars → MultiSortedCSP)
      (φ : ∀ x, Fin (T x).numVars → Fin I.numVars)
      (u₀ : ∀ x, Fin (T x).numVars)
      (M : MultiSortedCSP) (SK : Fin M.numVars → Fin I.numVars)
      (hwfM : M.WellFormed d) (_h1M : M.Is1Consistent d) (hpolyM : M.HasPolymorphism d w),
      (∀ x, (T x).WellFormed d ∧ (T x).Is1Consistent d ∧ (T x).isLocallyNonempty = true ∧
        (T x).incidenceGraph.IsAcyclic ∧ (T x).incidenceGraph.Connected ∧
        (T x).IsCovering d I (φ x) ∧ φ x (u₀ x) = x) ∧
      IsExpandedCovering d M I SK ∧ IsSubdirectSolutionSet d M ∧
      M.IsCrucialFor d w hw_idem hwfM hpolyM
        {τ | (∀ v, τ v ∈ D₁ (SK v)) ∧
          ∃ a₀ : I.domSet d z.val, a₀.val ∈ D₁ z ∧
            ∀ v, SK v = z → ∃ hv : τ v ∈ I.domSet d z.val, (a₀, ⟨τ v, hv⟩) ∈ σ} ∧
      ∀ kM : Fin M.constraints.length,
        let c := M.constraints[kM]
        let hc := (hwfM.2.2 c (List.getElem_mem kM.isLt)).1
        (∃ (idx : Fin Ω.length) (cJ : MultiConstraint), cJ ∈ Ω[idx].toCSP.constraints ∧
          ∃ g : Fin c.scope.length → Fin cJ.scope.length,
            (∀ i : Fin c.scope.length,
              (SK ⟨c.scope[i.val], hc _ (List.getElem_mem i.isLt)⟩).val = cJ.scope[(g i).val]) ∧
            ∀ t : Fin cJ.scope.length → Fin d, t ∈ cJ.relSet d → t ∘ g ∈ c.relSet d) ∨
        (∃ (x₀ : Fin I.numVars) (ιT : Fin (T x₀).numVars → Fin M.numVars),
          Function.Injective ιT ∧ (∀ v, SK (ιT v) = φ x₀ v) ∧
          (∀ ψ ∈ (T x₀).solutionSet d, ∃ τ ∈ M.solutionSet d, τ ∘ ιT = ψ) ∧
          (∀ i : Fin c.scope.length, ∃ v : Fin (T x₀).numVars,
            ιT v = ⟨c.scope[i.val], hc _ (List.getElem_mem i.isLt)⟩) ∧
          ∀ (ρ : Fin M.numVars → Fin d) (ψ : Fin (T x₀).numVars → Fin d),
            ψ ∈ (T x₀).solutionSet d → ψ (u₀ x₀) = ρ (ιT (u₀ x₀)) →
            (∀ v, ρ v ∈ D₁ (SK v)) → (∀ v, ψ v ∈ D₁ (φ x₀ v)) →
            (∀ j : Fin M.constraints.length, j ≠ kM →
              let cj := M.constraints[j]
              let hcj := (hwfM.2.2 cj (List.getElem_mem j.isLt)).1
              (fun i : Fin cj.scope.length =>
                ρ ⟨cj.scope[i.val], hcj _ (List.getElem_mem i.isLt)⟩) ∈ cj.relSet d) →
            (fun v => if h : ∃ w, w ≠ u₀ x₀ ∧ ιT w = v then ψ h.choose else ρ v) ∈
              M.solutionSet d) := by
  classical
  obtain ⟨a, ha⟩ := hD₁.1 z
  obtain ⟨J, onto, sd, miss, core⟩ := omega_sum_test z ⟨a, hD₁.2.1 z ha⟩ ℬ₀ hℬ₀_ne Ω
    hΩ_cov hΩ_sd
  let F (b : I.domSet d z.val) := Function.update D₁ z
    {a : Fin d | ∃ h : a ∈ I.domSet d z.val, a ∈ D₁ z ∧ (b, ⟨a, h⟩) ∈ σ}
  let V := Finset.univ.filter (fun b : I.domSet d z.val => b.val ∈ D₁ z)
  have loc := isLocallyNonempty_of_isOneConsistentFamily hwf hD₁
  choose T φ r wf one ne ac conn cov pr block using fun x =>
    exists_universal_blocking_tree hwf loc h1 x V F
  obtain ⟨K, p, u, v, fk, ok, ek, _, pu, pv, _, inj, root, sur, sep, sol, _, _, src, pol⟩ :=
    exists_bot_attachment hwf h1 J.wf J.one J.exp T φ r pr wf ac cov
  let U := {t : Fin K.numVars → Fin d | (∀ x, t x ∈ D₁ (p x)) ∧
    ∃ b : I.domSet d z.val, b.val ∈ D₁ z ∧
      ∀ x, p x = z → ∃ h : t x ∈ I.domSet d z.val, (b, ⟨t x, h⟩) ∈ σ}
  have no : K.solutionSet d ∩ U = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨t, ht, box, b, hb, cls⟩
    obtain ⟨hj, trees⟩ := (sol t).mp ht
    have inside (x) : t x ∈ F b (p x) := by
      by_cases e : p x = z
      · obtain ⟨h, eq⟩ := cls x e
        rw [e, show F b z = _ from Function.update_self ..]
        exact ⟨h, e ▸ box x, eq⟩
      rw [show F b (p x) = D₁ (p x) from Function.update_of_ne e ..]
      exact box x
    have roots (y) : t (u y) ∈ arcConsistentClosure d I (F b) (J.proj y) := by
      rw [root y]
      apply block _ b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩) _ (trees y)
      intro l
      rw [← pv y l]
      exact inside _
    refine miss _ ((hB₀_spec _).mpr ⟨b, hb, rfl, fun x => ?_⟩) ⟨_, hj, roots⟩
    obtain ⟨y, rfl⟩ := onto x
    exact ⟨_, roots y⟩
  obtain ⟨cs, fm, pm, wk, om, _, _, cr⟩ :=
    MultiSortedCSP.exists_crucial_weakening K w hw_idem fk ok (pol J.poly hpoly) U no
  let M : MultiSortedCSP := ⟨K.numVars, K.domains, cs⟩
  have em : IsExpandedCovering d M I p := ek.comp
    (IsExpandedCovering.of_isWeakeningOf fm wk fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      exact (cr.2 ⟨j, hj⟩).1)
  have lift (t) (ht : t ∈ K.solutionSet d) : t ∈ M.solutionSet d :=
    (MultiSortedCSP.isWeakeningOf_spec wk).2.1 t ht
  have join (t) h hs := (sol t).mpr ⟨h, hs⟩
  have sk := bot_attachment_isSubdirect (J := J.obj) (K := K) J.exp.1 ek.1 pv pr wf one ne ac cov
    root sur sep join sd
  refine ⟨T, φ, r, M, p, fm, om, pm, fun x => ⟨wf x, one x, ne x, ac x, conn x, cov x, pr x⟩,
    em, ?_, cr, ?_⟩
  · intro x b
    obtain ⟨t, ht, e⟩ := sk x b
    exact ⟨t, lift t ht, e⟩
  have source (c) (hc : c ∈ M.constraints) := source_after_attachment (J := J) (K := K)
    (T := T) (r := r) (v := v) core pu root src wk c hc
    (fun i => (fm.2.2 _ hc).1 _ (List.getElem_mem i.isLt))
  intro k
  rcases source _ (List.getElem_mem k.isLt) with ⟨orig, _⟩ | ⟨y, supp⟩
  · exact Or.inl orig
  right
  refine ⟨J.proj y, v y, inj y, pv y, ?_, supp.1, ?_⟩
  · intro ψ hs
    obtain ⟨t, ht, e⟩ := bot_attachment_extend_tree_sol (J := J.obj) (K := K) J.exp.1 pr wf one
      ne ac cov root sur sep join sd y hs
    exact ⟨t, lift t ht, e⟩
  intro ρ ψ hs hr hd ht rest
  exact splice_supported_tree fm (fun l => T (J.proj l)) (fun l => r (J.proj l)) v inj
    (fun _ _ _ _ e => (sep _ _ _ _ e).choose) (fun c h => (source c h).imp_left And.right)
    k y supp ρ ψ hs hr (fun x => (em.1 x).symm.subset (hD₁.2.1 _ (hd x)))
    (fun l => (em.1 _).symm.subset (hD₁.2.1 _ (by
      rw [pv]
      exact ht l))) rest

/-- Telescope a linear dividing congruence `σ` on `D₁ z` across `Vz ⊆ SK⁻¹(z)` in a subdirect
instance `M` containing a permuted copy `M.constraints[kM]` of `I.constraints[j]`, extract a
congruence bridge via `exists_bridge_of_subdirect_step`, and transport it back to
`conAt (I.constraints[j].domRelSet d I) (e i')`. -/
public theorem bridge_of_dividing_box_step {d m : ℕ} [NeZero m] {I M : MultiSortedCSP}
    {SK : Fin M.numVars → Fin I.numVars}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    (ht : ∀ v : Fin M.numVars, (I.domWNUAlg d w hw_idem hpoly (SK v)).HasTaylorTerm)
    {D₁ : Fin I.numVars → Set (Fin d)}
    (hD₁ : ∀ v : Fin M.numVars,
      (I.domWNUAlg d w hw_idem hpoly (SK v)).IsGlobalStrongSubalg Set.univ
        {a | a.val ∈ D₁ (SK v)})
    (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (hdiv : (I.domWNUAlg d w hw_idem hpoly z).IsDividingCong σ {a | a.val ∈ D₁ z})
    (hlin_σ : (I.domWNUAlg d w hw_idem hpoly z).IsLinearCong σ)
    (hwfM : M.WellFormed d) (hpolyM : M.HasPolymorphism d w)
    (hdomM : ∀ v : Fin M.numVars, M.domSet d v.val = I.domSet d (SK v).val)
    (hsdM : IsSubdirectSolutionSet d M)
    (kM : Fin M.constraints.length) (j : Fin I.constraints.length)
    (e : Fin M.constraints[kM].scope.length ≃ Fin I.constraints[j].scope.length)
    (hidx : ∀ l, I.constraints[j].scope.get (e l) =
      (SK ⟨M.constraints[kM].scope.get l,
        (hwfM.2.2 _ (List.getElem_mem kM.isLt)).1 _ (List.getElem_mem l.isLt)⟩).val)
    (hr : ∀ t : Fin I.constraints[j].scope.length → Fin d,
      t ∈ I.constraints[j].relSet d ↔ t ∘ e ∈ M.constraints[kM].relSet d)
    (i' : Fin M.constraints[kM].scope.length)
    (hirrM : (M.constraints[kM].scopeAlg d M w hw_idem hpolyM
      (hwfM.2.2 _ (List.getElem_mem kM.isLt)).1 i').IsIrredCong
      (conAt (M.constraints[kM].domRelSet d M) i'))
    {a₀ : I.domSet d z.val} (ha₀D : a₀.val ∈ D₁ z)
    {Vz : Finset (Fin M.numVars)} (hVz : ∀ v ∈ Vz, SK v = z)
    (hE₀_sat : (M.solutionSet d ∩ {τ | ∀ v, τ v ∈
      if v ∈ Vz then D₁ z else
        if SK v = z then {a | ∃ ha : a ∈ I.domSet d z.val, a ∈ D₁ z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
        else D₁ (SK v)}).Nonempty)
    (hEr_unsat : M.solutionSet d ∩ {τ | ∀ v, τ v ∈
      if SK v = z then {a | ∃ ha : a ∈ I.domSet d z.val, a ∈ D₁ z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
      else D₁ (SK v)} = ∅)
    {ρ : Fin M.numVars → Fin d} (hρdom : ∀ v, ρ v ∈ M.domSet d v.val)
    (hρ_Er : ∀ v, ρ v ∈
      if SK v = z then {a | ∃ ha : a ∈ I.domSet d z.val, a ∈ D₁ z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
      else D₁ (SK v))
    (hρrest : ∀ j' : Fin M.constraints.length, j' ≠ kM →
      let cj := M.constraints[j']
      let hcj := (hwfM.2.2 cj (List.getElem_mem j'.isLt)).1
      (fun l : Fin cj.scope.length =>
        ρ ⟨cj.scope.get l, hcj _ (List.getElem_mem l.isLt)⟩) ∈ cj.relSet d)
    {a' : M.domSet d (M.constraints[kM].scope.get i')}
    (ha'R : Function.update (fun l : Fin M.constraints[kM].scope.length =>
      ρ ⟨M.constraints[kM].scope.get l,
        (hwfM.2.2 _ (List.getElem_mem kM.isLt)).1 _ (List.getElem_mem l.isLt)⟩)
      i' a'.val ∈ M.constraints[kM].relSet d)
    (ha'ω : (⟨ρ ⟨M.constraints[kM].scope.get i',
        (hwfM.2.2 _ (List.getElem_mem kM.isLt)).1 _ (List.getElem_mem i'.isLt)⟩, hρdom _⟩, a') ∈
      (M.constraints[kM].scopeAlg d M w hw_idem hpolyM
        (hwfM.2.2 _ (List.getElem_mem kM.isLt)).1 i').irredCongCover
        (conAt (M.constraints[kM].domRelSet d M) i'))
    (hpath : ∀ v₀ ∈ Vz, ∃ p : List PathStep,
      I.IsPath z.val (I.constraints[j].scope.get (e i')) p ∧
      ∀ (a : M.domSet d v₀.val) (b : M.domSet d (M.constraints[kM].scope.get i')),
        (a.val, b.val) ∈ pathRel d p →
        ∃ τ ∈ M.solutionSet d, τ v₀ = a.val ∧
          τ ⟨M.constraints[kM].scope.get i',
            (hwfM.2.2 _ (List.getElem_mem kM.isLt)).1 _ (List.getElem_mem i'.isLt)⟩ = b.val) :
    let c := I.constraints[j]
    let hc := (hwf.2.2 c (List.getElem_mem j.isLt)).1
    (c.scopeAlg d I w hw_idem hpoly hc (e i')).IsLinearCong (conAt (c.domRelSet d I) (e i')) ∧
    ∃ (p : List PathStep)
      (δ : SetRel (I.domSet d z.val × I.domSet d z.val)
                  (I.domSet d (c.scope.get (e i')) × I.domSet d (c.scope.get (e i')))),
      I.IsPath z.val (c.scope.get (e i')) p ∧
      IsCongBridge (I.domWNUAlg d w hw_idem hpoly z)
        (c.scopeAlg d I w hw_idem hpoly hc (e i')) σ (conAt (c.domRelSet d I) (e i')) δ ∧
      ∀ (a : I.domSet d z.val) (b : I.domSet d (c.scope.get (e i'))),
        (a.val, b.val) ∈ pathRel d p → (a, b) ∈ bridgeDiag δ := by
  let c := I.constraints[j]
  have hc := (hwf.2.2 c (List.getElem_mem j.isLt)).1
  let cM := M.constraints[kM]
  have hcM := (hwfM.2.2 cM (List.getElem_mem kM.isLt)).1
  have hscM (l : Fin cM.scope.length) : cM.scope[l.val] < M.numVars :=
    hcM _ (List.getElem_mem l.isLt)
  have hdom_perm (l : Fin cM.scope.length) :
      M.domSet d cM.scope[l.val] = I.domSet d c.scope[(e l).val] :=
    (hdomM ⟨_, hscM l⟩).trans (congrArg (I.domSet d) (hidx l).symm)
  let B : Set (Fin d) := {a | ∃ ha : a ∈ I.domSet d z.val, a ∈ D₁ z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
  let E_r (v : Fin M.numVars) : Set (Fin d) := if SK v = z then B else D₁ (SK v)
  let E₀ (v : Fin M.numVars) : Set (Fin d) := if v ∈ Vz then D₁ z else E_r v
  obtain ⟨F', hF'V, hF'ne, v₀, hv₀, hF'emp⟩ :=
    exists_single_var_box_step Vz (fun v hv => ite_eq_right hv) hE₀_sat hEr_unsat
  have hv₀z : SK v₀ = z := hVz v₀ (Finset.mem_sdiff.mp hv₀).1
  have hdom_v₀ : M.domSet d v₀.val = I.domSet d z.val :=
    (hdomM v₀).trans (congrArg (I.domSet d ∘ Fin.val) hv₀z)
  have hcls_step : (I.domWNUAlg d w hw_idem hpoly z).IsDividingStep σ
      {a | a.val ∈ D₁ z} {a | a.val ∈ B} :=
    ⟨hdiv, a₀, ha₀D, Set.ext fun a =>
      ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨a.property, h1, h2⟩⟩⟩
  have hB_gs := (hv₀z ▸ hD₁ v₀).trans (.step hcls_step.toGlobalStrongStep
    (.refl hcls_step.toGlobalStrongStep.2.1 hcls_step.toGlobalStrongStep.2.2.2.1))
  let E_F (v : Fin M.numVars) : Set (Fin d) := if v ∈ F' then E_r v else E₀ v
  have hEF_cases (v : Fin M.numVars) : E_F v = D₁ (SK v) ∨ (SK v = z ∧ E_F v = B) := by
    by_cases hzv : SK v = z
    · by_cases hv : v ∈ F'
      · exact Or.inr ⟨hzv, by simp only [E_F, hv, E_r, hzv, ↓reduceIte]⟩
      · by_cases hvV : v ∈ Vz
        · exact Or.inl (by simp only [E_F, hv, hvV, E₀, hzv, ↓reduceIte])
        · exact Or.inr ⟨hzv, by simp only [E_F, hv, hvV, E₀, E_r, hzv, ↓reduceIte]⟩
    · have hv : v ∉ F' := fun h => hzv (hVz v (hF'V h))
      have hvV : v ∉ Vz := fun h => hzv (hVz v h)
      exact Or.inl (by simp only [E_F, hv, hvV, E₀, E_r, hzv, ↓reduceIte])
  have hE_gs (v : Fin M.numVars) :
      (M.domWNUAlg d w hw_idem hpolyM v).IsGlobalStrongSubalg Set.univ {a | a.val ∈ E_F v} :=
    (hEF_cases v).elim
      (fun h => h ▸ domWNUAlg_prop_of_domEq (hpolyI := hpoly) (hpolyJ := hpolyM) hw_idem (hdomM v)
        (fun _ A => A.IsGlobalStrongSubalg Set.univ {a | a.val ∈ D₁ (SK v)}) (hD₁ v))
      (fun ⟨hzv, h⟩ => h ▸ domWNUAlg_prop_of_domEq (hpolyI := hpoly) (hpolyJ := hpolyM) hw_idem
        ((hdomM v).trans (congrArg (I.domSet d ∘ Fin.val) hzv))
        (fun _ A => A.IsGlobalStrongSubalg Set.univ {a | a.val ∈ B}) hB_gs)
  let σ' : SetRel (M.domSet d v₀.val) (M.domSet d v₀.val) :=
    {p | (⟨p.1.val, hdom_v₀.subset p.1.property⟩, ⟨p.2.val, hdom_v₀.subset p.2.property⟩) ∈ σ}
  have hstep_v₀ : (M.domWNUAlg d w hw_idem hpolyM v₀).IsTypedStrongStep .linear σ'
      {a | a.val ∈ E_F v₀} {a | a.val ∈ E_r v₀} := by
    have hg := hcls_step.toGlobalStrongStep
    have hsrc : (I.domWNUAlg d w hw_idem hpoly z).IsTypedStrongStep .linear σ
        {a | a.val ∈ D₁ z} {a | a.val ∈ B} :=
      ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hlin_σ, hcls_step⟩
    have htz : (I.domWNUAlg d w hw_idem hpoly z).HasTaylorTerm := hv₀z ▸ ht v₀
    have hraw : (M.domWNUAlg d w hw_idem hpolyM v₀).IsTypedStrongStep .linear σ'
        {a | a.val ∈ D₁ z} {a | a.val ∈ B} :=
      isTypedStrongStep_preimage_of_surjHom (A := M.domWNUAlg d w hw_idem hpolyM v₀)
        (Q := I.domWNUAlg d w hw_idem hpoly z)
        (hasTaylorTerm_domWNUAlg_of_domEq hw_idem hdom_v₀ htz) htz
        (fun a => ⟨a.val, hdom_v₀.subset a.property⟩)
        (fun {n} g _ => match n, g with | _, ⟨rfl⟩ => Subtype.ext rfl)
        (fun a => ⟨⟨a.val, hdom_v₀.symm.subset a.property⟩, rfl⟩) hsrc
    simpa only [E_F, (Finset.mem_sdiff.mp hv₀).2, (Finset.mem_sdiff.mp hv₀).1, E₀, E_r, hv₀z,
      ↓reduceIte] using hraw
  have hρ_upd (v : Fin M.numVars) : ρ v ∈ Function.update E_F v₀ (E_r v₀) v := by
    rcases eq_or_ne v v₀ with rfl | hne
    · rw [Function.update_self]
      exact hρ_Er v
    · rw [Function.update_of_ne hne]
      exact (hEF_cases v).elim
        (fun h => h.symm ▸ by
          by_cases hzv : SK v = z
          · exact hzv ▸ ((ite_eq_left hzv : E_r v = B) ▸ hρ_Er v : ρ v ∈ B).choose_spec.1
          · exact (ite_eq_right hzv : E_r v = D₁ (SK v)) ▸ hρ_Er v)
        fun ⟨hzv, h⟩ => h.symm ▸ ((ite_eq_left hzv : E_r v = B) ▸ hρ_Er v)
  obtain ⟨hlin', δ', hδ', hdiag'⟩ := (exists_bridge_of_subdirect_step hw_idem hwfM hpolyM
    (fun v => hasTaylorTerm_domWNUAlg_of_domEq hw_idem (hdomM v) (ht v))
    hsdM hE_gs kM i' hirrM v₀ hstep_v₀ hF'ne hF'emp
    ⟨ρ, hρdom, a', hρ_upd, hρrest, ha'R, ha'ω⟩).2.2 rfl
  obtain ⟨p, hp, hpair_ext⟩ := hpath v₀ (Finset.mem_sdiff.mp hv₀).1
  have hdiag_p (a : M.domSet d v₀.val) (b : M.domSet d cM.scope[i'.val])
      (hab : (a.val, b.val) ∈ pathRel d p) : (a, b) ∈ bridgeDiag δ' := by
    obtain ⟨τ, hτ, hτv₀, hτx'⟩ := hpair_ext a b hab
    exact (Prod.ext (Subtype.ext hτv₀.symm) (Subtype.ext hτx'.symm) :
      (a, b) = (⟨τ v₀, hτ.1 v₀⟩, ⟨τ ⟨cM.scope[i'.val], hscM i'⟩, hτ.1 _⟩)) ▸ hdiag' τ hτ
  have hlin_fin := (copy_coordinate e hdom_perm hr hc hcM hpoly hpolyM hw_idem
    (fun _ A R => A.IsLinearCong R) i').mp hlin'
  obtain ⟨δ_fin, hδ_fin, hdiag_fin⟩ := copy_coordinate_bridge e hdom_perm hr hc hcM hpoly hpolyM
    hw_idem i' hdom_v₀
    (fun _ _ _ _ hu hv => iff_of_eq (congrArg (· ∈ σ) (Prod.ext (Subtype.ext hu) (Subtype.ext hv))))
    hδ' hdiag_p
  exact ⟨hlin_fin, p, δ_fin, hp, hδ_fin, hdiag_fin⟩

/-! ### Core-weakening bridge extraction from a dividing fibre -/

/-- The first failing copy of a variable must lie in a tree rooted at an active variable.
Otherwise replace the entire tree, including its root, by the corresponding part of a lift
of an arbitrary assignment in the lower box; no core constraint sees the replacement. -/
theorem active_root_of_failed_update {d : ℕ} {J K : MultiSortedCSP}
    {T : Fin J.numVars → MultiSortedCSP}
    {ι : ∀ y, Fin (T y).numVars → Fin K.numVars} {r : Fin J.numVars → Fin K.numVars}
    (root : ∀ y, ∃ u, ι y u = r y)
    (disj : ∀ y y' u u', ι y u = ι y' u' → y = y')
    (sol : ∀ t, t ∈ K.solutionSet d ↔ t ∘ r ∈ J.solutionSet d ∧
      ∀ y, t ∘ ι y ∈ (T y).solutionSet d)
    {E : Fin K.numVars → Set (Fin d)} {v : Fin K.numVars} {G : Set (Fin d)}
    (hit : (K.solutionSet d ∩ {t | ∀ x, t x ∈ E x}).Nonempty)
    (miss : K.solutionSet d ∩ {t | ∀ x, t x ∈ Function.update E v G x} = ∅)
    (y : Fin J.numVars) (u : Fin (T y).numVars) (hu : ι y u = v)
    (s : Fin K.numVars → Fin d) (hs : s ∘ ι y ∈ (T y).solutionSet d)
    (hd : s (r y) ∈ J.domSet d y.val) (box : ∀ x, s x ∈ Function.update E v G x) :
    ∃ (k : Fin J.constraints.length) (l : Fin J.constraints[k].scope.length),
      J.constraints[k].scope[l.val] = y.val := by
  classical
  by_contra hn
  obtain ⟨t, ht, he⟩ := hit
  obtain ⟨hj, ht'⟩ := (sol t).mp ht
  let f (x) := if x ∈ Set.range (ι y) then s x else t x
  have inside (a) : f (ι y a) = s (ι y a) := ite_eq_left ⟨a, rfl⟩
  have outside (b) (hb : b ≠ y) (a) : f (ι b a) = t (ι b a) :=
    ite_eq_right fun ⟨w, e⟩ => hb (disj _ _ _ _ e).symm
  have same (b) (hb : b ≠ y) : f (r b) = t (r b) := by
    obtain ⟨a, e⟩ := root b
    rw [← e, outside b hb]
  apply Set.notMem_empty f
  rw [← miss]
  refine ⟨(sol f).mpr ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro b
    by_cases e : b = y
    · subst b
      obtain ⟨a, ha⟩ := root y
      rw [Function.comp_apply, ← ha, inside, ha]
      exact hd
    rw [Function.comp_apply, same b e]
    exact hj.1 b
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨sc, rel⟩ := hj.2 _ hc
    refine ⟨sc, ?_⟩
    convert rel using 1
    exact funext fun l => same ⟨_, sc l⟩ fun e => hn ⟨⟨k, hk⟩, l, congrArg Fin.val e⟩
  · intro b
    by_cases e : b = y
    · subst b
      exact (show f ∘ ι y = s ∘ ι y from funext inside) ▸ hs
    exact (show f ∘ ι b = t ∘ ι b from funext (outside b e)) ▸ ht' b
  · intro x
    by_cases h : x ∈ Set.range (ι y)
    · exact (show f x = s x from ite_eq_left h) ▸ box x
    have ne : x ≠ v := fun e => h ⟨u, hu.trans e.symm⟩
    rw [show f x = t x from ite_eq_right h, Function.update_of_ne ne]
    exact he x

/-- Telescope only copies of `z`, recording the source of every intermediate domain so the
algebraic step can be transported after constraint deduplication. -/
theorem telescope_fibre_copies {d : ℕ} {I K : MultiSortedCSP}
    (S : Fin K.numVars → Fin I.numVars) {D : Fin I.numVars → Set (Fin d)}
    (z : Fin I.numVars) {G : Set (Fin d)} (sub : G ⊆ D z)
    (hit : (K.solutionSet d ∩ {t | ∀ v, t v ∈ D (S v)}).Nonempty)
    (miss : K.solutionSet d ∩ {t | ∀ v, t v ∈ Function.update D z G (S v)} = ∅) :
    ∃ (E : Fin K.numVars → Set (Fin d)) (v : Fin K.numVars), S v = z ∧ E v = D z ∧
      (∀ x, E x = D (S x) ∨ S x = z ∧ E x = G) ∧
      (K.solutionSet d ∩ {t | ∀ x, t x ∈ E x}).Nonempty ∧
      K.solutionSet d ∩ {t | ∀ x, t x ∈ Function.update E v G x} = ∅ ∧
      ∀ x, Function.update D z G (S x) ⊆ Function.update E v G x := by
  let Z := Finset.univ.filter fun x => S x = z
  let F := Function.update D z G
  obtain ⟨A, az, sat, v, hv, no⟩ := exists_single_var_box_step Z (fun x hx =>
    (Function.update_of_ne (fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) ..).symm)
    hit miss
  let E (x) := if x ∈ A then F (S x) else D (S x)
  obtain ⟨mem, out⟩ := Finset.mem_sdiff.mp hv
  have eq := (Finset.mem_filter.mp mem).2
  have fe : F (S v) = G := by simp only [F, eq, Function.update_self]
  have casesE (x) : E x = D (S x) ∨ S x = z ∧ E x = G := by
    by_cases h : x ∈ A
    · have hx := (Finset.mem_filter.mp (az h)).2
      exact .inr ⟨hx, by simp only [E, h, ↓reduceIte, F, hx, Function.update_self]⟩
    exact .inl (ite_eq_right h)
  refine ⟨E, v, eq, (ite_eq_right out : E v = D (S v)).trans (congrArg D eq), casesE, sat,
    fe ▸ no, ?_⟩
  intro x
  by_cases e : x = v
  · subst x
    rw [Function.update_self, eq, Function.update_self]
  rw [Function.update_of_ne e]
  rcases casesE x with h | ⟨h, e'⟩
  · rw [h]
    by_cases hx : S x = z
    · rw [hx, Function.update_self]
      exact sub
    rw [Function.update_of_ne hx]
  rw [h, e', Function.update_self]

/-- Project a simple tree path to `I`; every eligible pair `(a, b)` in its path relation is
realized by a global solution of the attachment `K`. -/
theorem path_realized_in_attachment {d : ℕ} {I K T : MultiSortedCSP}
    {φ : Fin T.numVars → Fin I.numVars} {ι : Fin T.numVars → Fin K.numVars}
    (wf : T.WellFormed d) (one : T.Is1Consistent d) (ac : T.incidenceGraph.IsAcyclic)
    (conn : T.incidenceGraph.Connected) (cov : T.IsCovering d I φ)
    (ext : ∀ s ∈ T.solutionSet d, ∃ t ∈ K.solutionSet d, t ∘ ι = s)
    (u r : Fin T.numVars) {v x : Fin K.numVars} {z : Fin I.numVars} {y : ℕ}
    (hu : ι u = v) (hr : ι r = x) (hz : φ u = z) (hy : (φ r).val = y) :
    ∃ p, I.IsPath z.val y p ∧ ∀ a b : Fin d, a ∈ I.domSet d z.val → (a, b) ∈ pathRel d p →
      ∃ t ∈ K.solutionSet d, t v = a ∧ t x = b := by
  obtain ⟨q, hq, realize⟩ := exists_simple_path_pair_extends_of_acyclic wf one ac conn u r
  obtain ⟨p, hp, sub⟩ := (MultiSortedCSP.isCovering_spec.{0} cov).2.1 hq
  rw [hz, hy] at hp
  refine ⟨p, hp, fun a b ha hab => ?_⟩
  obtain ⟨s, hs, hsu, hsr⟩ := realize a b ((cov.1 u).symm.subset (hz.symm ▸ ha)) (sub.subset hab)
  obtain ⟨t, ht, eq⟩ := ext s hs
  exact ⟨t, ht, (congrArg t hu.symm).trans ((congrFun eq u).trans hsu),
    (congrArg t hr.symm).trans ((congrFun eq r).trans hsr)⟩

/-- Transport a linear fibre step to the selected copy in `K`, keeping the congruence explicit. -/
theorem linear_step_on_copy {d m : ℕ} [NeZero m] {I K : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} {hi : ∀ a, w (fun _ => a) = a}
    {pi : I.HasPolymorphism d w} (pk : K.HasPolymorphism d w)
    {D : Fin I.numVars → Set (Fin d)} {S : Fin K.numVars → Fin I.numVars}
    (hD : ∀ x, (I.domWNUAlg d w hi pi (S x)).IsGlobalStrongSubalg Set.univ
      {a | a.val ∈ D (S x)})
    {z : Fin I.numVars} {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (ht : (I.domWNUAlg d w hi pi z).HasTaylorTerm)
    (lin : (I.domWNUAlg d w hi pi z).IsLinearCong σ) {G : Set (Fin d)}
    (step : (I.domWNUAlg d w hi pi z).IsDividingStep σ {a | a.val ∈ D z} {a | a.val ∈ G})
    (dom : ∀ x, K.domSet d x.val = I.domSet d (S x).val)
    {E : Fin K.numVars → Set (Fin d)} {v : Fin K.numVars} (hv : S v = z) (ev : E v = D z)
    (src : ∀ x, E x = D (S x) ∨ S x = z ∧ E x = G) :
    let h := (dom v).trans (congrArg (I.domSet d ∘ Fin.val) hv)
    let ξ : SetRel (K.domSet d v.val) (K.domSet d v.val) :=
      {q | (⟨q.1.val, h.subset q.1.property⟩, ⟨q.2.val, h.subset q.2.property⟩) ∈ σ}
    (∀ x, (K.domWNUAlg d w hi pk x).IsGlobalStrongSubalg Set.univ {a | a.val ∈ E x}) ∧
      (K.domWNUAlg d w hi pk v).IsTypedStrongStep .linear ξ {a | a.val ∈ E v} {a | a.val ∈ G} := by
  intro h ξ
  have g := step.toGlobalStrongStep
  constructor
  · intro x
    rcases src x with eq | ⟨e, eq⟩
    · rw [eq]
      exact domWNUAlg_prop_of_domEq (hpolyI := pi) (hpolyJ := pk) hi (dom x)
        (fun _ A => A.IsGlobalStrongSubalg Set.univ {a | a.val ∈ D (S x)}) (hD x)
    rw [eq]
    exact domWNUAlg_prop_of_domEq (hpolyI := pi) (hpolyJ := pk) hi
      ((dom x).trans (congrArg (I.domSet d ∘ Fin.val) e))
      (fun _ A => A.IsGlobalStrongSubalg Set.univ {a | a.val ∈ G})
      ((hv ▸ hD v).trans (.step g (.refl g.2.1 g.2.2.2.1)))
  · rw [ev]
    have raw : (I.domWNUAlg d w hi pi z).IsTypedStrongStep .linear σ
        {a | a.val ∈ D z} {a | a.val ∈ G} := ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, lin, step⟩
    exact isTypedStrongStep_preimage_of_surjHom (A := K.domWNUAlg d w hi pk v)
      (Q := I.domWNUAlg d w hi pi z) (hasTaylorTerm_domWNUAlg_of_domEq hi h ht) ht
      (fun a => ⟨a.val, h.subset a.property⟩)
      (fun {n} g _ => match n, g with | _, ⟨rfl⟩ => Subtype.ext rfl)
      (fun a => ⟨⟨a.val, h.symm.subset a.property⟩, rfl⟩) raw

/-- Deduplicate the core constraint copy at the active root `y`, extract a congruence bridge from
the telescoped linear step on `v`, realize the projected tree path, and transport back to `J`. -/
theorem dedup_bridge_on_attachment {d m : ℕ} [NeZero m] {I L : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hi : ∀ a, w (fun _ => a) = a)
    {pi : I.HasPolymorphism d w}
    (ht : ∀ x, (I.domWNUAlg d w hi pi x).HasTaylorTerm)
    {D : Fin I.numVars → Set (Fin d)} (hD : IsGlobalStrongReduction I w hi pi D)
    {z : Fin I.numVars} {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (lin : (I.domWNUAlg d w hi pi z).IsLinearCong σ) {G : Set (Fin d)}
    (step : (I.domWNUAlg d w hi pi z).IsDividingStep σ {a | a.val ∈ D z} {a | a.val ∈ G})
    (J : CritWeakening d I w hi) (ex : IsExpandedCovering d J.toCSP I (Fin.cast J.weak.1))
    (sd : IsSubdirectSolutionSet d J.toCSP)
    (conn : IsConnectedLinearType J.toCSP w hi J.wf J.poly)
    {T : Fin I.numVars → MultiSortedCSP} {φ : ∀ x, Fin (T x).numVars → Fin I.numVars}
    {r : ∀ x, Fin (T x).numVars} (ft : ∀ x, (T x).WellFormed d) (ot : ∀ x, (T x).Is1Consistent d)
    (lt : ∀ x, (T x).isLocallyNonempty = true) (ac : ∀ x, (T x).incidenceGraph.IsAcyclic)
    (ct : ∀ x, (T x).incidenceGraph.Connected) (cov : ∀ x, (T x).IsCovering d I (φ x))
    (root : ∀ x, φ x (r x) = x)
    {S : Fin L.numVars → Fin I.numVars} {j : Fin J.toCSP.numVars → Fin L.numVars}
    {ι : ∀ y : Fin J.toCSP.numVars, Fin (T (y.cast J.weak.1)).numVars → Fin L.numVars}
    (fl : L.WellFormed d) (pl : L.HasPolymorphism d w) (el : IsExpandedCovering d L I S)
    (sj : ∀ y, S (j y) = y.cast J.weak.1) (st : ∀ y v, S (ι y v) = φ (y.cast J.weak.1) v)
    (jr : ∀ y, j y = ι y (r (y.cast J.weak.1)))
    (cover : ∀ x : Fin L.numVars, ∃ y, ∃ u, ι y u = x)
    (disj : ∀ y₁ y₂ v₁ v₂, ι y₁ v₁ = ι y₂ v₂ → ∃ hy : y₁ = y₂, hy ▸ v₁ = v₂)
    (sol : ∀ s : Fin L.numVars → Fin d,
      s ∈ L.solutionSet d ↔
        (s ∘ j) ∈ J.toCSP.solutionSet d ∧ ∀ y, (s ∘ ι y) ∈ (T (y.cast J.weak.1)).solutionSet d)
    {A : Fin I.numVars → Set (Fin d)} (ha : IsOneConsistentFamily d I A)
    (liftA : ∀ τ : Fin J.toCSP.numVars → Fin d, (∀ y, τ y ∈ A (y.cast J.weak.1)) →
      ∃ s : Fin L.numVars → Fin d, s ∘ j = τ ∧
        (∀ y, (s ∘ ι y) ∈ (T (y.cast J.weak.1)).solutionSet d) ∧ ∀ x, s x ∈ A (S x))
    (casesL : ∀ c ∈ L.constraints,
      (∃ cJ ∈ J.toCSP.constraints, ∃ hlen : c.scope.length = cJ.scope.length,
        (∀ i : Fin cJ.scope.length, ∃ h : cJ.scope[i.val] < J.toCSP.numVars,
          c.scope[i.val]'(by omega) = (j ⟨cJ.scope[i.val], h⟩).val) ∧
        ∀ t : Fin cJ.scope.length → Fin d,
          t ∈ cJ.relSet d ↔ (fun i : Fin c.scope.length => t (i.cast hlen)) ∈ c.relSet d) ∨
      ∃ y : Fin J.toCSP.numVars,
        (∀ i : Fin c.scope.length, ∃ h : c.scope[i.val] < L.numVars,
          ∃ v : Fin (T (y.cast J.weak.1)).numVars, ι y v = ⟨c.scope[i.val], h⟩) ∧
        ∀ s : Fin L.numVars → Fin d, (s ∘ ι y) ∈ (T (y.cast J.weak.1)).solutionSet d →
          ∃ h : ∀ i : Fin c.scope.length, c.scope[i.val] < L.numVars,
            (fun i : Fin c.scope.length => s ⟨c.scope[i.val], h i⟩) ∈ c.relSet d)
    (cr : J.toCSP.IsCrucialFor d w hi J.wf J.poly {t | ∀ x, t x ∈ A (x.cast J.weak.1)})
    {E : Fin L.numVars → Set (Fin d)} {v : Fin L.numVars} (vz : S v = z) (ev : E v = D z)
    (src : ∀ x, E x = D (S x) ∨ S x = z ∧ E x = G)
    (ok : (L.solutionSet d ∩ {t | ∀ x, t x ∈ E x}).Nonempty)
    (no : L.solutionSet d ∩ {t | ∀ x, t x ∈ Function.update E v G x} = ∅)
    (lower : ∀ x, A (S x) ⊆ Function.update E v G x)
    {y : Fin J.toCSP.numVars} {u : Fin (T (y.cast J.weak.1)).numVars} (hu : ι y u = v)
    (k : Fin J.toCSP.constraints.length) (l : Fin J.toCSP.constraints[k].scope.length)
    (ly : J.toCSP.constraints[k].scope[l.val] = y.val)
    {b : MultiConstraint} (hb : b ∈ L.constraints)
    (len : b.scope.length = J.toCSP.constraints[k].scope.length)
    (sc : ∀ i : Fin J.toCSP.constraints[k].scope.length,
      ∃ h : J.toCSP.constraints[k].scope[i.val] < J.toCSP.numVars,
        b.scope[i.val]'(by omega) = (j ⟨J.toCSP.constraints[k].scope[i.val], h⟩).val)
    (rel : ∀ t : Fin J.toCSP.constraints[k].scope.length → Fin d,
      t ∈ J.toCSP.constraints[k].relSet d ↔
        (fun i : Fin b.scope.length => t (i.cast len)) ∈ b.relSet d) :
    let c := J.toCSP.constraints[k]
    let hc := (J.wf.2.2 c (List.getElem_mem k.isLt)).1
    let h := (MultiSortedCSP.isWeakeningOf_spec J.weak).1 z.val
    let ξ : SetRel (J.toCSP.domSet d z.val) (J.toCSP.domSet d z.val) :=
      {q | (⟨q.1.val, h.subset q.1.property⟩, ⟨q.2.val, h.subset q.2.property⟩) ∈ σ}
    ∃ p : List PathStep, I.IsPath z.val c.scope[l.val] p ∧
      ∃ δ : SetRel (J.toCSP.domSet d z.val × J.toCSP.domSet d z.val)
          (J.toCSP.domSet d c.scope[l.val] × J.toCSP.domSet d c.scope[l.val]),
        IsCongBridge (J.toCSP.domWNUAlg d w hi J.poly (z.cast J.weak.1.symm))
          (c.scopeAlg d J.toCSP w hi J.poly hc l) ξ (conAt (c.domRelSet d J.toCSP) l) δ ∧
        ∀ (a : J.toCSP.domSet d z.val) (b' : J.toCSP.domSet d c.scope[l.val]),
          (a.val, b'.val) ∈ pathRel d p → (a, b') ∈ bridgeDiag δ := by
  intro c hc h ξ
  have dom := (MultiSortedCSP.isWeakeningOf_spec J.weak).1
  obtain ⟨cs, fk, pk, eq, irr, _, τ, hd, a', inside, other, upd, tail⟩ :=
    dedup_bot_constraint_split J.weak hi fl pl el sj ha liftA casesL cr conn k l b hb len sc rel
  let K : MultiSortedCSP := ⟨L.numVars, L.domains, b :: cs⟩
  let k₀ : Fin K.constraints.length := ⟨0, Nat.succ_pos _⟩
  let i := l.cast len.symm
  have sdk : IsSubdirectSolutionSet d K := fun x a => by
    obtain ⟨ρ, hρ, e⟩ := bot_attachment_isSubdirect ex.1 el.1 st root ft ot lt ac cov jr cover disj
      (fun s h₁ h₂ => (sol s).mpr ⟨h₁, h₂⟩) sd x a
    exact ⟨ρ, eq.symm ▸ hρ, e⟩
  obtain ⟨gs, lin'⟩ := linear_step_on_copy (K := K) (S := S) (E := E) (D := D) (pi := pi) pk
    (fun x => hD.2 (S x)) (ht z) lin step el.1 vz ev src
  obtain ⟨_, δ, br, diag⟩ := (exists_bridge_of_subdirect_step hi fk pk
    (fun x => hasTaylorTerm_domWNUAlg_of_domEq hi (el.1 x) (ht (S x))) sdk gs k₀ i irr v lin'
    (eq.symm ▸ ok) (eq.symm ▸ no)
    ⟨τ, hd, a', fun x => lower x (inside x), other, upd, tail⟩).2.2 rfl
  have fb := (fk.2.2 b (List.getElem_mem k₀.isLt)).1
  let x : Fin L.numVars := ⟨b.scope[i.val], fb _ (List.getElem_mem i.isLt)⟩
  have xj : x = j y :=
    Fin.ext ((sc l).choose_spec.trans (congrArg (fun w => (j w).val) (Fin.ext ly)))
  obtain ⟨p, hp, realize⟩ := path_realized_in_attachment (K := L) (ι := ι y)
    (ft _) (ot _) (ac _) (ct _) (cov _)
    (fun _ hψ => bot_attachment_extend_tree_sol ex.1 root ft ot lt ac cov jr cover disj
      (fun s h₁ h₂ => (sol s).mpr ⟨h₁, h₂⟩) sd y hψ) u (r _) hu ((jr y).symm.trans xj.symm)
    ((st y u).symm.trans ((congrArg S hu).trans vz)) ((congrArg Fin.val (root _)).trans ly.symm)
  have dv := (el.1 v).trans (congrArg (I.domSet d ∘ Fin.val) vz)
  have path (a : K.domSet d v.val) (b' : K.domSet d x.val)
      (hab : (a.val, b'.val) ∈ pathRel d p) : (a, b') ∈ bridgeDiag δ := by
    obtain ⟨ρ, hρ, e₁, e₂⟩ := realize _ _ (dv.subset a.property) hab
    have hρ' : ρ ∈ K.solutionSet d := eq.symm ▸ hρ
    have ea : a = ⟨ρ v, hρ'.1 v⟩ := Subtype.ext e₁.symm
    have eb : b' = ⟨ρ x, hρ'.1 x⟩ := Subtype.ext e₂.symm
    rw [ea, eb]
    exact diag ρ hρ'
  have perm (n : Fin b.scope.length) :
      K.domSet d b.scope[n.val] = J.toCSP.domSet d c.scope[(finCongr len n).val] :=
    (congrArg (K.domSet d) (sc (finCongr len n)).choose_spec).trans ((el.1 _).trans
      ((congrArg (I.domSet d ∘ Fin.val) (sj _)).trans (dom _).symm))
  refine ⟨p, hp, ?_⟩
  exact copy_coordinate_bridge (x := z.cast J.weak.1.symm) (y := v) (σ := ξ) (R := pathRel d p)
    (finCongr len) perm rel hc fb J.poly pk hi i (dv.trans h.symm)
    (fun a b' a₁ b₁ ea eb => by
      have e₁ : (⟨a.val, dv.subset a.property⟩ : I.domSet d z.val) =
          ⟨a₁.val, h.subset a₁.property⟩ := Subtype.ext ea
      have e₂ : (⟨b'.val, dv.subset b'.property⟩ : I.domSet d z.val) =
          ⟨b₁.val, h.subset b₁.property⟩ := Subtype.ext eb
      exact Iff.of_eq (congrArg₂ (fun a b => (a, b) ∈ σ) e₁ e₂)) br path

/-- Trimming a dividing-step fibre `G` to `G ∩ D z` preserves its arc-consistency closure, yields
a 1-consistent family when nonempty, and forces the dividing congruence `σ` to be linear whenever
a subdirect connected linear-type weakening is satisfiable in `D` yet crucial in the closure. -/
theorem dividing_update_closure_props {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hi : ∀ a, w (fun _ => a) = a)
    (wf : I.WellFormed d) (one : I.Is1Consistent d) (pi : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hi pi x).HasTaylorTerm)
    {D : Fin I.numVars → Set (Fin d)} (hD : IsGlobalStrongReduction I w hi pi D)
    (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    {G : Set (Fin d)}
    (step : (I.domWNUAlg d w hi pi z).IsDividingStep σ {a | a.val ∈ D z} {a | a.val ∈ G})
    (J : CritWeakening d I w hi) (sd : IsSubdirectSolutionSet d J.toCSP)
    (conn : IsConnectedLinearType J.toCSP w hi J.wf J.poly)
    (sat : (J.toCSP.solutionSet d ∩ {t | ∀ x, t x ∈ D (x.cast J.weak.1)}).Nonempty)
    (hne : ∀ x, (arcConsistentClosure d I (Function.update D z G) x).Nonempty)
    (cr : J.toCSP.IsCrucialFor d w hi J.wf J.poly
      {t | ∀ x, t x ∈ arcConsistentClosure d I (Function.update D z G) (x.cast J.weak.1)}) :
    (I.domWNUAlg d w hi pi z).IsDividingStep σ {a | a.val ∈ D z} {a | a.val ∈ G ∩ D z} ∧
    arcConsistentClosure d I (Function.update D z (G ∩ D z)) =
      arcConsistentClosure d I (Function.update D z G) ∧
    IsOneConsistentFamily d I (arcConsistentClosure d I (Function.update D z G)) ∧
    (I.domWNUAlg d w hi pi z).IsLinearCong σ := by
  let G' : Set (Fin d) := G ∩ D z
  let F := Function.update D z G'
  have hGeq : {a : I.domSet d z.val | a.val ∈ G'} = {a | a.val ∈ G} :=
    Set.ext fun a => ⟨fun ha => ha.1, fun ha => ⟨ha, step.toGlobalStrongStep.2.2.1.subset ha⟩⟩
  have step' : (I.domWNUAlg d w hi pi z).IsDividingStep σ {a | a.val ∈ D z} {a | a.val ∈ G'} :=
    hGeq.symm ▸ step
  have hAeq : arcConsistentClosure d I F = arcConsistentClosure d I (Function.update D z G) := by
    have hdom (x : Fin I.numVars) (a : Fin d) (ha : a ∈ I.domSet d x.val) :
        a ∈ F x ↔ a ∈ Function.update D z G x := by
      by_cases hx : x = z
      · subst hx
        rw [show F x = G' from Function.update_self .., Function.update_self]
        exact Set.ext_iff.mp hGeq ⟨a, ha⟩
      · simp only [F, Function.update_of_ne hx]
    have hsub {U V : Fin I.numVars → Set (Fin d)}
        (h : ∀ x a, a ∈ I.domSet d x.val → a ∈ U x → a ∈ V x) (x : Fin I.numVars) :
        arcRound d I U x ⊆ arcRound d I V x :=
      fun a ⟨⟨haU, haD⟩, hc⟩ => ⟨⟨h x a haD haU, haD⟩, fun c hcm i hi =>
        let ⟨t, ht, hti, htd, hteq⟩ := hc c hcm i hi
        ⟨t, ht, hti, fun j => let ⟨hjD, hj, hjU⟩ := htd j; ⟨hjD, hj, h ⟨_, hj⟩ (t j) hjD hjU⟩,
          hteq⟩⟩
    have hrnd : arcRound d I F = arcRound d I (Function.update D z G) := funext fun x =>
      Set.Subset.antisymm (hsub (fun y a ha => (hdom y a ha).mp) x)
        (hsub (fun y a ha => (hdom y a ha).mpr) x)
    change (arcRound d I)^[I.numVars * d + 1] F = (arcRound d I)^[I.numVars * d + 1] _
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hrnd]
  have g := step'.toGlobalStrongStep
  have ha : IsOneConsistentFamily d I (arcConsistentClosure d I (Function.update D z G)) := by
    rw [← hAeq]
    refine (cor_existence_of_tree_coverings hi wf
      (isLocallyNonempty_of_isOneConsistentFamily wf hD.1) one pi ht (fun x => ?_)
      (hAeq.symm ▸ hne)).1
    by_cases hx : x = z
    · subst hx
      simpa only [F, Function.update_self] using (hD.2 x).trans (.step g (.refl g.2.1 g.2.2.2.1))
    · simpa only [F, Function.update_of_ne hx] using hD.2 x
  refine ⟨step', hAeq, ha, by_contra fun hnotlin => ?_⟩
  have dom := (MultiSortedCSP.isWeakeningOf_spec J.weak).1
  refine no_pc_box_linear_weakening hi wf one pi J.wf J.oneC J.poly J.weak
    (fun v => hasTaylorTerm_domWNUAlg_of_domEq hi (dom v.val) (ht (v.cast J.weak.1)))
    (D_top := F) hD (fun x => by
      by_cases hx : x = z
      · subst hx; simpa only [F, Function.update_self] using Set.inter_subset_right
      · simp only [F, Function.update_of_ne hx, Set.Subset.rfl])
    (fun x hne' => by
      have hx : x = z := by_contra fun h => hne' (Function.update_of_ne h G' D).symm
      subst hx
      rw [show F x = G' from Function.update_self ..]
      exact ⟨σ, g.1, g.2.1, g.2.2.1, g.2.2.2.1, ⟨step'.1.1, hnotlin⟩, step'⟩)
    sat (hAeq.symm ▸ ha) (hAeq.symm ▸ cr) sd conn

/-- A subdirect connected linear-type critical weakening that loses feasibility upon closing a
dividing fibre has a congruence bridge from that fibre to some active core coordinate, with a
witnessing path in the original instance. -/
public theorem exists_bridge_to_active_root {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hi : ∀ a, w (fun _ => a) = a)
    (wf : I.WellFormed d) (one : I.Is1Consistent d) (pi : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hi pi x).HasTaylorTerm)
    {D : Fin I.numVars → Set (Fin d)} (hD : IsGlobalStrongReduction I w hi pi D)
    (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    {G : Set (Fin d)}
    (step : (I.domWNUAlg d w hi pi z).IsDividingStep σ {a | a.val ∈ D z} {a | a.val ∈ G})
    (J : CritWeakening d I w hi) (sd : IsSubdirectSolutionSet d J.toCSP)
    (conn : IsConnectedLinearType J.toCSP w hi J.wf J.poly)
    (sat : (J.toCSP.solutionSet d ∩ {t | ∀ x, t x ∈ D (x.cast J.weak.1)}).Nonempty) :
    let A := arcConsistentClosure d I (Function.update D z G)
    (∀ x, (A x).Nonempty) →
    J.toCSP.IsCrucialFor d w hi J.wf J.poly {t | ∀ x, t x ∈ A (x.cast J.weak.1)} →
    let h := (MultiSortedCSP.isWeakeningOf_spec J.weak).1 z.val
    let ξ : SetRel (J.toCSP.domSet d z.val) (J.toCSP.domSet d z.val) :=
      {q | (⟨q.1.val, h.subset q.1.property⟩, ⟨q.2.val, h.subset q.2.property⟩) ∈ σ}
    ∃ (k : Fin J.toCSP.constraints.length) (l : Fin J.toCSP.constraints[k].scope.length)
      (p : List PathStep),
      let c := J.toCSP.constraints[k]
      let hc := (J.wf.2.2 c (List.getElem_mem k.isLt)).1
      I.IsPath z.val c.scope[l.val] p ∧
      ∃ δ : SetRel (J.toCSP.domSet d z.val × J.toCSP.domSet d z.val)
          (J.toCSP.domSet d c.scope[l.val] × J.toCSP.domSet d c.scope[l.val]),
        IsCongBridge (J.toCSP.domWNUAlg d w hi J.poly (z.cast J.weak.1.symm))
          (c.scopeAlg d J.toCSP w hi J.poly hc l) ξ (conAt (c.domRelSet d J.toCSP) l) δ ∧
        ∀ (a : J.toCSP.domSet d z.val) (b : J.toCSP.domSet d c.scope[l.val]),
          (a.val, b.val) ∈ pathRel d p → (a, b) ∈ bridgeDiag δ := by
  intro A hne cr h ξ
  classical
  let F := Function.update D z (G ∩ D z)
  obtain ⟨step', hAeq', ha, lin⟩ :=
    dividing_update_closure_props hi wf one pi ht hD z step J sd conn sat hne cr
  have hAeq : arcConsistentClosure d I F = A := hAeq'
  have ex : IsExpandedCovering d J.toCSP I (Fin.cast J.weak.1) :=
    IsExpandedCovering.of_isWeakeningOf J.wf J.weak fun c hc => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      exact (J.crit ⟨k, hk⟩).1
  choose T φ r ft ot lt ac ct cov root block using fun x : Fin I.numVars =>
    exists_universal_blocking_tree wf (isLocallyNonempty_of_isOneConsistentFamily wf ha) one x
      ({()} : Finset Unit) (fun _ => F)
  obtain ⟨L, S, j, ι, fl, _, el, _, sj, st, _, _, jr, cover, disj, sol, lift, copy, casesL, pl⟩ :=
    exists_bot_attachment wf one J.wf J.oneC ex T φ r root ft ac cov
  have hit : (L.solutionSet d ∩ {t | ∀ v, t v ∈ D (S v)}).Nonempty := by
    obtain ⟨s, hs, box⟩ := sat
    obtain ⟨t, e, trees, ht'⟩ := lift D hD.1 s box
    exact ⟨t, (sol t).mpr ⟨e.symm ▸ hs, trees⟩, ht'⟩
  have miss : L.solutionSet d ∩ {t | ∀ v, t v ∈ F (S v)} = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨t, ht', box⟩
    obtain ⟨hj, trees⟩ := (sol t).mp ht'
    refine Set.notMem_empty (t ∘ j) (cr.1 ▸ ⟨hj, fun y => ?_⟩)
    rw [Function.comp_apply, jr, ← hAeq]
    exact block _ () (Finset.mem_singleton_self _) _ (trees y) fun l => st y l ▸ box _
  obtain ⟨E, v, vz, ev, src, ok, no, le⟩ :=
    telescope_fibre_copies (I := I) (K := L) S z Set.inter_subset_right hit miss
  have lower (x) (a : Fin d) (mem : a ∈ A (S x)) :=
    le x (arcRound_iter_subset (I := I) F (I.numVars * d + 1) _ (hAeq.symm ▸ mem))
  obtain ⟨y, u, hu⟩ := cover v
  choose s hs using ha.1
  obtain ⟨t, _, trees, box⟩ := lift A ha (s ∘ Fin.cast J.weak.1) (fun b => hs _)
  obtain ⟨k, l, ly⟩ := active_root_of_failed_update (T := fun b => T (b.cast J.weak.1))
    (ι := ι) (fun b => ⟨_, (jr b).symm⟩) (fun _ _ _ _ e => (disj _ _ _ _ e).choose) sol ok no
    y u hu t (trees y) ((ex.1 y).symm.subset (sj y ▸ ha.2.1 _ (box (j y))))
    (fun x => lower x _ (box x))
  obtain ⟨b, hb, len, sc, rel⟩ := copy J.toCSP.constraints[k] (List.getElem_mem k.isLt)
  exact ⟨k, l, dedup_bridge_on_attachment hi ht hD lin step' J ex sd conn ft ot lt ac ct cov root
    fl (pl J.poly pi) el sj st jr cover disj sol ha (lift A ha) casesL cr vz ev src ok no
    (fun x _ hm => lower x _ hm) hu k l ly hb len sc rel⟩

end Cslib.Complexity.FinCSP
