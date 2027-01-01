/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ExpandedCovering
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Irreducible
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.NonlinearStrategy.ArcClosure
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.Covers
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.Expanded
public import CslibFrontier.Logics.Polymorphism.Parallelogram

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.BridgeLemma
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.Omega
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.Replica
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.TreeCover
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.TypedProj
import CslibFrontier.Logics.Polymorphism.StrongSubalg
import CslibFrontier.Logics.Polymorphism.StrongSubalgTypes.CrucialMultiDividing

/-!
# Simultaneous Strong Induction for Global Strong Cruciality and Step Soundness

Internal support module for finite-domain CSP reduction soundness formalizing the simultaneous
strong induction on `totalBoxCard` (`zhuk_strong_induction`):
* `ZhukStrongCrucialAt d m K`: any cycle-consistent, irreducible special-WNU instance `I` crucial
  in a 1-consistent global strong reduction `D₁ ≪ D` with `totalBoxCard D₁ ≤ K` satisfies the
  parallelogram property on every constraint `(1a)` and is either a connected linear-type instance
  with subdirect solution set `(1b)` or admits a 1-consistent expanded covering `J` crucial in
  `D₁ ∘ S` containing a nonempty linked connected linear-type subinstance `Υ` with non-subdirect
  solution set `(1c)`.
* `ZhukStrongStepSoundnessAt d m K`: two-stage soundness for uniform binary-absorbing or central
  1-consistent reductions `D₂ ≤_T D₁ ≪ D` with `totalBoxCard D₂ ≤ K`.

## Main definitions

* `Cslib.Complexity.FinCSP.ZhukStrongCrucialAt`
* `Cslib.Complexity.FinCSP.ZhukStrongStepSoundnessAt`

## Main results

* `Cslib.Complexity.FinCSP.zhuk_strong_induction`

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

/-- Crucial-instance structural statement indexed by `totalBoxCard D₁ ≤ K`: every constraint has
the parallelogram property, and either `I` has subdirect solution set and `IsConnectedLinearType`
(`1b`), or there is a 1-consistent expanded covering `J` crucial in `D₁ ∘ S` containing a nonempty
linked connected linear-type subinstance `Υ` with non-subdirect solution set (`1c`). -/
@[expose] def ZhukStrongCrucialAt (d m K : ℕ) [NeZero m] : Prop :=
  ∀ {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (_hcc : I.IsCycleConsistent d) (_hirr : I.IsIrreducible d)
    (hpoly : I.HasPolymorphism d w)
    (_hspec : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsSpecialWNUTerm (wnuTerm m))
    {D₁ : Fin I.numVars → Set (Fin d)},
    totalBoxCard D₁ ≤ K →
    IsGlobalStrongReduction I w hw_idem hpoly D₁ →
    I.IsCrucialFor d w hw_idem hwf hpoly {σ | ∀ x, σ x ∈ D₁ x} →
    (∀ k : Fin I.constraints.length, HasParallelogram (I.constraints[k].domRelSet d I)) ∧
    ((IsSubdirectSolutionSet d I ∧ IsConnectedLinearType I w hw_idem hwf hpoly) ∨
     (∃ (J : MultiSortedCSP) (S : Fin J.numVars → Fin I.numVars)
        (hwfJ : J.WellFormed d) (hpolyJ : J.HasPolymorphism d w)
        (Υ : MultiSortedCSP) (hwfΥ : Υ.WellFormed d) (hpolyΥ : Υ.HasPolymorphism d w),
        IsExpandedCovering d J I S ∧ J.Is1Consistent d ∧
        J.IsCrucialFor d w hw_idem hwfJ hpolyJ {σ | ∀ x, σ x ∈ D₁ (S x)} ∧
        Υ.numVars = J.numVars ∧ Υ.domains = J.domains ∧
        (∀ c ∈ Υ.constraints, c ∈ J.constraints) ∧
        Υ.IsCycleConsistent d ∧ Υ.isLocallyNonempty = true ∧
        Υ.IsActiveLinked d ∧ Υ.constraints ≠ [] ∧
        ¬ IsSubdirectSolutionSet d Υ ∧
        IsConnectedLinearType Υ w hw_idem hwfΥ hpolyΥ))

/-- Two-stage step soundness `D₂ ≤_T D₁ ≪ D` (`T = BA` or `T = C` uniformly across all variables),
indexed by `totalBoxCard D₂ ≤ K`. -/
@[expose] def ZhukStrongStepSoundnessAt (d m K : ℕ) [NeZero m] : Prop :=
  ∀ {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (_hwf : I.WellFormed d) (_hcc : I.IsCycleConsistent d) (_hirr : I.IsIrreducible d)
    (hpoly : I.HasPolymorphism d w)
    (_hspec : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsSpecialWNUTerm (wnuTerm m))
    {D₁ D₂ : Fin I.numVars → Set (Fin d)}
    (hsub₁ : IsSubalgFamily I w hw_idem hpoly D₁),
    totalBoxCard D₂ ≤ K →
    IsGlobalStrongReduction I w hw_idem hpoly D₁ →
    IsOneConsistentFamily d I D₂ →
    (∀ x, D₂ x ⊆ D₁ x) →
    ((∀ x, (hsub₁ x).2.2.subtypeAlg.IsBinAbsorbing {a | a.val.val ∈ D₂ x}) ∨
     (∀ x, (hsub₁ x).2.2.subtypeAlg.IsCentralSubalg {a | a.val.val ∈ D₂ x})) →
    (I.solutionSet d ∩ {σ | ∀ x, σ x ∈ D₁ x}).Nonempty →
    (I.solutionSet d ∩ {σ | ∀ x, σ x ∈ D₂ x}).Nonempty

end

/-! ### Internal inductive decomposition -/

/-- No instance can be crucial for a 1-consistent family `D₁` whose every coordinate is a
subsingleton (including `numVars = 0` and nullary constraints). -/
theorem zhukStrongCrucial_of_subsingleton {d m : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    {D₁ : Fin I.numVars → Set (Fin d)}
    (hred : IsOneConsistentFamily d I D₁)
    (hss : ∀ x : Fin I.numVars, (D₁ x).Subsingleton)
    (hcruc : I.IsCrucialFor d w hw_idem hwf hpoly {σ | ∀ x, σ x ∈ D₁ x}) : False := by
  choose σ hσD using hred.1
  refine Set.eq_empty_iff_forall_notMem.mp hcruc.1 σ ⟨⟨fun x => hred.2.1 x (hσD x), ?_⟩, hσD⟩
  intro c hc
  have hsc := (hwf.2.2 c hc).1
  refine ⟨fun i => hsc _ (List.getElem_mem i.isLt), ?_⟩
  obtain ⟨hwfR, hdomR⟩ := restrictAllDoms_spec hwf D₁
  obtain ⟨t, ht⟩ := (((restrictAllDoms d I D₁).isLocallyNonempty_iff hwfR).mp hred.2.2.2).2 _
    (List.mem_map_of_mem hc)
  obtain ⟨htc, htD, _⟩ := ((filterConstraint_spec _ (hwf.2.2 c hc)).2 t).mp ht
  have hteq : (fun i : Fin c.scope.length =>
      σ ⟨c.scope[i.val], hsc _ (List.getElem_mem i.isLt)⟩) = t := by
    funext i
    let xi : Fin I.numVars := ⟨c.scope[i.val], hsc _ (List.getElem_mem i.isLt)⟩
    have hti : t i ∈ (restrictAllDoms d I D₁).domSet d xi.val := htD i
    rw [hdomR xi] at hti
    exact hss xi (hσD xi) hti.2
  rwa [hteq]

/-- Pull back `IsSubdirectSolutionSet` and `IsConnectedLinearType` from `J` to `I` when `J` has
the same variables and domains as `I` and contains a permuted copy of every constraint of `I`. -/
theorem subdirect_connectedLinearType_of_copies {d m : ℕ} [NeZero m] {I J : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfI : I.WellFormed d) (hwfJ : J.WellFormed d)
    (hpolyI : I.HasPolymorphism d w) (hpolyJ : J.HasPolymorphism d w)
    (hnum : J.numVars = I.numVars) (hdom : J.domains = I.domains)
    (hcopy : ∀ k₀ : Fin I.constraints.length,
      ∃ (k' : Fin J.constraints.length)
        (e : Fin J.constraints[k'].scope.length ≃ Fin I.constraints[k₀].scope.length),
        (∀ i, I.constraints[k₀].scope[(e i).val] = J.constraints[k'].scope[i.val]) ∧
        ∀ t : Fin I.constraints[k₀].scope.length → Fin d,
          t ∈ I.constraints[k₀].relSet d ↔ t ∘ e ∈ J.constraints[k'].relSet d)
    (hJsd : IsSubdirectSolutionSet d J)
    (hJconn : IsConnectedLinearType J w hw_idem hwfJ hpolyJ) :
    IsSubdirectSolutionSet d I ∧ IsConnectedLinearType I w hw_idem hwfI hpolyI := by
  obtain ⟨n, ds, csI⟩ := I
  obtain ⟨n', ds', csJ⟩ := J
  dsimp only at hnum hdom
  subst n' ds'
  let I : MultiSortedCSP := ⟨n, ds, csI⟩
  let J : MultiSortedCSP := ⟨n, ds, csJ⟩
  have fwd (b) (hb : b ∈ I.constraints) :
      ∃ c ∈ J.constraints, Replica d (id : Fin n → Fin n) b c := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨k, e, sc, rel⟩ := hcopy ⟨j, hj⟩
    exact ⟨_, List.getElem_mem k.isLt, e, fun i =>
      ⟨(hwfI.2.2 _ (List.getElem_mem hj)).1 _ (List.getElem_mem (e i).isLt), (sc i).symm⟩, rel⟩
  have back (b) (hb : b ∈ I.constraints) :
      ∃ c ∈ J.constraints, Replica d (id : Fin n → Fin n) c b := by
    obtain ⟨c, hc, e, sc, rel⟩ := fwd b hb
    refine ⟨c, hc, e.symm, fun i => ⟨(hwfJ.2.2 _ hc).1 _
      (List.getElem_mem (e.symm i).isLt), ?_⟩, fun t => ?_⟩
    · simpa only [e.apply_symm_apply, id_eq] using (sc (e.symm i)).choose_spec.symm
    · simpa only [Function.comp_assoc, e.symm_comp_self, Function.comp_id] using
        (rel (t ∘ e.symm)).symm
  exact ⟨subdirect_of_replicas (V := I) (U := J) (ι := id) (fun _ => rfl) fwd hJsd,
    linear_of_replicas (V := J) (U := I) Function.injective_id
      (fun _ => rfl) back hwfI hpolyI hJconn⟩

/-- Absorbing/central branch of `zhuk_crucial_step`: some coordinate `D₁ x₀` admits a proper
nonempty binary-absorbing or central subalgebra `B`. Uses
`exists_oneConsistent_of_binAbs_central_or_pc`, the `< K` IH for `ZhukStrongStepSoundnessAt` and
`ZhukStrongCrucialAt`, and `not_solvable_of_oneC_step` to lift `(1c)` cruciality from `D₂ ∘ S`
back to `D₁ ∘ S`. -/
theorem zhuk_crucial_case1_ba_or_central {d m K : ℕ} [NeZero m]
    (ih : ∀ K' < K, ZhukStrongCrucialAt d m K' ∧ ZhukStrongStepSoundnessAt d m K')
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hcc : I.IsCycleConsistent d) (hirr : I.IsIrreducible d)
    (hpoly : I.HasPolymorphism d w)
    (hspec : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsSpecialWNUTerm (wnuTerm m))
    {D₁ : Fin I.numVars → Set (Fin d)} (hsub₁ : IsSubalgFamily I w hw_idem hpoly D₁)
    (hK : totalBoxCard D₁ ≤ K)
    (hD₁ : IsGlobalStrongReduction I w hw_idem hpoly D₁)
    (hcr : I.IsCrucialFor d w hw_idem hwf hpoly {σ | ∀ x, σ x ∈ D₁ x})
    (x₀ : Fin I.numVars) {B : Set (Fin d)} (hBne : B.Nonempty) (hBss : B ⊂ D₁ x₀)
    (hB : (hsub₁ x₀).2.2.subtypeAlg.IsBinAbsorbing {a | a.val.val ∈ B} ∨
          (hsub₁ x₀).2.2.subtypeAlg.IsCentralSubalg {a | a.val.val ∈ B}) :
    (∀ k : Fin I.constraints.length, HasParallelogram (I.constraints[k].domRelSet d I)) ∧
    ((IsSubdirectSolutionSet d I ∧ IsConnectedLinearType I w hw_idem hwf hpoly) ∨
     (∃ (J : MultiSortedCSP) (S : Fin J.numVars → Fin I.numVars)
        (hwfJ : J.WellFormed d) (hpolyJ : J.HasPolymorphism d w)
        (Υ : MultiSortedCSP) (hwfΥ : Υ.WellFormed d) (hpolyΥ : Υ.HasPolymorphism d w),
        IsExpandedCovering d J I S ∧ J.Is1Consistent d ∧
        J.IsCrucialFor d w hw_idem hwfJ hpolyJ {σ | ∀ x, σ x ∈ D₁ (S x)} ∧
        Υ.numVars = J.numVars ∧ Υ.domains = J.domains ∧
        (∀ c ∈ Υ.constraints, c ∈ J.constraints) ∧
        Υ.IsCycleConsistent d ∧ Υ.isLocallyNonempty = true ∧
        Υ.IsActiveLinked d ∧ Υ.constraints ≠ [] ∧
        ¬ IsSubdirectSolutionSet d Υ ∧
        IsConnectedLinearType Υ w hw_idem hwfΥ hpolyΥ)) := by
  let ht : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).HasTaylorTerm :=
    fun x => (hspec x).hasTaylorTerm
  let D₂ := arcConsistentClosure d I (Function.update D₁ x₀ B)
  obtain ⟨hD₂, hD₂_sub, hD₂_x₀, hBA, hCen⟩ :=
    exists_oneConsistent_of_binAbs_central_or_pc hw_idem hwf hcc hpoly ht hD₁ hsub₁
      x₀ hBne hBss.subset (hB.elim Or.inl (Or.inr ∘ Or.inl))
  have hkind :
      (∀ x, (hsub₁ x).2.2.subtypeAlg.IsBinAbsorbing {a | a.val.val ∈ D₂ x}) ∨
      (∀ x, (hsub₁ x).2.2.subtypeAlg.IsCentralSubalg {a | a.val.val ∈ D₂ x}) :=
    hB.elim (Or.inl ∘ hBA) (Or.inr ∘ hCen)
  have hD₂_lt : totalBoxCard D₂ < K :=
    lt_of_lt_of_le (Finset.sum_lt_sum
      (fun x _ => Set.ncard_le_ncard (hD₂_sub x) (Set.toFinite _))
      ⟨x₀, Finset.mem_univ x₀,
        Set.ncard_lt_ncard (hD₂_x₀.trans_ssubset hBss) (Set.toFinite _)⟩) hK
  have hD₂_unsat : I.solutionSet d ∩ {σ | ∀ x, σ x ∈ D₂ x} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun σ hσ =>
      Set.notMem_empty σ (hcr.1 ▸ ⟨hσ.1, fun x => hD₂_sub x (hσ.2 x)⟩)
  have hIexp : IsExpandedCovering d I I id := ⟨fun _ => rfl, fun c hc => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    exact Or.inl ⟨fun i => (hwf.2.2 _ (List.getElem_mem hk)).1 _ (List.getElem_mem i.isLt),
      fun i l heq => List.nodup_iff_injective_getElem.mp (hcr.2 ⟨k, hk⟩).1 (congrArg Fin.val heq),
      _, List.getElem_mem hk, id, fun _ => rfl, fun _ ht => ht⟩⟩
  obtain ⟨cs, hJwf, hJpoly, _, hJ1c, hJcc_fn, _, hJcr, hJexp, hJwc, _⟩ :=
    extract_crucial_expanded hcc.1 hD₂.1.1 hD₂.1.2.1 hIexp hwf hcc.1 hpoly hw_idem hD₂_unsat
  let J : MultiSortedCSP := ⟨I.numVars, I.domains, cs⟩
  have hJirr : J.IsIrreducible d :=
    hirr.of_hasWeakCovering hwf (fun y => (hD₁.1.1 y).mono (hD₁.1.2.1 y)) hcc hJwc
  have hJD₁_unsat : J.solutionSet d ∩ {σ | ∀ x, σ x ∈ D₁ x} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun σ hσ =>
      let ⟨τ, hτ⟩ := (ih _ hD₂_lt).2 hw_idem hJwf (hJcc_fn hcc) hJirr hJpoly
        hspec hsub₁ le_rfl (hJwc.pull_global hwf hJwf hD₁) (hJwc.pull_one hwf hJwf hD₂.1)
        hD₂_sub hkind ⟨σ, hσ⟩
      Set.notMem_empty τ (hJcr.1 ▸ hτ)
  have hcopy (k₀ : Fin I.constraints.length) :=
    exists_original_copy_of_crucial hcr hJexp hJpoly hJ1c
      (fun σ hσ hsol => Set.notMem_empty σ (hJD₁_unsat ▸ ⟨hsol, hσ⟩)) k₀
  obtain ⟨hparJ, hJ_or⟩ :=
    (ih _ hD₂_lt).1 hw_idem hJwf (hJcc_fn hcc) hJirr hJpoly hspec le_rfl
      (hJwc.pull_global hwf hJwf hD₂) hJcr
  refine ⟨fun k₀ => ?_, hJ_or.elim ?_ ?_⟩
  · obtain ⟨k', _, e, hidx, hr⟩ := hcopy k₀
    exact hasParallelogram_of_perm e (fun i => congrArg (I.domSet d) (hidx i).symm) hr (hparJ k')
  · exact fun ⟨hJsd, hJconn⟩ => Or.inl (subdirect_connectedLinearType_of_copies hw_idem hwf hJwf
      hpoly hJpoly rfl rfl
      (fun k₀ =>
        let ⟨k', _, e, hidx, hr⟩ := hcopy k₀
        ⟨k', e, hidx, hr⟩)
      hJsd hJconn)
  · rintro ⟨J', S', hwfJ', hpolyJ', Υ, hwfΥ, hpolyΥ, hJ'exp, hJ'1c, hJ'cr,
      hΥn, hΥd, hΥc, hΥcc, hΥloc, hΥlink, hΥne, hΥns, hΥconn⟩
    have hdomEq (x : Fin J'.numVars) : J'.domSet d x.val = I.domSet d (S' x).val := hJ'exp.1 x
    have hspecJ' : ∀ x, (J'.domWNUAlg d w hw_idem hpolyJ' x).IsSpecialWNUTerm (wnuTerm m) :=
      fun x => isSpecialWNUTerm_domWNUAlg_of_domEq hw_idem (hdomEq x) (hspec (S' x))
    have hsub₁J' : IsSubalgFamily J' w hw_idem hpolyJ' (D₁ ∘ S') := fun x =>
      ⟨(hsub₁ (S' x)).1, (hsub₁ (S' x)).2.1.trans (hdomEq x).symm.subset,
        domWNUAlg_prop_of_domEq hw_idem (hdomEq x)
          (fun _ A => A.IsSubalg {a | a.val ∈ D₁ (S' x)}) (hsub₁ (S' x)).2.2⟩
    have htr (Q : ∀ {α : Type}, IdemAlg (wnuSig m) α → Set α → Prop)
        (hQ : ∀ x, Q (hsub₁ (S' x)).2.2.subtypeAlg {a | a.val.val ∈ D₂ (S' x)}) (x) :
        Q (hsub₁J' x).2.2.subtypeAlg {a | a.val.val ∈ D₂ (S' x)} :=
      domWNUAlg_prop_of_domEq hw_idem (hdomEq x)
        (fun _ A => ∀ hs : A.IsSubalg {a | a.val ∈ D₁ (S' x)},
          Q hs.subtypeAlg {a | a.val.val ∈ D₂ (S' x)})
        (fun _ => hQ x) (hsub₁J' x).2.2
    have hkindJ' :
        (∀ x, (hsub₁J' x).2.2.subtypeAlg.IsBinAbsorbing {a | a.val.val ∈ D₂ (S' x)}) ∨
        (∀ x, (hsub₁J' x).2.2.subtypeAlg.IsCentralSubalg {a | a.val.val ∈ D₂ (S' x)}) :=
      hkind.elim
        (fun h => Or.inl (htr (fun A S => A.IsBinAbsorbing S) fun x => h (S' x)))
        (fun h => Or.inr (htr (fun A S => A.IsCentralSubalg S) fun x => h (S' x)))
    have hunsatJ' : J'.solutionSet d ∩ {σ | ∀ x, σ x ∈ D₁ (S' x)} = ∅ :=
      not_solvable_of_oneC_step hw_idem hspecJ' hsub₁J' (fun x => hD₂_sub (S' x)) hkindJ' hJ'cr
        hwfΥ hpolyΥ hΥn hΥd hΥc hΥcc hΥlink hΥne hΥloc hΥconn
    have hcrJ'₁ : J'.IsCrucialFor d w hw_idem hwfJ' hpolyJ' {σ | ∀ x, σ x ∈ D₁ (S' x)} :=
      ⟨hunsatJ', fun k => ⟨(hJ'cr.2 k).1, (hJ'cr.2 k).2.1, fun R' hR' hss =>
        let ⟨σ, hσ, hd, ho, hr⟩ := (hJ'cr.2 k).2.2 R' hR' hss
        ⟨σ, fun x => hD₂_sub (S' x) (hσ x), hd, ho, hr⟩⟩⟩
    exact Or.inr ⟨J', S', hwfJ', hpolyJ', Υ, hwfΥ, hpolyΥ, hJexp.comp hJ'exp, hJ'1c, hcrJ'₁,
      hΥn, hΥd, hΥc, hΥcc, hΥloc, hΥlink, hΥne, hΥns, hΥconn⟩

/-- Parallelogram step `(1a)` of `zhuk_crucial_step` in the BAF+CF branch: when `D₁ z` has a
dividing congruence `σ`, every constraint of `I` has the parallelogram property (via a least-cover
witness from `IsCrucialFor`, `typed_box_descent`, the `< K` IH, and
`isParallelogram_and_conAt_of_crucial_multiDividing`). -/
theorem zhuk_crucial_case2_parallelogram {d m K : ℕ} [NeZero m]
    (ih : ∀ K' < K, ZhukStrongCrucialAt d m K')
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hcc : I.IsCycleConsistent d) (hirr : I.IsIrreducible d)
    (hpoly : I.HasPolymorphism d w)
    (hspec : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsSpecialWNUTerm (wnuTerm m))
    {D₁ : Fin I.numVars → Set (Fin d)} (hK : totalBoxCard D₁ ≤ K)
    (hD₁ : IsGlobalStrongReduction I w hw_idem hpoly D₁)
    (hfree : ∀ x, (hD₁.2 x).isSubalg_right.subtypeAlg.IsSFree)
    (hcr : I.IsCrucialFor d w hw_idem hwf hpoly {σ | ∀ x, σ x ∈ D₁ x})
    (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (hdiv : (I.domWNUAlg d w hw_idem hpoly z).IsDividingCong σ {a | a.val ∈ D₁ z})
    (k₀ : Fin I.constraints.length) :
    HasParallelogram (I.constraints[k₀].domRelSet d I) := by
  let c := I.constraints[k₀]
  have hc_mem : c ∈ I.constraints := List.getElem_mem k₀.isLt
  have hsc : ∀ x ∈ c.scope, x < I.numVars := (hwf.2.2 c hc_mem).1
  let v : Fin c.scope.length → Fin I.numVars :=
    fun i => ⟨c.scope[i.val], hsc _ (List.getElem_mem i.isLt)⟩
  let A := c.scopeAlg d I w hw_idem hpoly hsc
  let R := c.domRelSet d I
  let ht : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).HasTaylorTerm :=
    fun x => (hspec x).hasTaylorTerm
  obtain ⟨_, hcrit, hdrop⟩ := hcr.2 k₀
  obtain ⟨hRstar_sub, hRstar_ssub, hRstar_min⟩ := hcrit.2.1.uniqueCover_spec
  obtain ⟨s, hs, hds, hrest, hsRstar⟩ := hdrop _ hRstar_sub hRstar_ssub
  obtain ⟨isLin, C, hC, hC_lt, hC_md, hC_cases⟩ :=
    typed_box_descent hw_idem hwf hcc.1 hpoly ht hD₁ hfree s hs z hdiv
  rcases hC_cases with hmiss | hC_gs
  · have hno := not_hits_of_not_meets_witness hmiss (fun x => (hC x).1) hds hrest
    obtain ⟨hwfR, hdomR⟩ := restrictAllDoms_spec hwf D₁
    have hD₁ne : (R ∩ {t | ∀ i, t i ∈ {a : I.domSet d (v i).val | a.val ∈ D₁ (v i)}}).Nonempty := by
      obtain ⟨t, ht'⟩ := ((MultiSortedCSP.isLocallyNonempty_iff hwfR).mp hD₁.1.2.2.2).2 _
        (List.mem_map_of_mem hc_mem)
      obtain ⟨htc, htdom, _⟩ := ((filterConstraint_spec _ (hwf.2.2 c hc_mem)).2 t).mp ht'
      have ht'j (j) : t j ∈ I.domSet d (v j).val ∩ D₁ (v j) :=
        (hdomR (v j)).subset (htdom j)
      exact ⟨fun j => ⟨t j, (ht'j j).1⟩, htc, fun j => (ht'j j).2⟩
    have hemp : (R ∩ {t | ∀ i, t i ∈ {a : I.domSet d (v i).val | a.val ∈ C (v i)}}) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun t ht' => hno ⟨t, ht'.1, ht'.2⟩
    have hcruc : ∀ R', (IdemAlg.pi A).IsSubalg R' → R ⊂ R' →
        (R' ∩ {t | ∀ i, t i ∈ {a : I.domSet d (v i).val | a.val ∈ C (v i)}}).Nonempty :=
      fun R' hsub hss =>
        ⟨fun i => ⟨s (v i), hds (v i)⟩, hRstar_min R' hsub hss hsRstar, fun i => (hC (v i)).1⟩
    exact (isParallelogram_and_conAt_of_crucial_multiDividing A (fun i => ht (v i)) hcrit isLin
      (fun i => hD₁.2 (v i)) (fun i => hC_md (v i)) hD₁ne hemp hcruc).1
  · have hC_unsat : I.solutionSet d ∩ {τ | ∀ x, τ x ∈ C x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun τ hτ =>
        Set.notMem_empty τ (hcr.1 ▸ ⟨hτ.1, fun x => (hC x).2 (hτ.2 x)⟩)
    obtain ⟨cs, hJwf, hJpoly, hJweak, hJ1c, hJcc_fn, _, hJcr⟩ :=
      I.exists_crucial_weakening w hw_idem hwf hcc.1 hpoly {τ | ∀ x, τ x ∈ C x} hC_unsat
    let J : MultiSortedCSP := ⟨I.numVars, I.domains, cs⟩
    have hJirr : J.IsIrreducible d := fun L hLwf hLweak => hirr L hLwf
      ⟨hLweak.1.trans hJweak.1, hLweak.2.1.trans hJweak.2.1, fun c' hc' =>
        let ⟨b, hb, g, hg, hgb⟩ := hLweak.2.2 c' hc'
        let ⟨c₀, hc₀, f, hf, hfc⟩ := hJweak.2.2 b hb
        ⟨c₀, hc₀, f ∘ g, fun i => (hf (g i)).trans (hg i), fun t ht' => hgb _ (hfc t ht')⟩⟩
    have hJwc : HasWeakCovering d J I id := ⟨fun _ => rfl, fun c' hc' =>
      let ⟨c₀, hc₀, idx, hidx, hr⟩ := hJweak.2.2 c' hc'
      ⟨c₀, hc₀, idx, fun i => ⟨(hJwf.2.2 c' hc').1 _ (List.getElem_mem i.isLt), (hidx i).symm⟩, hr⟩⟩
    have hJ_C : IsGlobalStrongReduction J w hw_idem hJpoly C :=
      hJwc.pull_global hwf hJwf hC_gs
    have hparJ := (ih (totalBoxCard C) (lt_of_lt_of_le hC_lt hK) hw_idem hJwf (hJcc_fn hcc)
      hJirr hJpoly hspec le_rfl hJ_C hJcr).1
    have hJexp : IsExpandedCovering d J I id := ⟨fun _ => rfl, fun c' hc' => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'
      obtain ⟨b, hb, g, hidx, hr⟩ := hJweak.2.2 _ (List.getElem_mem hj)
      exact Or.inl ⟨fun i => (hJwf.2.2 _ (List.getElem_mem hj)).1 _ (List.getElem_mem i.isLt),
        fun i l heq =>
          List.nodup_iff_injective_getElem.mp (hJcr.2 ⟨j, hj⟩).1 (congrArg Fin.val heq),
        b, hb, g, hidx, hr⟩⟩
    have hs_cov : s ∈ I.allCoversSolutionSet d w hw_idem hwf hpoly := by
      refine ⟨hds, fun j => ?_⟩
      by_cases hjk : j = k₀
      · subst j
        exact hsRstar
      · exact fun _ hR' => hR'.2.subset (hrest j hjk)
    have hs_miss : s ∘ id ∉ J.solutionSet d :=
      fun hsol => Set.notMem_empty s (hJcr.1 ▸ ⟨hsol, fun x => (hC x).1⟩)
    obtain ⟨c', hc', b, hb, h, e, hidx, hr, hnot⟩ :=
      exists_original_of_allCovers_violated hcr hJexp hJpoly hJ1c hs_cov hs_miss
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    have hjk : (⟨j, hj⟩ : Fin I.constraints.length) = k₀ := by
      by_contra hne
      let u := fun l : Fin I.constraints[j].scope.length =>
        s ⟨I.constraints[j].scope[l.val],
          (hwf.2.2 _ (List.getElem_mem hj)).1 _ (List.getElem_mem l.isLt)⟩
      have hsat : u ∘ e ∈ c'.relSet d := (hr u).mp (hrest ⟨j, hj⟩ hne)
      have heq : (fun i => s (id ⟨c'.scope[i.val], h i⟩)) = u ∘ e :=
        funext fun i => congrArg s (Fin.ext (hidx i).symm)
      exact hnot (heq.symm ▸ hsat)
    cases hjk
    obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.mp hc'
    intro S a₀ b₀ c₀ d₀ ha₀ hb₀ hc₀ hS hnS
    let mk (i : Fin J.constraints[k'].scope.length) (x : I.domSet d c.scope[(e i).val]) :
        J.domSet d J.constraints[k'].scope[i.val] :=
      ⟨x.val, (congrArg (I.domSet d) (hidx i)).subset x.property⟩
    exact (hr _).mpr (hparJ ⟨k', hk'⟩ (e ⁻¹' S) (fun i => mk i (a₀ (e i)))
      (fun i => mk i (b₀ (e i))) (fun i => mk i (c₀ (e i))) (fun i => mk i (d₀ (e i)))
      ((hr _).mp ha₀) ((hr _).mp hb₀) ((hr _).mp hc₀)
      (fun i hi => ⟨congrArg (mk i) (hS (e i) hi).1, congrArg (mk i) (hS (e i) hi).2⟩)
      (fun i hi => ⟨congrArg (mk i) (hnS (e i) hi).1, congrArg (mk i) (hnS (e i) hi).2⟩))

/-- Assemble `IsConnectedLinearType I` from coordinate rectangularity and a family of bridges from
a single linear congruence `σ` on `z` to every `conAt (c.domRelSet d I) i` carrying `pathRel` of a
valid `I`-path (using cycle-consistency of `I` for reflexivity on shared variables). -/
theorem isConnectedLinearType_of_bridges_from_var {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hcc : I.IsCycleConsistent d) (hpoly : I.HasPolymorphism d w)
    (hrect : ∀ c ∈ I.constraints, ∀ i : Fin c.scope.length, IsRectangularAt (c.domRelSet d I) i)
    (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (hσ : (I.domWNUAlg d w hw_idem hpoly z).IsIrredCong σ)
    (hlin : ∀ j : Fin I.constraints.length,
      let c := I.constraints[j]
      let hc := (hwf.2.2 c (List.getElem_mem j.isLt)).1
      ∀ i : Fin c.scope.length,
        (c.scopeAlg d I w hw_idem hpoly hc i).IsLinearCong (conAt (c.domRelSet d I) i))
    (hbr : ∀ j : Fin I.constraints.length,
      let c := I.constraints[j]
      let hc := (hwf.2.2 c (List.getElem_mem j.isLt)).1
      ∀ i : Fin c.scope.length,
        ∃ (p : List PathStep)
          (δ : SetRel (I.domSet d z.val × I.domSet d z.val)
                      (I.domSet d c.scope[i.val] × I.domSet d c.scope[i.val])),
          I.IsPath z.val c.scope[i.val] p ∧
          IsCongBridge (I.domWNUAlg d w hw_idem hpoly z)
            (c.scopeAlg d I w hw_idem hpoly hc i) σ (conAt (c.domRelSet d I) i) δ ∧
          ∀ (a : I.domSet d z.val) (b : I.domSet d c.scope[i.val]),
            (a.val, b.val) ∈ pathRel d p → (a, b) ∈ bridgeDiag δ) :
    IsConnectedLinearType I w hw_idem hwf hpoly := by
  refine ⟨hrect, hlin, fun j₁ j₂ i₁ i₂ hvar => ?_⟩
  let c₁ := I.constraints[j₁]
  let c₂ := I.constraints[j₂]
  let hc₁ := (hwf.2.2 c₁ (List.getElem_mem j₁.isLt)).1
  let hc₂ := (hwf.2.2 c₂ (List.getElem_mem j₂.isLt)).1
  obtain ⟨p₁, δ₁, hp₁, hδ₁, hdiag₁⟩ := hbr j₁ i₁
  obtain ⟨p₂, δ₂, hp₂, hδ₂, hdiag₂⟩ := hbr j₂ i₂
  have hcomp := IsCongBridge.comp_of_isIrredCong hσ hδ₁.symm hδ₂
  have hv₁ : c₁.scope[i₁.val] < I.numVars := hc₁ _ (List.getElem_mem i₁.isLt)
  have hrefl : ∀ (a : I.domSet d c₁.scope[i₁.val]) (b : I.domSet d c₂.scope[i₂.val]),
      a.val = b.val → ((a, a), (b, b)) ∈ δ₁.inv.comp δ₂ := by
    intro a b hab
    have hloop : I.IsPath c₁.scope[i₁.val] c₁.scope[i₁.val] (reversePath p₁ ++ p₂) :=
      MultiSortedCSP.isPath_append_iff.mpr ⟨z.val, hp₁.reverse, hvar.symm ▸ hp₂⟩
    obtain ⟨az, h1, h2⟩ := mem_pathRel_append_iff.mp
      (hcc.2 c₁.scope[i₁.val] hv₁ a.val a.property (reversePath p₁ ++ p₂) hloop)
    have h1' : (az, a.val) ∈ pathRel d p₁ := mem_pathRel_reverse_iff.mp h1
    have haz : az ∈ I.domSet d z.val :=
      mem_domSet_of_mem_pathRel hcc.1 hp₁.reverse a.property h1
    exact ⟨(⟨az, haz⟩, ⟨az, haz⟩), hdiag₁ ⟨az, haz⟩ a h1',
      hdiag₂ ⟨az, haz⟩ b (hab ▸ h2)⟩
  have hbridge : ∀ (v₁ v₂ : ℕ) (hv₁ : v₁ < I.numVars) (hv₂ : v₂ < I.numVars) (hv : v₁ = v₂)
      (σ' : SetRel (I.domSet d v₁) (I.domSet d v₁))
      (τ : SetRel (I.domSet d v₂) (I.domSet d v₂))
      (δ : SetRel (I.domSet d v₁ × I.domSet d v₁) (I.domSet d v₂ × I.domSet d v₂)),
      IsCongBridge (I.domWNUAlg d w hw_idem hpoly ⟨v₁, hv₁⟩)
        (I.domWNUAlg d w hw_idem hpoly ⟨v₂, hv₂⟩) σ' τ δ →
      (∀ (a : I.domSet d v₁) (b : I.domSet d v₂),
        a.val = b.val → ((a, a), (b, b)) ∈ δ) →
      ∃ δ' : SetRel (I.domSet d v₁ × I.domSet d v₁) (I.domSet d v₁ × I.domSet d v₁),
        (∀ a, ((a, a), (a, a)) ∈ δ') ∧
        IsCongBridge (I.domWNUAlg d w hw_idem hpoly ⟨v₁, hv₁⟩)
          (I.domWNUAlg d w hw_idem hpoly ⟨v₁, hv₁⟩) σ'
          (show SetRel (I.domSet d v₁) (I.domSet d v₁) from hv ▸ τ) δ' := by
    rintro v _ hv₁ hv₂ rfl σ' τ δ hδ hr
    exact ⟨δ, fun a => hr a a rfl, hδ⟩
  exact hbridge c₁.scope[i₁.val] c₂.scope[i₂.val] hv₁ (hc₂ _ (List.getElem_mem i₂.isLt)) hvar
    (conAt (c₁.domRelSet d I) i₁) (conAt (c₂.domRelSet d I) i₂) (δ₁.inv.comp δ₂) hcomp.1 hrefl

/-- A constraint weakening of a covering `T` of `I` whose constraints (and those of `I`) have
duplicate-free scopes is an expanded covering of `I`. -/
theorem isExpandedCovering_of_weakening_covering {d : ℕ} {I T T' : MultiSortedCSP}
    {φ : Fin T.numVars → Fin I.numVars}
    (hwfT' : T'.WellFormed d) (hcovT : T.IsCovering d I φ) (hweakT' : T'.IsWeakeningOf d T)
    (hndI : ∀ c ∈ I.constraints, c.scope.Nodup)
    (hndT' : ∀ c ∈ T'.constraints, c.scope.Nodup) :
    IsExpandedCovering d T' I (φ ∘ Fin.cast hweakT'.1) := by
  have hdomEq (v : Fin T'.numVars) : T'.domSet d v.val = I.domSet d (φ (v.cast hweakT'.1)).val :=
    ((MultiSortedCSP.isWeakeningOf_spec hweakT').1 v.val).trans (hcovT.1 (v.cast hweakT'.1))
  refine ⟨hdomEq, fun c hc => Or.inl ?_⟩
  have hscT' := (hwfT'.2.2 c hc).1
  obtain ⟨b, hb, g, hg_sc, hg_rel⟩ := hweakT'.2.2 c hc
  obtain ⟨c₀, hc₀, hlen, hmap, hrel₀⟩ := hcovT.2 b hb
  choose hbsc hbeq using hmap
  let idx : Fin c.scope.length → Fin c₀.scope.length := fun i => (g i).cast hlen.symm
  have hidx (i : Fin c.scope.length) :
      c₀.scope[(idx i).val] = (φ ((⟨c.scope[i.val], hscT' _ (List.getElem_mem i.isLt)⟩ :
        Fin T'.numVars).cast hweakT'.1)).val :=
    (hbeq (g i)).symm.trans (congrArg (fun v : Fin T.numVars => (φ v).val) (Fin.ext (hg_sc i)))
  have hinj : Function.Injective (fun i : Fin c.scope.length =>
      φ ((⟨c.scope[i.val], hscT' _ (List.getElem_mem i.isLt)⟩ :
        Fin T'.numVars).cast hweakT'.1)) := by
    intro i₁ i₂ heq
    have hidx_eq : idx i₁ = idx i₂ :=
      Fin.ext ((hndI c₀ hc₀).getElem_inj_iff.mp
        ((hidx i₁).trans ((congrArg Fin.val heq).trans (hidx i₂).symm)))
    have hg_eq : g i₁ = g i₂ :=
      Fin.ext (show (idx i₁).val = (idx i₂).val from congrArg Fin.val hidx_eq)
    exact Fin.ext ((hndT' c hc).getElem_inj_iff.mp
      ((hg_sc i₁).symm.trans ((congrArg (fun r => b.scope[r.val]) hg_eq).trans (hg_sc i₂))))
  exact ⟨fun i => hscT' _ (List.getElem_mem i.isLt), hinj, c₀, hc₀, idx, hidx,
    fun t ht => hg_rel (fun l => t (l.cast hlen.symm)) ((hrel₀ _).mpr ht)⟩

/-- Coordinate bridge extraction for `zhuk_crucial_case2_empty_B0`: given the crucial weakening `T'`
of a universal empty-closure blocking tree `T`, locates a permuted copy of `I.constraints[j]` in
`T'`, telescopes on `φ⁻¹(z)` via `exists_single_var_box_step`, and transfers the bridge and path
from `exists_bridge_of_subdirect_step` back to `I`. -/
theorem empty_B0_bridge_at_coord {d m : ℕ} [NeZero m] {I T T' : MultiSortedCSP}
    {φ : Fin T.numVars → Fin I.numVars} {u₀ : Fin T.numVars}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).HasTaylorTerm)
    {D₁ : Fin I.numVars → Set (Fin d)} (hD₁ : IsGlobalStrongReduction I w hw_idem hpoly D₁)
    (hcr : I.IsCrucialFor d w hw_idem hwf hpoly {σ | ∀ x, σ x ∈ D₁ x})
    (hrect : ∀ c ∈ I.constraints, ∀ i : Fin c.scope.length, IsRectangularAt (c.domRelSet d I) i)
    (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (hdiv : (I.domWNUAlg d w hw_idem hpoly z).IsDividingCong σ {a | a.val ∈ D₁ z})
    (hσ_lin : (I.domWNUAlg d w hw_idem hpoly z).IsLinearCong σ)
    (hwfT : T.WellFormed d) (h1T : T.Is1Consistent d)
    (hacycT : T.incidenceGraph.IsAcyclic) (hconnT : T.incidenceGraph.Connected)
    (hcovT : T.IsCovering d I φ) (hφu₀ : φ u₀ = z)
    (hwfT' : T'.WellFormed d) (hpolyT' : T'.HasPolymorphism d w) (h1T' : T'.Is1Consistent d)
    (hweakT' : T'.IsWeakeningOf d T) (hT'exp : IsExpandedCovering d T' I (φ ∘ Fin.cast hweakT'.1))
    (hsdT' : IsSubdirectSolutionSet d T')
    (hE0_ne : (T'.solutionSet d ∩ {τ | ∀ v, τ v ∈ D₁ (φ (v.cast hweakT'.1))}).Nonempty)
    (hcrT' : T'.IsCrucialFor d w hw_idem hwfT' hpolyT'
      {τ | (∀ v, τ v ∈ D₁ (φ (v.cast hweakT'.1))) ∧
        ∀ v₁ v₂, φ (v₁.cast hweakT'.1) = z → φ (v₂.cast hweakT'.1) = z →
          ∃ h₁ : τ v₁ ∈ I.domSet d z.val, ∃ h₂ : τ v₂ ∈ I.domSet d z.val,
            (⟨τ v₁, h₁⟩, ⟨τ v₂, h₂⟩) ∈ σ})
    (j : Fin I.constraints.length) (i₀ : Fin I.constraints[j].scope.length) :
    let c := I.constraints[j]
    let hc := (hwf.2.2 c (List.getElem_mem j.isLt)).1
    (c.scopeAlg d I w hw_idem hpoly hc i₀).IsLinearCong (conAt (c.domRelSet d I) i₀) ∧
    ∃ (p : List PathStep)
      (δ : SetRel (I.domSet d z.val × I.domSet d z.val)
                  (I.domSet d c.scope[i₀.val] × I.domSet d c.scope[i₀.val])),
      I.IsPath z.val c.scope[i₀.val] p ∧
      IsCongBridge (I.domWNUAlg d w hw_idem hpoly z) (c.scopeAlg d I w hw_idem hpoly hc i₀) σ
        (conAt (c.domRelSet d I) i₀) δ ∧
      ∀ (a : I.domSet d z.val) (b : I.domSet d c.scope[i₀.val]),
        (a.val, b.val) ∈ pathRel d p → (a, b) ∈ bridgeDiag δ := by
  classical
  let φ' : Fin T'.numVars → Fin I.numVars := φ ∘ Fin.cast hweakT'.1
  let c := I.constraints[j]
  have hc := (hwf.2.2 c (List.getElem_mem j.isLt)).1
  have hmiss : ∀ σ₀ ∈ {s | ∀ x, s x ∈ D₁ x}, σ₀ ∘ φ' ∉ T'.solutionSet d := fun σ₀ hσ₀ hsol =>
    Set.eq_empty_iff_forall_notMem.mp hcrT'.1 (σ₀ ∘ φ') ⟨hsol, fun v => hσ₀ (φ' v),
      fun v₁ v₂ h₁ h₂ => ⟨h₁ ▸ hD₁.1.2.1 _ (hσ₀ _), h₂ ▸ hD₁.1.2.1 _ (hσ₀ _), by
        have heq : (⟨σ₀ (φ' v₁), h₁ ▸ hD₁.1.2.1 _ (hσ₀ _)⟩ : I.domSet d z.val) =
            ⟨σ₀ (φ' v₂), h₂ ▸ hD₁.1.2.1 _ (hσ₀ _)⟩ := Subtype.ext (congrArg σ₀ (h₁.trans h₂.symm))
        exact heq ▸ hdiv.1.1.1.refl _⟩⟩
  obtain ⟨k', hsc', e, hidx, hr⟩ :=
    exists_original_copy_of_crucial hcr hT'exp hpolyT' h1T' hmiss j
  obtain ⟨i', rfl⟩ := e.surjective i₀
  have hdom_perm (l : Fin T'.constraints[k'].scope.length) :
      T'.domSet d T'.constraints[k'].scope[l.val] = I.domSet d c.scope[(e l).val] :=
    (hT'exp.1 ⟨_, hsc' l⟩).trans (congrArg (I.domSet d) (hidx l).symm)
  have hrc' : IsRectangularAt (T'.constraints[k'].domRelSet d T') i' :=
    isRectangularAt_of_perm e hdom_perm hr i' (hrect c (List.getElem_mem j.isLt) (e i'))
  have hirr' := isIrredCong_conAt_of_isCriticalRel_isRectangularAt _ (hcrT'.2 k').2.1 hrc'
  obtain ⟨hR'sub, hR'ss⟩ := cover_enlargement_strict_subalg
    (T'.constraints[k'].scopeAlg d T' w hw_idem hpolyT'
      (hwfT'.2.2 _ (List.getElem_mem k'.isLt)).1) i' (hcrT'.2 k').2.1 hrc'
  obtain ⟨s, ⟨hsD, hsEq⟩, hsdom, hsrest, a', ha'R, ha'ω⟩ := (hcrT'.2 k').2.2 _ hR'sub hR'ss
  let u₀' : Fin T'.numVars := u₀.cast hweakT'.1.symm
  have hφu₀' : φ' u₀' = z := by
    simpa only [φ', Function.comp_apply, u₀', Fin.cast_cast, Fin.cast_eq_self] using hφu₀
  have ha₀D : s u₀' ∈ D₁ z := hφu₀' ▸ hsD u₀'
  let a₀ : I.domSet d z.val := ⟨s u₀', hD₁.1.2.1 z ha₀D⟩
  let B : Set (Fin d) := {a | ∃ ha : a ∈ I.domSet d z.val, a ∈ D₁ z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
  let Vz : Finset (Fin T'.numVars) := Finset.univ.filter fun v => φ' v = z
  have hE₀_sat : (T'.solutionSet d ∩ {τ | ∀ v, τ v ∈
      if v ∈ Vz then D₁ z else if φ' v = z then B else D₁ (φ' v)}).Nonempty :=
    let ⟨τ, hτ, hτD⟩ := hE0_ne
    ⟨τ, hτ, fun v => by
      by_cases hv : φ' v = z
      · simpa only [Vz, Finset.mem_filter, Finset.mem_univ, true_and, hv, ↓reduceIte] using
          hv ▸ (show τ v ∈ D₁ (φ' v) from hτD v)
      · simpa only [Vz, Finset.mem_filter, Finset.mem_univ, true_and, hv, ↓reduceIte] using
          (show τ v ∈ D₁ (φ' v) from hτD v)⟩
  have hEr_unsat : T'.solutionSet d ∩ {τ | ∀ v, τ v ∈ if φ' v = z then B else D₁ (φ' v)} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun τ ⟨hτ, hτB⟩ =>
      Set.eq_empty_iff_forall_notMem.mp hcrT'.1 τ ⟨hτ, fun v => by
        change τ v ∈ D₁ (φ' v)
        by_cases hv : φ' v = z
        · exact hv ▸ ((ite_eq_left hv : (if φ' v = z then B else D₁ (φ' v)) = B) ▸
            hτB v : τ v ∈ B).choose_spec.1
        · exact (ite_eq_right hv : (if φ' v = z then B else D₁ (φ' v)) = D₁ (φ' v)) ▸ hτB v,
        fun v₁ v₂ h₁ h₂ => by
          have h₁' : φ' v₁ = z := h₁
          have h₂' : φ' v₂ = z := h₂
          obtain ⟨ha₁, _, hr₁⟩ := (by simpa only [h₁', ↓reduceIte] using hτB v₁ : τ v₁ ∈ B)
          obtain ⟨ha₂, _, hr₂⟩ := (by simpa only [h₂', ↓reduceIte] using hτB v₂ : τ v₂ ∈ B)
          exact ⟨ha₁, ha₂, hdiv.1.1.1.trans (hdiv.1.1.1.symm hr₁) hr₂⟩⟩
  have hs_Er (v : Fin T'.numVars) : s v ∈ if φ' v = z then B else D₁ (φ' v) := by
    by_cases hv : φ' v = z
    · obtain ⟨_, h₂, hr⟩ := hsEq u₀' v hφu₀' hv
      rw [ite_eq_left hv]
      exact ⟨h₂, hv ▸ (show s v ∈ D₁ (φ' v) from hsD v), hr⟩
    · rw [ite_eq_right hv]
      exact hsD v
  refine bridge_of_dividing_box_step hw_idem hwf hpoly (fun v => ht (φ' v)) (fun v => hD₁.2 (φ' v))
    z hdiv hσ_lin hwfT' hpolyT' hT'exp.1 hsdT' k' j e hidx hr i' hirr' ha₀D
    (fun v hv => (Finset.mem_filter.mp hv).2) hE₀_sat hEr_unsat hsdom hs_Er hsrest
    (by
      have hrel : (fun l => (Function.update (fun l : Fin T'.constraints[k'].scope.length =>
          (⟨s ⟨T'.constraints[k'].scope[l.val], hsc' l⟩, hsdom _⟩ :
            T'.domSet d T'.constraints[k'].scope[l.val])) i' a' l).val) ∈
          T'.constraints[k'].relSet d := ha'R
      convert hrel using 1
      funext l
      rcases eq_or_ne l i' with rfl | hl
      · simp only [Function.update_self]
      · simp only [Function.update_of_ne hl]; rfl)
    ha'ω fun v₀ hv₀ => ?_
  have hv₀z : φ' v₀ = z := (Finset.mem_filter.mp hv₀).2
  let x' : Fin T'.numVars := ⟨T'.constraints[k'].scope[i'.val], hsc' i'⟩
  have hφx' : φ' x' = ⟨c.scope[(e i').val], hc _ (List.getElem_mem (e i').isLt)⟩ :=
    Fin.ext (hidx i').symm
  obtain ⟨q, hq, hq_ext⟩ := exists_simple_path_pair_extends_of_acyclic hwfT h1T hacycT hconnT
    (v₀.cast hweakT'.1) (x'.cast hweakT'.1)
  obtain ⟨p, hp, hp_rel⟩ := (MultiSortedCSP.isCovering_spec.{0} hcovT).2.1 hq
  rw [show φ (v₀.cast hweakT'.1) = z from hv₀z,
      show φ (x'.cast hweakT'.1) = ⟨c.scope[(e i').val], hc _ (List.getElem_mem (e i').isLt)⟩
        from hφx'] at hp
  refine ⟨p, hp, fun a b hab => ?_⟩
  obtain ⟨τ, hτT, hτv₀, hτx'⟩ := hq_ext a.val b.val
    (((MultiSortedCSP.isWeakeningOf_spec hweakT').1 v₀.val).subset a.property)
    (hp_rel.subset hab)
  exact ⟨τ ∘ Fin.cast hweakT'.1, (MultiSortedCSP.isWeakeningOf_spec hweakT').2.1 _ hτT,
    hτv₀, hτx'⟩

/-- Empty-closure branch (`ℬ₀ = ∅`) of `zhuk_crucial_step`: every `σ`-class `B` of `D₁ z` has
empty arc-consistency closure. Uses `exists_oneConsistent_of_binAbs_central_or_pc` to rule out
`PC`, weakens a universal blocking tree via `exists_crucial_weakening` to retain a permuted copy
of every constraint of `I`, and applies `empty_B0_bridge_at_coord` to obtain
`IsConnectedLinearType I`. -/
theorem zhuk_crucial_case2_empty_B0 {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hcc : I.IsCycleConsistent d) (hpoly : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).HasTaylorTerm)
    {D₁ : Fin I.numVars → Set (Fin d)} (hD₁ : IsGlobalStrongReduction I w hw_idem hpoly D₁)
    (hcr : I.IsCrucialFor d w hw_idem hwf hpoly {σ | ∀ x, σ x ∈ D₁ x})
    (hrect : ∀ c ∈ I.constraints, ∀ i : Fin c.scope.length, IsRectangularAt (c.domRelSet d I) i)
    (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (hdiv : (I.domWNUAlg d w hw_idem hpoly z).IsDividingCong σ {a | a.val ∈ D₁ z})
    (hempty : ∀ a₀ : I.domSet d z.val, a₀.val ∈ D₁ z →
      let B := {a : Fin d | ∃ ha : a ∈ I.domSet d z.val, a ∈ D₁ z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
      ∃ x : Fin I.numVars, arcConsistentClosure d I (Function.update D₁ z B) x = ∅) :
    IsConnectedLinearType I w hw_idem hwf hpoly := by
  classical
  let cls (a₀ : I.domSet d z.val) : Set (Fin d) :=
    {a : Fin d | ∃ ha : a ∈ I.domSet d z.val, a ∈ D₁ z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
  have hσ_lin : (I.domWNUAlg d w hw_idem hpoly z).IsLinearCong σ := by
    by_contra hn
    obtain ⟨b₀, hb₀⟩ := hD₁.1.1 z
    let a₀ : I.domSet d z.val := ⟨b₀, hD₁.1.2.1 z hb₀⟩
    have hsub₁ : IsSubalgFamily I w hw_idem hpoly D₁ :=
      fun x => ⟨hD₁.1.1 x, hD₁.1.2.1 x, (hD₁.2 x).isSubalg_right⟩
    have hstep : (I.domWNUAlg d w hw_idem hpoly z).IsDividingStep σ
        {a | a.val ∈ D₁ z} {a | a.val ∈ cls a₀} :=
      ⟨hdiv, a₀, hb₀, Set.ext fun a =>
        ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨a.property, h1, h2⟩⟩⟩
    obtain ⟨hgs, _⟩ := exists_oneConsistent_of_binAbs_central_or_pc (B := cls a₀) hw_idem hwf hcc
      hpoly ht hD₁ hsub₁ z ⟨b₀, a₀.property, hb₀, hdiv.1.1.1.refl a₀⟩ (fun _ ⟨_, h, _⟩ => h)
      (Or.inr (Or.inr ⟨σ, ⟨hdiv.1, hn⟩, hstep⟩))
    obtain ⟨x, hx⟩ := hempty a₀ hb₀
    exact (hgs.1.1 x).ne_empty hx
  let S₀ : Finset (I.domSet d z.val) := Finset.univ.filter fun a₀ => a₀.val ∈ D₁ z
  obtain ⟨T, φ, u₀, hwfT, h1T, hlocT, hacycT, hconnT, hcovT, hφu₀, hblk⟩ :=
    exists_acyclicCovering_blocking_empty_updates hwf hcc.1 hD₁.1
      (isActiveConnected_of_crucial_box hw_idem hD₁.1.2.1 hcr) z S₀ cls
      (fun _ _ _ ⟨_, h, _⟩ => h) (fun a₀ ha₀ => hempty a₀ (Finset.mem_filter.mp ha₀).2)
  have hpolyT : T.HasPolymorphism d w := (MultiSortedCSP.isCovering_spec.{0} hcovT).2.2.2.2.1 hpoly
  let UΔ : Set (Fin T.numVars → Fin d) :=
    {τ | (∀ v, τ v ∈ D₁ (φ v)) ∧
      ∀ v₁ v₂, φ v₁ = z → φ v₂ = z →
        ∃ h₁ : τ v₁ ∈ I.domSet d z.val, ∃ h₂ : τ v₂ ∈ I.domSet d z.val,
          (⟨τ v₁, h₁⟩, ⟨τ v₂, h₂⟩) ∈ σ}
  have hUΔ_disj : T.solutionSet d ∩ UΔ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun τ ⟨hτ, hτD, hτeq⟩ => by
      have huD : τ u₀ ∈ D₁ z := hφu₀ ▸ hτD u₀
      let a₀ : I.domSet d z.val := ⟨τ u₀, hD₁.1.2.1 z huD⟩
      refine hblk a₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huD⟩) τ hτ fun v => ?_
      by_cases hv : φ v = z
      · obtain ⟨_, h₂, hrel⟩ := hτeq u₀ v hφu₀ hv
        rw [hv, Function.update_self]
        exact ⟨h₂, hv ▸ hτD v, hrel⟩
      · simpa only [Function.update_of_ne hv] using hτD v
  obtain ⟨cs, hwfT', hpolyT', hweakT', h1T', _, _, hcrT'⟩ :=
    T.exists_crucial_weakening w hw_idem hwfT h1T hpolyT UΔ hUΔ_disj
  let T' : MultiSortedCSP := ⟨T.numVars, T.domains, cs⟩
  have hsol_sub (τ : Fin T.numVars → Fin d) (hτ : τ ∈ T.solutionSet d) : τ ∈ T'.solutionSet d :=
    (MultiSortedCSP.isWeakeningOf_spec hweakT').2.1 τ hτ
  have hsdT' : IsSubdirectSolutionSet d T' := fun v a => by
    obtain ⟨_, hText, _⟩ := MultiSortedCSP.acyclic_is1Consistent_spec d T hwfT h1T hlocT hacycT
    obtain ⟨τ, hτ, hv⟩ :=
      hText v a.val (((MultiSortedCSP.isWeakeningOf_spec hweakT').1 v.val).subset a.property)
    exact ⟨τ, hsol_sub τ hτ, hv⟩
  have hE0_ne : (T'.solutionSet d ∩ {τ | ∀ v, τ v ∈ D₁ (φ (v.cast hweakT'.1))}).Nonempty := by
    obtain ⟨hwfR, _, _, h1R, hlocR, hacycR, hpullR, _⟩ :=
      restrictAllDoms_covering_spec hwfT hwf hcc.1 hcovT hD₁.1
    obtain ⟨⟨τ, hτ⟩, _, _⟩ := MultiSortedCSP.acyclic_is1Consistent_spec d _ hwfR h1R hlocR
      (hacycR hacycT)
    obtain ⟨hτT, hτD⟩ := hpullR τ hτ
    exact ⟨τ, hsol_sub τ hτT, hτD⟩
  have hT'exp : IsExpandedCovering d T' I (φ ∘ Fin.cast hweakT'.1) :=
    isExpandedCovering_of_weakening_covering hwfT' hcovT hweakT'
      (fun c hc => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
        exact (hcr.2 ⟨j, hj⟩).1)
      (fun c hc => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
        exact (hcrT'.2 ⟨j, hj⟩).1)
  have hmain := empty_B0_bridge_at_coord hw_idem hwf hpoly ht hD₁ hcr hrect z hdiv hσ_lin
    hwfT h1T hacycT hconnT hcovT hφu₀ hwfT' hpolyT' h1T' hweakT' hT'exp hsdT' hE0_ne hcrT'
  exact isConnectedLinearType_of_bridges_from_var hw_idem hwf hcc hpoly hrect z hdiv.1
    (fun j i => (hmain j i).1) (fun j i => (hmain j i).2)

/-- Select an irredundant cover by labelled sets. For each selected label, its private point
also carries a certificate. Labels are only needed for inclusion-minimal sets at that point. -/
theorem exists_certified_private_cover {α β : Type*} (U₀ : Finset α) (F₀ : Finset (Finset α))
    (mask : β → Finset α) (eligible : β → Prop) (cert : β → α → Prop)
    (cov : ∀ B ∈ U₀, ∃ S ∈ F₀, B ∈ S)
    (pick : ∀ S ∈ F₀, ∀ B ∈ S, (∀ T ∈ F₀, T ⊂ S → B ∉ T) →
      ∃ J, mask J = S ∧ eligible J ∧ cert J B) :
    ∃ Ω : List β, (∀ J ∈ Ω, eligible J) ∧ (∀ B ∈ U₀, ∃ J ∈ Ω, B ∈ mask J) ∧
      ∀ i : Fin Ω.length, ∃ B ∈ U₀,
        (∀ j : Fin Ω.length, j ≠ i → B ∉ mask Ω[j]) ∧ cert Ω[i] B := by
  classical
  have solve (F : Finset (Finset α)) (sub : F ⊆ F₀)
      (down : ∀ S ∈ F, ∀ T ∈ F₀, T ⊂ S → T ∈ F)
      (U : Finset α) (hc : ∀ B ∈ U, ∃ S ∈ F, B ∈ S) :
      ∃ Ω : List β, (∀ J ∈ Ω, mask J ∈ F ∧ eligible J) ∧ (∀ B ∈ U, ∃ J ∈ Ω, B ∈ mask J) ∧
        ∀ i : Fin Ω.length, ∃ B ∈ U,
          (∀ j : Fin Ω.length, j ≠ i → B ∉ mask Ω[j]) ∧ cert Ω[i] B := by
    induction F using Finset.strongInductionOn generalizing U with
    | _ F ih =>
      by_cases he : U.Nonempty
      case neg =>
        rw [Finset.not_nonempty_iff_eq_empty.mp he]
        exact ⟨[], by simp, by simp, fun i => i.elim0⟩
      obtain ⟨C, hC⟩ := he
      obtain ⟨T, hT, _⟩ := hc C hC
      obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image F Finset.card ⟨T, hT⟩
      have smaller := ih (F.erase S) (Finset.erase_ssubset hS)
        (fun _ ht => sub (Finset.mem_erase.mp ht).2) (by
          intro T hT V hV hlt
          have ht := (Finset.mem_erase.mp hT).2
          exact Finset.mem_erase.mpr ⟨fun e => (Finset.card_lt_card hlt).not_ge
            (e.symm ▸ hmax T ht), down T ht V hV hlt⟩)
      by_cases skip : ∀ B ∈ U, ∃ T ∈ F.erase S, B ∈ T
      · obtain ⟨Ω, hΩ, hcov, hmin⟩ := smaller U skip
        exact ⟨Ω, fun J hJ => ⟨(Finset.mem_erase.mp (hΩ J hJ).1).2, (hΩ J hJ).2⟩, hcov, hmin⟩
      push Not at skip
      obtain ⟨B, hB, priv⟩ := skip
      have bs : B ∈ S := by
        obtain ⟨T, ht, hb⟩ := hc B hB
        by_cases e : T = S
        · exact e ▸ hb
        exact (priv T (Finset.mem_erase.mpr ⟨e, ht⟩) hb).elim
      obtain ⟨J, eq, sat, ok⟩ := pick S (sub hS) B bs fun T ht hlt =>
        priv T (Finset.mem_erase.mpr ⟨hlt.ne, down S hS T ht hlt⟩)
      obtain ⟨Ω, hΩ, hcov, hmin⟩ := smaller (U \ S) (by
        intro X hx
        obtain ⟨hu', hs⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨T, ht, hxt⟩ := hc X hu'
        exact ⟨T, Finset.mem_erase.mpr ⟨fun e => hs (e ▸ hxt), ht⟩, hxt⟩)
      refine ⟨J :: Ω, fun K hk => ?_, fun X hx => ?_, fun i => ?_⟩
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨eq.symm ▸ hS, sat⟩
        exact ⟨(Finset.mem_erase.mp (hΩ _ hk).1).2, (hΩ _ hk).2⟩
      · by_cases hs : X ∈ S
        · exact ⟨J, List.mem_cons_self, eq.symm ▸ hs⟩
        obtain ⟨K, hk, hn⟩ := hcov X (Finset.mem_sdiff.mpr ⟨hx, hs⟩)
        exact ⟨K, List.mem_cons_of_mem _ hk, hn⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · refine ⟨B, hB, ?_, ok⟩
          intro j
          refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) j
          exact priv _ (hΩ _ (List.getElem_mem j.isLt)).1
        · obtain ⟨X, hx, ho, hr⟩ := hmin i
          obtain ⟨hu', hs⟩ := Finset.mem_sdiff.mp hx
          refine ⟨X, hu', ?_, hr⟩
          intro j
          refine Fin.cases (fun _ => ?_) (fun j ne => ho j fun e => ne (congrArg Fin.succ e)) j
          exact fun (h : X ∈ mask J) => hs (eq ▸ h)
  obtain ⟨Ω, hΩ, hcov, hmin⟩ := solve F₀ (fun _ h => h) (fun _ _ _ h _ => h) U₀ cov
  exact ⟨Ω, fun J hJ => (hΩ J hJ).2, hcov, hmin⟩

/-- Materialize a unique cover at one constraint index. The new instance has a solution
in the crucial box, and each of its solutions solves the indexed relaxation. -/
theorem exists_indexed_uniqueCover_weakening {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (h1 : I.Is1Consistent d) (hpoly : I.HasPolymorphism d w)
    {D₁ : Fin I.numVars → Set (Fin d)}
    (hcr : I.IsCrucialFor d w hw_idem hwf hpoly {σ | ∀ x, σ x ∈ D₁ x})
    (k : Fin I.constraints.length) :
    let self : I.IsWeakeningOf d I :=
      ⟨rfl, rfl, fun c hc => ⟨c, hc, id, fun _ => rfl, fun _ ht => ht⟩⟩
    let orig : CritWeakening d I w hw_idem :=
      ⟨I.constraints, I, rfl, hwf, hpoly, h1, self, fun j => ⟨(hcr.2 j).1, (hcr.2 j).2.1⟩⟩
    ∃ cs : List MultiConstraint,
      let J : MultiSortedCSP := ⟨I.numVars, I.domains, cs⟩
      J.WellFormed d ∧ J.Is1Consistent d ∧ J.HasPolymorphism d w ∧ J.IsWeakeningOf d I ∧
      (J.solutionSet d ∩ {s | ∀ x, s x ∈ D₁ x}).Nonempty ∧
      ∀ s ∈ J.solutionSet d, SolvesRelaxed orig k s := by
  classical
  intro self orig
  let c := I.constraints[k]
  have hc : c ∈ I.constraints := List.getElem_mem k.isLt
  have hsc := (hwf.2.2 c hc).1
  let R := c.uniqueCover d I w hw_idem hpoly hsc
  have cover := (hcr.2 k).2.1.2.1.uniqueCover_spec
  let b : MultiConstraint := materializeConstraint d I c.scope R
  have hmat := materializeConstraint_spec (I := I) R
  have hnew : b.WellFormed d I.numVars := hmat.2.2 hsc
  have hr' (t : Fin c.scope.length → Fin d) : t ∈ b.relSet d ↔
      ∃ ht : ∀ i, t i ∈ I.domSet d c.scope[i.val], (fun i => ⟨t i, ht i⟩) ∈ R := hmat.1 t
  have inc : c.relSet d ⊆ b.relSet d := fun t ht =>
    (hr' t).mpr ⟨(h1.1 c hc t ht).1, cover.2.1.subset ht⟩
  let cs := List.ofFn fun j : Fin I.constraints.length => if j = k then b else I.constraints[j]
  have cases_cs {a} (ha : a ∈ cs) : a = b ∨ ∃ j : Fin I.constraints.length, j ≠ k ∧
      I.constraints[j] = a := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    by_cases e : j = k
    · exact .inl (ite_eq_left e)
    · exact .inr ⟨j, e, (ite_eq_right e).symm⟩
  have kind {a} (ha : a ∈ cs) : a = b ∨ a ∈ I.constraints := by
    rcases cases_cs ha with e | ⟨j, _, rfl⟩
    · exact .inl e
    · exact .inr (List.getElem_mem j.isLt)
  refine ⟨cs, ⟨hwf.1, hwf.2.1, fun a ha => ?_⟩, ⟨fun a ha => ?_, fun a ha => ?_⟩,
    ⟨hpoly.1, fun a ha => ?_⟩, ⟨rfl, rfl, fun a ha => ?_⟩, ?_, ?_⟩
  · rcases kind ha with rfl | h
    · exact hnew
    · exact hwf.2.2 _ h
  · rcases kind ha with rfl | h
    · exact fun t ht => ⟨((hr' t).mp ht).choose, fun i j hij =>
        congrArg t (Fin.ext ((hcr.2 k).1.getElem_inj_iff.mp hij))⟩
    · exact h1.1 _ h
  · rcases kind ha with rfl | h
    · intro i a ha
      obtain ⟨t, ht, e⟩ := h1.2 c hc i a ha
      exact ⟨t, inc ht, e⟩
    · exact h1.2 _ h
  · rcases kind ha with rfl | h
    · intro u hu
      choose hdom hR using fun j => (hr' _).mp (hu j)
      exact (hr' _).mpr ⟨_, cover.1 m (wnuOp m) (fun j i => ⟨u j i, hdom j i⟩) hR⟩
    · exact hpoly.2 _ h
  · rcases kind ha with rfl | h
    · exact ⟨c, hc, id, fun _ => rfl, fun _ ht => inc ht⟩
    · exact ⟨a, h, id, fun _ => rfl, fun _ ht => ht⟩
  · obtain ⟨s, hs, hd, ho, hrk⟩ := (hcr.2 k).2.2 _ cover.1 cover.2.1
    refine ⟨s, ⟨hd, fun a ha => ?_⟩, hs⟩
    rcases cases_cs ha with rfl | ⟨j, ne, rfl⟩
    · exact ⟨fun i => hsc _ (List.getElem_mem i.isLt), (hr' _).mpr ⟨_, hrk⟩⟩
    exact ⟨_, ho j ne⟩
  · rintro s ⟨hd, hs⟩
    obtain ⟨_, hb⟩ := hs b (List.mem_ofFn.mpr ⟨k, ite_eq_left rfl⟩)
    refine ⟨hd, fun j hj => ?_, ((hr' _).mp hb).choose_spec⟩
    exact (hs I.constraints[j] (List.mem_ofFn.mpr ⟨j, ite_eq_right hj⟩)).choose_spec

/-- Construct the minimal covering family `Ω` by selecting finite sets of missed boxes. -/
theorem exists_omega_family {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (h1 : I.Is1Consistent d) (hpoly : I.HasPolymorphism d w)
    {D₁ : Fin I.numVars → Set (Fin d)}
    (hcr : I.IsCrucialFor d w hw_idem hwf hpoly {σ | ∀ x, σ x ∈ D₁ x})
    (ℬ₀ : Finset (Fin I.numVars → Set (Fin d)))
    (hB_sub : ∀ B ∈ ℬ₀, ∀ x, B x ⊆ D₁ x) :
    ∃ Ω : List (CritWeakening d I w hw_idem),
      (∀ B ∈ ℬ₀, ∃ J ∈ Ω, J.toCSP.solutionSet d ∩ {σ | ∀ x, σ x ∈ B (x.cast J.weak.1)} = ∅) ∧
      (∀ (idx : Fin Ω.length),
        let J := Ω[idx]
        ∃ B ∈ ℬ₀,
          (∀ (idx' : Fin Ω.length), idx' ≠ idx →
            ((Ω[idx']).toCSP.solutionSet d ∩
              {σ | ∀ x, σ x ∈ B (x.cast (Ω[idx']).weak.1)}).Nonempty) ∧
          (∀ k : Fin J.toCSP.constraints.length,
            ∃ σ : Fin I.numVars → Fin d, (∀ x, σ x ∈ B x) ∧ SolvesRelaxed J k σ)) ∧
      ((∀ J ∈ Ω, J.toCSP = I) ∧ Ω ≠ [] ∨
        ∀ J ∈ Ω, (J.toCSP.solutionSet d ∩ {σ | ∀ x, σ x ∈ D₁ (x.cast J.weak.1)}).Nonempty) := by
  classical
  let Box := Fin I.numVars → Set (Fin d)
  let inst (cs : List MultiConstraint) : MultiSortedCSP := ⟨I.numVars, I.domains, cs⟩
  let hit (cs : List MultiConstraint) (B : Box) :=
    ((inst cs).solutionSet d ∩ {s | ∀ x, s x ∈ B x}).Nonempty
  let good (cs : List MultiConstraint) :=
    (inst cs).WellFormed d ∧ (inst cs).Is1Consistent d ∧ (inst cs).HasPolymorphism d w ∧
    (inst cs).IsWeakeningOf d I ∧ hit cs D₁
  let miss (cs : List MultiConstraint) := ℬ₀.filter fun B => ¬ hit cs B
  let allMasks := ℬ₀.powerset.filter fun S => ∃ cs, good cs ∧ miss cs = S
  have mask_mem (cs) (hg : good cs) : miss cs ∈ allMasks :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), cs, hg, rfl⟩
  have self : I.IsWeakeningOf d I :=
    ⟨rfl, rfl, fun c hc => ⟨c, hc, id, fun _ => rfl, fun _ ht => ht⟩⟩
  let orig : CritWeakening d I w hw_idem :=
    ⟨I.constraints, I, rfl, hwf, hpoly, h1, self, fun k => ⟨(hcr.2 k).1, (hcr.2 k).2.1⟩⟩
  by_cases cov : ∀ B ∈ ℬ₀, ∃ S ∈ allMasks, B ∈ S
  case neg =>
    push Not at cov
    obtain ⟨B, hB, hex⟩ := cov
    refine ⟨[orig], fun C hC => ⟨orig, by simp, Set.eq_empty_iff_forall_notMem.mpr ?_⟩,
      ?_, Or.inl ⟨by simp [orig], by simp⟩⟩
    · exact fun s hs => Set.eq_empty_iff_forall_notMem.mp hcr.1 s
        ⟨hs.1, fun x => hB_sub C hC x (hs.2 x)⟩
    intro idx
    have hi : idx = ⟨0, by simp⟩ := Fin.eq_zero idx
    subst idx
    refine ⟨B, hB, fun j hj => (hj (Fin.eq_zero j)).elim, fun k => ?_⟩
    -- At the sole index of [orig], the projected constraint list reduces to the original one.
    change Fin I.constraints.length at k
    obtain ⟨cs, wf, one, poly, weak, sat, relax⟩ :=
      exists_indexed_uniqueCover_weakening hw_idem hwf h1 hpoly hcr k
    have yes : hit cs B := by
      by_contra hn
      exact hex _ (mask_mem cs ⟨wf, one, poly, weak, sat⟩) (Finset.mem_filter.mpr ⟨hB, hn⟩)
    obtain ⟨s, hs, hbox⟩ := yes
    exact ⟨s, hbox, relax s hs⟩
  let hits (J : CritWeakening d I w hw_idem) (B : Box) :=
    (J.toCSP.solutionSet d ∩ {s | ∀ x, s x ∈ B (x.cast J.weak.1)}).Nonempty
  let mask (J : CritWeakening d I w hw_idem) := ℬ₀.filter fun B => ¬ hits J B
  let cert (J : CritWeakening d I w hw_idem) (B : Box) :=
    ∀ k : Fin J.toCSP.constraints.length,
      ∃ s : Fin I.numVars → Fin d, (∀ x, s x ∈ B x) ∧ SolvesRelaxed J k s
  suffices pick : ∀ S ∈ allMasks, ∀ B ∈ S, (∀ T ∈ allMasks, T ⊂ S → B ∉ T) →
      ∃ J, mask J = S ∧ hits J D₁ ∧ cert J B by
    obtain ⟨Ω, hΩ, hcov, hmin⟩ :=
      exists_certified_private_cover ℬ₀ allMasks mask (fun J => hits J D₁) cert cov pick
    refine ⟨Ω, fun B hB => ?_, fun i => ?_, Or.inr hΩ⟩
    · obtain ⟨J, hJ, hn⟩ := hcov B hB
      exact ⟨J, hJ, Set.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hn).2⟩
    · obtain ⟨B, hB, ho, hr⟩ := hmin i
      refine ⟨B, hB, fun j hj => ?_, hr⟩
      by_contra hn
      exact ho j hj (Finset.mem_filter.mpr ⟨hB, hn⟩)
  intro S hS B bs minimal
  obtain ⟨cs, ⟨wf, one, poly, weak, sat⟩, hm⟩ := (Finset.mem_filter.mp hS).2
  have hmiss : B ∈ miss cs := hm.symm ▸ bs
  obtain ⟨hB, no⟩ := Finset.mem_filter.mp hmiss
  obtain ⟨cs', wf', poly', weak', one', _, _, cr⟩ :=
    (inst cs).exists_crucial_weakening w hw_idem wf one poly {s | ∀ x, s x ∈ B x}
      (Set.not_nonempty_iff_eq_empty.mp no)
  have tr : (inst cs').IsWeakeningOf d I := by
    refine ⟨rfl, rfl, fun a ha => ?_⟩
    obtain ⟨b, hb, g, hg, hgb⟩ := weak'.2.2 a ha
    obtain ⟨c, hcc, f, hf, hfc⟩ := weak.2.2 b hb
    exact ⟨c, hcc, f ∘ g, fun i => (hf (g i)).trans (hg i), fun t ht => hgb _ (hfc t ht)⟩
  have lift (D : Box) : hit cs D → hit cs' D := by
    rintro ⟨s, hs, hd⟩
    exact ⟨s, (MultiSortedCSP.isWeakeningOf_spec weak').2.1 s hs, hd⟩
  let J : CritWeakening d I w hw_idem :=
    ⟨cs', inst cs', rfl, wf', poly', one', tr, fun k => ⟨(cr.2 k).1, (cr.2 k).2.1⟩⟩
  refine ⟨J, ?_, lift D₁ sat, fun k => ?_⟩
  · -- J has the original domains by construction, so its index casts reduce to identities.
    change miss cs' = S
    by_contra ne
    have sub' : miss cs' ⊆ S := by
      rw [← hm]
      intro X hx
      obtain ⟨hx', hn⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx', fun h => hn (lift X h)⟩
    exact minimal _ (mask_mem cs' ⟨wf', one', poly', tr, lift D₁ sat⟩)
      (Finset.ssubset_iff_subset_ne.mpr ⟨sub', ne⟩)
      (Finset.mem_filter.mpr ⟨hB, Set.not_nonempty_iff_eq_empty.mpr cr.1⟩)
  · have cover := (cr.2 k).2.1.2.1.uniqueCover_spec
    obtain ⟨s, hs, hd, ho, hr⟩ := (cr.2 k).2.2 _ cover.1 cover.2.1
    exact ⟨s, hs, hd, ho, hr⟩

/-- Move a private box along an implication of expanded-covering tests. Only the failure of the
distinguished member at the new box needs to be supplied separately. -/
theorem transfer_private_crucial {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} {hi : ∀ a, w (fun _ => a) = a}
    (J : CritWeakening d I w hi) {B C : Fin I.numVars → Set (Fin d)}
    (lift : ∀ (T : MultiSortedCSP) (S : Fin T.numVars → Fin I.numVars),
      T.WellFormed d → T.Is1Consistent d → T.HasPolymorphism d w → IsExpandedCovering d T I S →
      (T.solutionSet d ∩ {s | ∀ x, s x ∈ B (S x)}).Nonempty →
      (T.solutionSet d ∩ {s | ∀ x, s x ∈ C (S x)}).Nonempty)
    (rel : ∀ k : Fin J.toCSP.constraints.length,
      ∃ s : Fin I.numVars → Fin d, (∀ x, s x ∈ B x) ∧ SolvesRelaxed J k s)
    (miss : J.toCSP.solutionSet d ∩ {s | ∀ x, s x ∈ C (x.cast J.weak.1)} = ∅) :
    J.toCSP.IsCrucialFor d w hi J.wf J.poly {s | ∀ x, s x ∈ C (x.cast J.weak.1)} := by
  have step (k : Fin J.toCSP.constraints.length) := (J.crit k).2.2.1.uniqueCover_spec
  have cr : J.toCSP.IsCrucialFor d w hi J.wf J.poly {s | ∀ x, s x ∈ B (x.cast J.weak.1)} := by
    refine ⟨Set.eq_empty_iff_forall_notMem.mpr ?_, fun k =>
      ⟨(J.crit k).1, (J.crit k).2, fun R hR hlt => ?_⟩⟩
    · exact fun s hs => Set.not_nonempty_iff_eq_empty.mpr miss
        (lift_weakening_box hi lift J.wf J.oneC J.poly J.weak ⟨s, hs⟩)
    obtain ⟨s, hs, hd, ho, hr⟩ := rel k
    exact ⟨s ∘ Fin.cast J.weak.1, fun x => hs _, hd, ho, (step k).2.2 R hR hlt hr⟩
  refine ⟨miss, fun k => ⟨(J.crit k).1, (J.crit k).2, fun R hR hlt => ?_⟩⟩
  obtain ⟨cs, wf, one, poly, weak, hit, relax⟩ :=
    exists_indexed_uniqueCover_weakening hi J.wf J.oneC J.poly cr k
  let T : MultiSortedCSP := ⟨J.toCSP.numVars, J.toCSP.domains, cs⟩
  have wt : T.IsWeakeningOf d I := by
    refine ⟨J.weak.1, J.weak.2.1, fun c hc => ?_⟩
    obtain ⟨a, ha, g, hg, hga⟩ := weak.2.2 _ hc
    obtain ⟨b, hb, f, hf, hfb⟩ := J.weak.2.2 _ ha
    exact ⟨b, hb, f ∘ g, fun i => (hf (g i)).trans (hg i), fun u hu => hga _ (hfb u hu)⟩
  obtain ⟨s, hs, hc⟩ := lift_weakening_box hi lift wf one poly wt hit
  obtain ⟨hd, ho, hr⟩ := relax s hs
  exact ⟨s, hc, hd, ho, (step k).2.2 R hR hlt hr⟩

/-- Subcase 1: select one IH box and an auxiliary covering blocking every remaining box at which
the IH witness might be satisfiable. -/
theorem exists_terminal_crucial_member {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hi : ∀ a, w (fun _ => a) = a)
    (wf : I.WellFormed d) (poly : I.HasPolymorphism d w)
    (U : Finset (Fin I.numVars → Set (Fin d)))
    (hne : ∀ B ∈ U, ∀ x, (B x).Nonempty) (hsub : ∀ B ∈ U, ∀ x, B x ⊆ I.domSet d x.val)
    (Ω : List (CritWeakening d I w hi))
    (cov : ∀ B ∈ U, ∃ J ∈ Ω,
      J.toCSP.solutionSet d ∩ {s | ∀ x, s x ∈ B (x.cast J.weak.1)} = ∅)
    (idx : Fin Ω.length)
    (priv : let J := Ω[idx]
      ∃ B ∈ U, (∀ j : Fin Ω.length, j ≠ idx →
        ((Ω[j]).toCSP.solutionSet d ∩ {s | ∀ x, s x ∈ B (x.cast (Ω[j]).weak.1)}).Nonempty) ∧
        (∀ k : Fin J.toCSP.constraints.length,
          ∃ s : Fin I.numVars → Fin d, (∀ x, s x ∈ B x) ∧ SolvesRelaxed J k s)) :
    let J := Ω[idx]
    ∃ A ∈ U, J.toCSP.IsCrucialFor d w hi J.wf J.poly {s | ∀ x, s x ∈ A (x.cast J.weak.1)} ∧
      ∃ Q : BoxTest I w, Function.Surjective Q.proj ∧ Q.Hit A ∧
        ∀ C ∈ U, Q.Hit C → ∀ T : BoxTest I w, T.Hit C → T.Hit A := by
  intro J
  obtain ⟨B, hb, others, rel⟩ := priv
  obtain ⟨A, ha, lift, sep⟩ := exists_terminal_box U (fun P : BoxTest I w => P.Hit) B hb
  refine ⟨A, ha, transfer_private_crucial J (B := B)
    (fun T S h o p e => lift ⟨T, S, h, o, p, e⟩) rel ?_,
    exists_auxiliary_test wf poly U ha (hne A ha) (hsub A ha) sep⟩
  obtain ⟨X, hx, miss⟩ := cov A ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  let l : Fin Ω.length := ⟨j, hj⟩
  by_cases e : l = idx
  · unfold J
    rw [← e]
    exact miss
  exact (Set.not_nonempty_iff_eq_empty.mpr miss (lift_weakening_box (B := B) (C := A) hi
    (fun T S h o p ex => lift ⟨T, S, h, o, p, ex⟩) (Ω[l]).wf (Ω[l]).oneC (Ω[l]).poly
    (Ω[l]).weak (others l e))).elim

/-- One call to the smaller-box induction hypothesis produces the distinguished core. Its
companion is onto and their box-feasibility sets are disjoint. -/
theorem exists_separated_oneC_pair {d m K : ℕ} [NeZero m]
    (ih : ∀ K' < K, ZhukStrongCrucialAt d m K')
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hi : ∀ a : Fin d, w (fun _ => a) = a)
    (wf : I.WellFormed d) (cc : I.IsCycleConsistent d) (irr : I.IsIrreducible d)
    (poly : I.HasPolymorphism d w)
    (spec : ∀ x, (I.domWNUAlg d w hi poly x).IsSpecialWNUTerm (wnuTerm m))
    {D : Fin I.numVars → Set (Fin d)} (hK : totalBoxCard D ≤ K)
    (hD : IsGlobalStrongReduction I w hi poly D)
    (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (hdiv : (I.domWNUAlg d w hi poly z).IsDividingCong σ {a | a.val ∈ D z})
    (U : Finset (Fin I.numVars → Set (Fin d)))
    (hu : ∀ B : Fin I.numVars → Set (Fin d), B ∈ U ↔
      ∃ a₀ : I.domSet d z.val, a₀.val ∈ D z ∧
        let cls := {a : Fin d | ∃ ha : a ∈ I.domSet d z.val, a ∈ D z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
        B = arcConsistentClosure d I (Function.update D z cls) ∧ ∀ x, (B x).Nonempty)
    (Ω : List (CritWeakening d I w hi))
    (cov : ∀ B ∈ U, ∃ J ∈ Ω,
      J.toCSP.solutionSet d ∩ {s | ∀ x, s x ∈ B (x.cast J.weak.1)} = ∅)
    (priv : ∀ idx : Fin Ω.length,
      let J := Ω[idx]
      ∃ B ∈ U, (∀ j : Fin Ω.length, j ≠ idx →
        ((Ω[j]).toCSP.solutionSet d ∩ {s | ∀ x, s x ∈ B (x.cast (Ω[j]).weak.1)}).Nonempty) ∧
        (∀ k : Fin J.toCSP.constraints.length,
          ∃ s : Fin I.numVars → Fin d, (∀ x, s x ∈ B x) ∧ SolvesRelaxed J k s))
    (idx : Fin Ω.length)
    (fail : ¬ (IsSubdirectSolutionSet d Ω[idx].toCSP ∧
      IsConnectedLinearType Ω[idx].toCSP w hi Ω[idx].wf Ω[idx].poly)) :
    ∃ A ∈ U, ∃ P Q : BoxTest I w, Function.Surjective Q.proj ∧ Q.Hit A ∧
      (∀ C ∈ U, Q.Hit C → ¬ P.Hit C) ∧
      P.obj.IsCrucialFor d w hi P.wf P.poly {s | ∀ x, s x ∈ A (P.proj x)} ∧
      ∃ (V : MultiSortedCSP) (fv : V.WellFormed d) (pv : V.HasPolymorphism d w),
        V.numVars = P.obj.numVars ∧ V.domains = P.obj.domains ∧
        (∀ c ∈ V.constraints, c ∈ P.obj.constraints) ∧ V.IsCycleConsistent d ∧
        V.isLocallyNonempty = true ∧ V.IsActiveLinked d ∧ V.constraints ≠ [] ∧
        ¬ IsSubdirectSolutionSet d V ∧ IsConnectedLinearType V w hi fv pv := by
  have red (B) (hb : B ∈ U) := dividing_fibre_descent hi wf cc.1 poly
    (fun x => (spec x).hasTaylorTerm) hD z hdiv ((hu B).mp hb)
  obtain ⟨A, ha, cr, Q, onto, hit, test⟩ := exists_terminal_crucial_member hi wf poly U
    (fun B hb => (red B hb).1.1.1) (fun B hb => (red B hb).1.1.2.1) Ω cov idx (priv idx)
  let J := Ω[idx]
  have ej : IsExpandedCovering d J.toCSP I (Fin.cast J.weak.1) :=
    IsExpandedCovering.of_isWeakeningOf J.wf J.weak fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      exact (J.crit ⟨j, hj⟩).1
  have wk := ((expanded_iff_weak_shape cc.1 (red A ha).1.1.1 (red A ha).1.1.2.1 cr).mp ej).1
  have hcc := (MultiSortedCSP.isWeakeningOf_spec J.weak).2.2.2.1 J.oneC cc
  have hirr := MultiSortedCSP.IsIrreducible.of_hasWeakCovering wf
    (fun x => (hD.1.1 x).mono (hD.1.2.1 x)) cc irr wk
  have hs (x : Fin J.toCSP.numVars) := isSpecialWNUTerm_domWNUAlg_of_domEq
    (hpolyJ := J.poly) (y := x) hi (wk.1 x) (spec (x.cast J.weak.1))
  have hg := wk.pull_global (pj := J.poly) wf J.wf (red A ha).1
  have sz : totalBoxCard (I := J.toCSP) (A ∘ Fin.cast J.weak.1) = totalBoxCard A :=
    Equiv.sum_comp (finCongr J.weak.1) (fun x => (A x).ncard)
  obtain ⟨L, S, fl, pl, V, fv, pv, ex, one, crucial, rest⟩ :=
    ((ih _ (lt_of_lt_of_le (red A ha).2 hK) hi J.wf hcc hirr J.poly hs sz.le hg cr).2.resolve_left
      fail)
  let P : BoxTest I w := ⟨L, Fin.cast J.weak.1 ∘ S, fl, one, pl, ej.comp ex⟩
  exact ⟨A, ha, P, Q, onto, hit, fun C hc hq hp =>
    Set.not_nonempty_iff_eq_empty.mpr crucial.1 (test C hc hq P hp), crucial, V, fv, pv, rest⟩

/-- Nonempty-closure branch, subcase 1: if a member `Ω[idx₀]` fails `(1b)`, pass to a terminal
private box, apply the induction hypothesis once, and retain its linked witness across tree
attachment, `Δ`-coherence constraints, and crucial extraction. -/
theorem zhuk_crucial_case2_subcase1 {d m K : ℕ} [NeZero m]
    (ih : ∀ K' < K, ZhukStrongCrucialAt d m K')
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hcc : I.IsCycleConsistent d) (hirr : I.IsIrreducible d)
    (hpoly : I.HasPolymorphism d w)
    (hspec : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsSpecialWNUTerm (wnuTerm m))
    {D₁ : Fin I.numVars → Set (Fin d)} (hK : totalBoxCard D₁ ≤ K)
    (hD₁ : IsGlobalStrongReduction I w hw_idem hpoly D₁)
    (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (hdiv : (I.domWNUAlg d w hw_idem hpoly z).IsDividingCong σ {a | a.val ∈ D₁ z})
    (ℬ₀ : Finset (Fin I.numVars → Set (Fin d)))
    (hB₀_spec : ∀ B : Fin I.numVars → Set (Fin d), B ∈ ℬ₀ ↔
      ∃ a₀ : I.domSet d z.val, a₀.val ∈ D₁ z ∧
        let cls := {a : Fin d | ∃ ha : a ∈ I.domSet d z.val, a ∈ D₁ z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
        B = arcConsistentClosure d I (Function.update D₁ z cls) ∧ ∀ x, (B x).Nonempty)
    (Ω : List (CritWeakening d I w hw_idem))
    (hΩ_cov : ∀ B ∈ ℬ₀, ∃ J ∈ Ω,
      J.toCSP.solutionSet d ∩ {σ | ∀ x, σ x ∈ B (x.cast J.weak.1)} = ∅)
    (hΩ_min : ∀ idx : Fin Ω.length,
      let J := Ω[idx]
      ∃ B ∈ ℬ₀,
        (∀ idx' : Fin Ω.length, idx' ≠ idx →
          ((Ω[idx']).toCSP.solutionSet d ∩
            {σ | ∀ x, σ x ∈ B (x.cast (Ω[idx']).weak.1)}).Nonempty) ∧
        (∀ k : Fin J.toCSP.constraints.length,
          ∃ τ : Fin I.numVars → Fin d, (∀ x, τ x ∈ B x) ∧ SolvesRelaxed J k τ))
    (idx₀ : Fin Ω.length)
    (hfail : ¬ (IsSubdirectSolutionSet d Ω[idx₀].toCSP ∧
      IsConnectedLinearType Ω[idx₀].toCSP w hw_idem Ω[idx₀].wf Ω[idx₀].poly)) :
    ∃ (J : MultiSortedCSP) (S : Fin J.numVars → Fin I.numVars)
      (hwfJ : J.WellFormed d) (hpolyJ : J.HasPolymorphism d w)
      (Υ : MultiSortedCSP) (hwfΥ : Υ.WellFormed d) (hpolyΥ : Υ.HasPolymorphism d w),
      IsExpandedCovering d J I S ∧ J.Is1Consistent d ∧
      J.IsCrucialFor d w hw_idem hwfJ hpolyJ {σ | ∀ x, σ x ∈ D₁ (S x)} ∧
      Υ.numVars = J.numVars ∧ Υ.domains = J.domains ∧
      (∀ c ∈ Υ.constraints, c ∈ J.constraints) ∧
      Υ.IsCycleConsistent d ∧ Υ.isLocallyNonempty = true ∧
      Υ.IsActiveLinked d ∧ Υ.constraints ≠ [] ∧
      ¬ IsSubdirectSolutionSet d Υ ∧
      IsConnectedLinearType Υ w hw_idem hwfΥ hpolyΥ := by
  obtain ⟨A, ha, P, Q, onto, hit, disj, cp, V, fv, pv, hn, hd, sub, _, _, link, ne, ns, lin⟩ :=
    exists_separated_oneC_pair ih hw_idem hwf hcc hirr hpoly hspec hK hD₁ z hdiv ℬ₀
      hB₀_spec Ω hΩ_cov hΩ_min idx₀ hfail
  have fibre := (hB₀_spec A).mp ha
  have red := dividing_fibre_descent hw_idem hwf hcc.1 hpoly
    (fun x => (hspec x).hasTaylorTerm) hD₁ z hdiv fibre
  obtain ⟨J, ι, inj, pr, sur, split, lift⟩ := join_separated_tests P Q onto hit
  have miss (C) (hc : C ∈ ℬ₀) (h : J.Hit C) := disj C hc (split C h).2 (split C h).1
  obtain ⟨K', u, iu, pu, ext, no⟩ :=
    attach_separated_tests hwf hcc.1 hD₁ red.1.1 z ℬ₀ hB₀_spec P J inj pr sur miss lift
  obtain ⟨M, v, iv, p, e, cm⟩ :=
    extract_lifted_core hcc.1 hD₁ z hdiv.1.1 fibre P K' iu pu ext no
  have weak := ((expanded_iff_weak_shape hcc.1 hD₁.1.1 hD₁.1.2.1 cm).mp M.exp).1
  have loc := isLocallyNonempty_of_isOneConsistentFamily M.wf (weak.pull_one hwf M.wf hD₁.1)
  have dom (x) : M.obj.domSet d (v x).val = P.obj.domSet d x.val :=
    ((M.exp.1 _).trans (congrArg (fun y => I.domSet d y.val) (p x))).trans (P.exp.1 _).symm
  have copies (b) (hb : b ∈ V.constraints) : ∃ c ∈ M.obj.constraints, Replica d v b c := by
    obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp (sub b hb)
    rw [← eq]
    exact retained_core_copy hD₁.1.2.1 P M p e cp cm ⟨j, hj⟩
  obtain ⟨n, ds, cs⟩ := V
  dsimp only at hn hd
  subst n ds
  obtain ⟨U, fu, pu', rest⟩ := embed_linked_witness (V := ⟨P.obj.numVars, P.obj.domains, cs⟩)
    M hcc loc v iv dom copies link ne ns lin
  exact ⟨M.obj, M.proj, M.wf, M.poly, U, fu, pu', M.exp, M.one, cm, rest⟩

/-- Subcase 2 step 1: since some `J ∈ Ω` satisfies `(1b)` and misses its private closed fibre
while hitting `D₁`, attaching blocking trees and invoking `exists_bridge_of_subdirect_step` rules
out `.pc` and establishes `(I.domWNUAlg d w hw_idem hpoly z).IsLinearCong σ`. -/
theorem subcase2_isLinearCong_sigma {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hcc : I.IsCycleConsistent d) (hpoly : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).HasTaylorTerm)
    {D₁ : Fin I.numVars → Set (Fin d)} (hD₁ : IsGlobalStrongReduction I w hw_idem hpoly D₁)
    (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (hdiv : (I.domWNUAlg d w hw_idem hpoly z).IsDividingCong σ {a | a.val ∈ D₁ z})
    (ℬ₀ : Finset (Fin I.numVars → Set (Fin d))) (hℬ₀_ne : ℬ₀.Nonempty)
    (hB₀_spec : ∀ B : Fin I.numVars → Set (Fin d), B ∈ ℬ₀ ↔
      ∃ a₀ : I.domSet d z.val, a₀.val ∈ D₁ z ∧
        let cls := {a : Fin d | ∃ ha : a ∈ I.domSet d z.val, a ∈ D₁ z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
        B = arcConsistentClosure d I (Function.update D₁ z cls) ∧ ∀ x, (B x).Nonempty)
    (Ω : List (CritWeakening d I w hw_idem))
    (hΩ_cov : ∀ B ∈ ℬ₀, ∃ J ∈ Ω,
      J.toCSP.solutionSet d ∩ {σ | ∀ x, σ x ∈ B (x.cast J.weak.1)} = ∅)
    (hΩ_min : ∀ idx : Fin Ω.length,
      let J := Ω[idx]
      ∃ B ∈ ℬ₀,
        (∀ idx' : Fin Ω.length, idx' ≠ idx →
          ((Ω[idx']).toCSP.solutionSet d ∩
            {σ | ∀ x, σ x ∈ B (x.cast (Ω[idx']).weak.1)}).Nonempty) ∧
        (∀ k : Fin J.toCSP.constraints.length,
          ∃ τ : Fin I.numVars → Fin d, (∀ x, τ x ∈ B x) ∧ SolvesRelaxed J k τ))
    (hΩ_sat : ∀ J ∈ Ω,
      (J.toCSP.solutionSet d ∩ {σ | ∀ x, σ x ∈ D₁ (x.cast J.weak.1)}).Nonempty)
    (hΩ_1b : ∀ J ∈ Ω,
      IsSubdirectSolutionSet d J.toCSP ∧
      IsConnectedLinearType J.toCSP w hw_idem J.wf J.poly) :
    (I.domWNUAlg d w hw_idem hpoly z).IsLinearCong σ := by
  by_contra fail
  obtain ⟨B, hb⟩ := hℬ₀_ne
  obtain ⟨P, hp, _⟩ := hΩ_cov B hb
  obtain ⟨j, hj, _⟩ := List.mem_iff_getElem.mp hp
  let i : Fin Ω.length := ⟨j, hj⟩
  let J := Ω[i]
  have red (C) (hc : C ∈ ℬ₀) := dividing_fibre_descent hw_idem hwf hcc.1 hpoly ht hD₁ z
    hdiv ((hB₀_spec C).mp hc)
  obtain ⟨A, ha, cr, _⟩ := exists_terminal_crucial_member hw_idem hwf hpoly ℬ₀
    (fun C hc => (red C hc).1.1.1) (fun C hc => (red C hc).1.1.2.1) Ω hΩ_cov i (hΩ_min i)
  obtain ⟨a₀, ha₀, eq, _⟩ := (hB₀_spec A).mp ha
  let G := {a : Fin d | ∃ h : a ∈ I.domSet d z.val, a ∈ D₁ z ∧ (a₀, ⟨a, h⟩) ∈ σ}
  have div : (I.domWNUAlg d w hw_idem hpoly z).IsDividingStep σ {a | a.val ∈ D₁ z}
      {a | a.val ∈ G} := by
    refine ⟨hdiv, a₀, ha₀, Set.ext fun a => ?_⟩
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨a.property, h⟩⟩
  have g := div.toGlobalStrongStep
  have step : (I.domWNUAlg d w hw_idem hpoly z).IsTypedStrongStep .pc σ {a | a.val ∈ D₁ z}
      {a | a.val ∈ G} := ⟨g.choose, g.choose_spec.1, g.choose_spec.2.1, g.choose_spec.2.2.1,
        ⟨hdiv.1, fail⟩, div⟩
  have h1 := (red A ha).1.1
  rw [eq] at h1 cr
  obtain ⟨sd, conn⟩ := hΩ_1b J (List.getElem_mem i.isLt)
  refine no_pc_box_linear_weakening hw_idem hwf hcc.1 hpoly J.wf J.oneC J.poly J.weak
    (fun v => hasTaylorTerm_domWNUAlg_of_domEq hw_idem
      ((MultiSortedCSP.isWeakeningOf_spec J.weak).1 v.val) (ht (v.cast J.weak.1)))
    (D_top := Function.update D₁ z G) hD₁ ?_ ?_ (hΩ_sat J (List.getElem_mem i.isLt)) h1 cr sd conn
  · intro x
    by_cases e : x = z
    · subst x
      rw [Function.update_self]
      exact fun _ h => h.choose_spec.1
    rw [Function.update_of_ne e]
  intro x diff
  have e : x = z := Classical.byContradiction fun h => diff (Function.update_of_ne h G D₁).symm
  subst x
  rw [Function.update_self]
  exact ⟨σ, step⟩

/-- Subcase 2 step 3 (core case): given a constraint `I.constraints[j]` that survives up to
permutation in some `(1b)` weakening `Ω[idx]`, build a path from `z` and a bridge from `σ` to
`conAt (I.constraints[j].domRelSet d I) i` via `bot(Ω[idx])`, `exists_bridge_of_subdirect_step`,
and `isCongBridge_of_path_connectedLinearType`. -/
theorem subcase2_bridge_from_core {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hcc : I.IsCycleConsistent d) (hpoly : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).HasTaylorTerm)
    {D₁ : Fin I.numVars → Set (Fin d)} (hD₁ : IsGlobalStrongReduction I w hw_idem hpoly D₁)
    (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (hdiv : (I.domWNUAlg d w hw_idem hpoly z).IsDividingCong σ {a | a.val ∈ D₁ z})
    (ℬ₀ : Finset (Fin I.numVars → Set (Fin d)))
    (hB₀_spec : ∀ B : Fin I.numVars → Set (Fin d), B ∈ ℬ₀ ↔
      ∃ a₀ : I.domSet d z.val, a₀.val ∈ D₁ z ∧
        let cls := {a : Fin d | ∃ ha : a ∈ I.domSet d z.val, a ∈ D₁ z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
        B = arcConsistentClosure d I (Function.update D₁ z cls) ∧ ∀ x, (B x).Nonempty)
    (Ω : List (CritWeakening d I w hw_idem))
    (hΩ_cov : ∀ B ∈ ℬ₀, ∃ J ∈ Ω,
      J.toCSP.solutionSet d ∩ {σ | ∀ x, σ x ∈ B (x.cast J.weak.1)} = ∅)
    (hΩ_min : ∀ idx : Fin Ω.length,
      let J := Ω[idx]
      ∃ B ∈ ℬ₀,
        (∀ idx' : Fin Ω.length, idx' ≠ idx →
          ((Ω[idx']).toCSP.solutionSet d ∩
            {σ | ∀ x, σ x ∈ B (x.cast (Ω[idx']).weak.1)}).Nonempty) ∧
        (∀ k : Fin J.toCSP.constraints.length,
          ∃ τ : Fin I.numVars → Fin d, (∀ x, τ x ∈ B x) ∧ SolvesRelaxed J k τ))
    (hΩ_sat : ∀ J ∈ Ω,
      (J.toCSP.solutionSet d ∩ {σ | ∀ x, σ x ∈ D₁ (x.cast J.weak.1)}).Nonempty)
    (hΩ_1b : ∀ J ∈ Ω,
      IsSubdirectSolutionSet d J.toCSP ∧
      IsConnectedLinearType J.toCSP w hw_idem J.wf J.poly)
    (idx : Fin Ω.length) (j : Fin I.constraints.length)
    (kJ : Fin Ω[idx].toCSP.constraints.length)
    (e : Fin Ω[idx].toCSP.constraints[kJ].scope.length ≃ Fin I.constraints[j].scope.length)
    (hidx : ∀ l, I.constraints[j].scope[(e l).val] = Ω[idx].toCSP.constraints[kJ].scope[l.val])
    (hr : ∀ t : Fin I.constraints[j].scope.length → Fin d,
      t ∈ I.constraints[j].relSet d ↔ t ∘ e ∈ Ω[idx].toCSP.constraints[kJ].relSet d)
    (i : Fin I.constraints[j].scope.length) :
    let c := I.constraints[j]
    let hc := (hwf.2.2 c (List.getElem_mem j.isLt)).1
    (c.scopeAlg d I w hw_idem hpoly hc i).IsLinearCong (conAt (c.domRelSet d I) i) ∧
    ∃ (p : List PathStep)
      (δ : SetRel (I.domSet d z.val × I.domSet d z.val)
                  (I.domSet d c.scope[i.val] × I.domSet d c.scope[i.val])),
      I.IsPath z.val c.scope[i.val] p ∧
      IsCongBridge (I.domWNUAlg d w hw_idem hpoly z)
        (c.scopeAlg d I w hw_idem hpoly hc i) σ (conAt (c.domRelSet d I) i) δ ∧
      ∀ (a : I.domSet d z.val) (b : I.domSet d c.scope[i.val]),
        (a.val, b.val) ∈ pathRel d p → (a, b) ∈ bridgeDiag δ := by
  classical
  obtain ⟨iJ, rfl⟩ := e.surjective i
  let J := Ω[idx]
  let c := I.constraints[j]
  let cJ := J.toCSP.constraints[kJ]
  have hc := (hwf.2.2 c (List.getElem_mem j.isLt)).1
  have hcJ := (J.wf.2.2 cJ (List.getElem_mem kJ.isLt)).1
  have dom := (MultiSortedCSP.isWeakeningOf_spec J.weak).1
  have perm (l : Fin cJ.scope.length) :
      J.toCSP.domSet d cJ.scope[l.val] = I.domSet d c.scope[(e l).val] :=
    (dom _).trans (congrArg (I.domSet d) (hidx l).symm)
  obtain ⟨sd, conn⟩ := hΩ_1b J (List.getElem_mem idx.isLt)
  refine ⟨(copy_coordinate e perm hr hc hcJ hpoly J.poly hw_idem
    (fun _ A R => A.IsLinearCong R) iJ).mp (conn.2.1 kJ iJ), ?_⟩
  have red (B) (hb : B ∈ ℬ₀) := dividing_fibre_descent hw_idem hwf hcc.1 hpoly ht hD₁ z
    hdiv ((hB₀_spec B).mp hb)
  obtain ⟨A, ha, cr, _⟩ := exists_terminal_crucial_member hw_idem hwf hpoly ℬ₀
    (fun B hb => (red B hb).1.1.1) (fun B hb => (red B hb).1.1.2.1) Ω hΩ_cov idx (hΩ_min idx)
  have one := (red A ha).1.1
  obtain ⟨a₀, ha₀, eq, hAne⟩ := (hB₀_spec A).mp ha
  let G : Set (Fin d) := {a | ∃ h : a ∈ I.domSet d z.val, a ∈ D₁ z ∧ (a₀, ⟨a, h⟩) ∈ σ}
  have step : (I.domWNUAlg d w hw_idem hpoly z).IsDividingStep σ
      {a | a.val ∈ D₁ z} {a | a.val ∈ G} :=
    ⟨hdiv, a₀, ha₀, Set.ext fun a => ⟨fun ⟨_, h⟩ => h, fun h => ⟨a.property, h⟩⟩⟩
  obtain ⟨k, l, p, hp, δ, br, diag⟩ := exists_bridge_to_active_root hw_idem hwf hcc.1 hpoly ht
    hD₁ z step J sd conn (hΩ_sat J (List.getElem_mem idx.isLt)) (eq ▸ hAne) (eq ▸ cr)
  let b := J.toCSP.constraints[k]
  have irr := isIrredCong_conAt_of_isCriticalRel_isRectangularAt _ (J.crit k).2
    (conn.1 b (List.getElem_mem k.isLt) l)
  have active := isActiveConnected_of_crucial_box (D := fun x => A (x.cast J.weak.1)) hw_idem
    (fun x => (one.2.1 _).trans (dom x.val).symm.subset) cr
  obtain ⟨q, hq⟩ := active b (List.getElem_mem k.isLt) _ (List.getElem_mem l.isLt)
    cJ (List.getElem_mem kJ.isLt) _ (List.getElem_mem iJ.isLt)
  obtain ⟨ε, br', diag'⟩ := isCongBridge_of_path_connectedLinearType hw_idem J.wf J.oneC J.poly
    (fun n => (J.crit n).2) conn k kJ l iJ q hq
  obtain ⟨r, hr', sub⟩ := (MultiSortedCSP.isWeakeningOf_spec J.weak).2.2.1 hq
  have comp := IsCongBridge.comp_of_isIrredCong irr br br'
  have incl (a : J.toCSP.domSet d z.val) (b' : J.toCSP.domSet d cJ.scope[iJ.val])
      (hab : (a.val, b'.val) ∈ pathRel d (p ++ r)) : (a, b') ∈ bridgeDiag (δ.comp ε) := by
    obtain ⟨v, h₁, h₂⟩ := mem_pathRel_append_iff.mp hab
    have hv : v ∈ J.toCSP.domSet d b.scope[l.val] :=
      (dom _).symm.subset (mem_domSet_of_mem_pathRel hcc.1 hp ((dom _).subset a.property) h₁)
    exact ⟨(⟨v, hv⟩, ⟨v, hv⟩), diag a ⟨v, hv⟩ h₁, diag' ⟨v, hv⟩ b' (sub h₂)⟩
  obtain ⟨ω, hw, hd⟩ := copy_coordinate_bridge (x := z) (y := z.cast J.weak.1.symm) (σ := σ)
    (R := pathRel d (p ++ r)) e perm hr hc hcJ hpoly J.poly hw_idem iJ (dom z.val)
    (fun u v a b' eu ev => by
      have e₁ : (⟨u.val, (dom _).subset u.property⟩ : I.domSet d z.val) = a := Subtype.ext eu
      have e₂ : (⟨v.val, (dom _).subset v.property⟩ : I.domSet d z.val) = b' := Subtype.ext ev
      exact Iff.of_eq (congrArg₂ (fun a b => (a, b) ∈ σ) e₁ e₂)) comp.1 incl
  exact ⟨p ++ r, ω, MultiSortedCSP.isPath_append_iff.mpr
    ⟨_, hp, (hidx iJ).symm ▸ hr'⟩, hw, hd⟩

/-- Subcase 2 step 4 (tree case): given a constraint `M.constraints[kM]` that is a permuted copy
of `I.constraints[j]` lying inside a spliceable covering tree `T₀` of `M`, splice a `D₁`-solution
of `T₀` into a relaxed witness from `hcrM`, telescope inside `T₀` via `exists_single_var_box_step`,
and extract a path and bridge from `σ` to `conAt (I.constraints[j].domRelSet d I) i`. -/
theorem subcase2_bridge_from_tree {d m : ℕ} [NeZero m] {I M T₀ : MultiSortedCSP}
    {SK : Fin M.numVars → Fin I.numVars} {φ₀ : Fin T₀.numVars → Fin I.numVars}
    {u₀ : Fin T₀.numVars} {ιT : Fin T₀.numVars → Fin M.numVars}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).HasTaylorTerm)
    {D₁ : Fin I.numVars → Set (Fin d)} (hD₁ : IsGlobalStrongReduction I w hw_idem hpoly D₁)
    (hrect : ∀ c ∈ I.constraints, ∀ i : Fin c.scope.length, IsRectangularAt (c.domRelSet d I) i)
    (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (hdiv : (I.domWNUAlg d w hw_idem hpoly z).IsDividingCong σ {a | a.val ∈ D₁ z})
    (hlin_σ : (I.domWNUAlg d w hw_idem hpoly z).IsLinearCong σ)
    (hwfM : M.WellFormed d) (hpolyM : M.HasPolymorphism d w)
    (heM : IsExpandedCovering d M I SK) (hsdM : IsSubdirectSolutionSet d M)
    (hcrM : M.IsCrucialFor d w hw_idem hwfM hpolyM
      {τ | (∀ v, τ v ∈ D₁ (SK v)) ∧
        ∃ a₀ : I.domSet d z.val, a₀.val ∈ D₁ z ∧
          ∀ v, SK v = z → ∃ hv : τ v ∈ I.domSet d z.val, (a₀, ⟨τ v, hv⟩) ∈ σ})
    (hwfT₀ : T₀.WellFormed d) (h1T₀ : T₀.Is1Consistent d)
    (hacycT₀ : T₀.incidenceGraph.IsAcyclic) (hconnT₀ : T₀.incidenceGraph.Connected)
    (hcovT₀ : T₀.IsCovering d I φ₀)
    (hSKT : ∀ v, SK (ιT v) = φ₀ v)
    (hextT : ∀ ψ ∈ T₀.solutionSet d, ∃ τ ∈ M.solutionSet d, τ ∘ ιT = ψ)
    (kM : Fin M.constraints.length) (j : Fin I.constraints.length)
    (e : Fin M.constraints[kM].scope.length ≃ Fin I.constraints[j].scope.length)
    (hidx : ∀ l, I.constraints[j].scope[(e l).val] =
      (SK ⟨M.constraints[kM].scope[l.val],
        (hwfM.2.2 _ (List.getElem_mem kM.isLt)).1 _ (List.getElem_mem l.isLt)⟩).val)
    (hr : ∀ t : Fin I.constraints[j].scope.length → Fin d,
      t ∈ I.constraints[j].relSet d ↔ t ∘ e ∈ M.constraints[kM].relSet d)
    (hscopeT : ∀ l : Fin M.constraints[kM].scope.length, ∃ v : Fin T₀.numVars,
      ιT v = ⟨M.constraints[kM].scope[l.val],
        (hwfM.2.2 _ (List.getElem_mem kM.isLt)).1 _ (List.getElem_mem l.isLt)⟩)
    (hsplice : ∀ (ρ : Fin M.numVars → Fin d) (ψ : Fin T₀.numVars → Fin d),
      ψ ∈ T₀.solutionSet d → ψ u₀ = ρ (ιT u₀) →
      (∀ v, ρ v ∈ D₁ (SK v)) → (∀ v, ψ v ∈ D₁ (φ₀ v)) →
      (∀ j' : Fin M.constraints.length, j' ≠ kM →
        let cj := M.constraints[j']
        let hcj := (hwfM.2.2 cj (List.getElem_mem j'.isLt)).1
        (fun i : Fin cj.scope.length =>
          ρ ⟨cj.scope[i.val], hcj _ (List.getElem_mem i.isLt)⟩) ∈ cj.relSet d) →
      (fun v => if h : ∃ w, w ≠ u₀ ∧ ιT w = v then ψ h.choose else ρ v) ∈ M.solutionSet d)
    (i : Fin I.constraints[j].scope.length) :
    let c := I.constraints[j]
    let hc := (hwf.2.2 c (List.getElem_mem j.isLt)).1
    (c.scopeAlg d I w hw_idem hpoly hc i).IsLinearCong (conAt (c.domRelSet d I) i) ∧
    ∃ (p : List PathStep)
      (δ : SetRel (I.domSet d z.val × I.domSet d z.val)
                  (I.domSet d c.scope[i.val] × I.domSet d c.scope[i.val])),
      I.IsPath z.val c.scope[i.val] p ∧
      IsCongBridge (I.domWNUAlg d w hw_idem hpoly z)
        (c.scopeAlg d I w hw_idem hpoly hc i) σ (conAt (c.domRelSet d I) i) δ ∧
      ∀ (a : I.domSet d z.val) (b : I.domSet d c.scope[i.val]),
        (a.val, b.val) ∈ pathRel d p → (a, b) ∈ bridgeDiag δ := by
  obtain ⟨i', rfl⟩ : ∃ i', e i' = i := ⟨e.symm i, e.apply_symm_apply i⟩
  have hrcM := isRectangularAt_of_perm e
    (fun l =>
      (heM.1 ⟨_, (hwfM.2.2 _ (List.getElem_mem kM.isLt)).1 _ (List.getElem_mem l.isLt)⟩).trans
        (congrArg (I.domSet d) (hidx l).symm))
    hr i' (hrect _ (List.getElem_mem j.isLt) (e i'))
  have hirrM := isIrredCong_conAt_of_isCriticalRel_isRectangularAt _ (hcrM.2 kM).2.1 hrcM
  obtain ⟨hR'sub, hR'ss⟩ := cover_enlargement_strict_subalg
    (M.constraints[kM].scopeAlg d M w hw_idem hpolyM
      (hwfM.2.2 _ (List.getElem_mem kM.isLt)).1) i' (hcrM.2 kM).2.1 hrcM
  obtain ⟨ρ, ⟨hρD, a₀, ha₀D, hρσ⟩, hρdom, hρrest, a', ha'R, ha'ω⟩ :=
    (hcrM.2 kM).2.2 _ hR'sub hR'ss
  let B : Set (Fin d) := {a | ∃ ha : a ∈ I.domSet d z.val, a ∈ D₁ z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
  let E_r (v : Fin M.numVars) : Set (Fin d) := if SK v = z then B else D₁ (SK v)
  have hρ_Er (v : Fin M.numVars) : ρ v ∈ E_r v := by
    by_cases hv : SK v = z
    · obtain ⟨h, hσ⟩ := hρσ v hv
      simp only [E_r, hv, ↓reduceIte]
      exact ⟨h, hv ▸ hρD v, hσ⟩
    · simpa only [E_r, hv, ↓reduceIte] using hρD v
  have hEr_unsat : M.solutionSet d ∩ {τ | ∀ v, τ v ∈ E_r v} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun τ ⟨hτ, hτE⟩ =>
      Set.notMem_empty τ (hcrM.1 ▸ ⟨hτ, fun v => by
        by_cases hv : SK v = z
        · exact hv ▸ ((ite_eq_left hv : E_r v = B) ▸ hτE v : τ v ∈ B).choose_spec.1
        · exact (ite_eq_right hv : E_r v = D₁ (SK v)) ▸ hτE v,
        a₀, ha₀D, fun v hv =>
          let hB : τ v ∈ B := (ite_eq_left hv : E_r v = B) ▸ hτE v
          ⟨hB.choose, hB.choose_spec.2⟩⟩)
  have hT₀_wc : HasWeakCovering d T₀ I φ₀ := ⟨hcovT₀.1, fun c₀ hc₀ =>
    let ⟨cI, hcI, hlen, hmap, hrel⟩ := hcovT₀.2 c₀ hc₀
    ⟨cI, hcI, fun l => l.cast hlen.symm, hmap, fun _ ht => (hrel _).mpr ht⟩⟩
  have hcov_self : T₀.IsCovering d T₀ id := ⟨fun _ => rfl, fun c₀ hc₀ =>
    ⟨c₀, hc₀, rfl, fun l => ⟨(hwfT₀.2.2 c₀ hc₀).1 _ (List.getElem_mem l.isLt), rfl⟩,
      fun _ => Iff.rfl⟩⟩
  obtain ⟨hwfT₁, hdomT₁, _, h1T₁, hlocT₁, hacycT₁, hsolT₁, _⟩ :=
    restrictAllDoms_covering_spec hwfT₀ hwfT₀ h1T₀ hcov_self (hT₀_wc.pull_one hwf hwfT₀ hD₁.1)
  obtain ⟨ψ₀, hψ₀, hψ₀_u₀⟩ :=
    (MultiSortedCSP.acyclic_is1Consistent_spec d _ hwfT₁ h1T₁ hlocT₁ (hacycT₁ hacycT₀)).2.1
      u₀ (ρ (ιT u₀)) ((hdomT₁ u₀).symm ▸ (hSKT u₀ ▸ hρD (ιT u₀) : ρ (ιT u₀) ∈ D₁ (φ₀ u₀)))
  obtain ⟨hψ₀_sol, hψ₀_D⟩ := hsolT₁ ψ₀ hψ₀
  let τ₀ (v : Fin M.numVars) : Fin d :=
    if h : ∃ w, w ≠ u₀ ∧ ιT w = v then ψ₀ h.choose else ρ v
  let Vz : Finset (Fin M.numVars) :=
    Finset.univ.filter fun v => (∃ w, w ≠ u₀ ∧ ιT w = v) ∧ SK v = z
  have hE₀_sat : (M.solutionSet d ∩ {τ | ∀ v, τ v ∈ if v ∈ Vz then D₁ z else E_r v}).Nonempty :=
    ⟨τ₀, hsplice ρ ψ₀ hψ₀_sol hψ₀_u₀ hρD hψ₀_D hρrest, fun v => by
      by_cases h : ∃ w, w ≠ u₀ ∧ ιT w = v
      · have hψ : τ₀ v ∈ D₁ (SK v) := by
          have hch : φ₀ h.choose = SK v := (hSKT h.choose).symm.trans (congrArg SK h.choose_spec.2)
          simpa only [τ₀, h, ↓reduceDIte] using hch ▸ hψ₀_D h.choose
        by_cases hv : v ∈ Vz
        · simpa only [hv, ↓reduceIte] using (Finset.mem_filter.mp hv).2.2 ▸ hψ
        · have hne : SK v ≠ z := fun hz => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hz⟩)
          simpa only [hv, E_r, hne, ↓reduceIte] using hψ
      · have hv : v ∉ Vz := fun hv => h (Finset.mem_filter.mp hv).2.1
        simpa only [τ₀, h, hv, ↓reduceDIte, ↓reduceIte] using hρ_Er v⟩
  refine bridge_of_dividing_box_step hw_idem hwf hpoly (fun v => ht (SK v)) (fun v => hD₁.2 (SK v))
    z hdiv hlin_σ hwfM hpolyM heM.1 hsdM kM j e hidx hr i' hirrM ha₀D
    (fun v hv => (Finset.mem_filter.mp hv).2.2) hE₀_sat hEr_unsat hρdom hρ_Er hρrest
    (by
      have hrel : (fun l => (Function.update (fun l : Fin M.constraints[kM].scope.length =>
          (⟨ρ ⟨M.constraints[kM].scope[l.val],
            (hwfM.2.2 _ (List.getElem_mem kM.isLt)).1 _ (List.getElem_mem l.isLt)⟩,
            hρdom _⟩ : M.domSet d M.constraints[kM].scope[l.val])) i' a' l).val) ∈
          M.constraints[kM].relSet d := ha'R
      convert hrel using 1
      funext l
      rcases eq_or_ne l i' with rfl | hl
      · simp only [Function.update_self]
      · simp only [Function.update_of_ne hl]
        rfl)
    ha'ω fun v₀ hv₀ => ?_
  obtain ⟨⟨w₀, _, hw₀⟩, hv₀z⟩ := (Finset.mem_filter.mp hv₀).2
  obtain ⟨vx, hvx⟩ := hscopeT i'
  have hφw₀ : φ₀ w₀ = z := (hSKT w₀).symm.trans (by rw [hw₀, hv₀z])
  have hφvx : φ₀ vx = ⟨I.constraints[j].scope[(e i').val],
      (hwf.2.2 _ (List.getElem_mem j.isLt)).1 _ (List.getElem_mem (e i').isLt)⟩ :=
    (hSKT vx).symm.trans (Fin.ext ((congrArg (fun u => (SK u).val) hvx).trans (hidx i').symm))
  obtain ⟨q, hq, hq_ext⟩ := exists_simple_path_pair_extends_of_acyclic hwfT₀ h1T₀ hacycT₀ hconnT₀
    w₀ vx
  obtain ⟨p, hp, hp_rel⟩ := (MultiSortedCSP.isCovering_spec.{0} hcovT₀).2.1 hq
  rw [hφw₀, hφvx] at hp
  refine ⟨p, hp, fun a b hab => ?_⟩
  have hdom_v₀ : M.domSet d v₀.val = I.domSet d z.val :=
    (heM.1 v₀).trans (congrArg (I.domSet d ∘ Fin.val) hv₀z)
  have haT : a.val ∈ T₀.domSet d w₀.val :=
    ((hcovT₀.1 w₀).trans (congrArg (I.domSet d ∘ Fin.val) hφw₀) |>.trans hdom_v₀.symm).symm ▸
      a.property
  obtain ⟨ψ, hψ, hψw₀, hψvx⟩ := hq_ext a.val b.val haT (hp_rel.subset hab)
  obtain ⟨τ, hτ, hτeq⟩ := hextT ψ hψ
  exact ⟨τ, hτ, ((congrFun hτeq w₀).trans hψw₀).symm ▸ congrArg τ hw₀.symm,
    ((congrFun hτeq vx).trans hψvx).symm ▸ congrArg τ hvx.symm⟩

/-- A dividing variable `z` whose nonempty closed fibres `ℬ₀` are covered by a `D₁`-satisfiable
family `Ω` of critical weakenings must appear in at least one constraint of `I`. -/
theorem isActive_of_dividing_omega {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    (hwf : I.WellFormed d) {D₁ : Fin I.numVars → Set (Fin d)}
    (hD₁ : IsOneConsistentFamily d I D₁)
    (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (hσ_refl : ∀ a, (a, a) ∈ σ)
    (ℬ₀ : Finset (Fin I.numVars → Set (Fin d))) (hℬ₀_ne : ℬ₀.Nonempty)
    (hB₀_spec : ∀ B : Fin I.numVars → Set (Fin d), B ∈ ℬ₀ ↔
      ∃ a₀ : I.domSet d z.val, a₀.val ∈ D₁ z ∧
        let cls := {a : Fin d | ∃ ha : a ∈ I.domSet d z.val, a ∈ D₁ z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
        B = arcConsistentClosure d I (Function.update D₁ z cls) ∧ ∀ x, (B x).Nonempty)
    (Ω : List (CritWeakening d I w hw_idem))
    (hΩ_cov : ∀ B ∈ ℬ₀, ∃ J ∈ Ω,
      J.toCSP.solutionSet d ∩ {σ | ∀ x, σ x ∈ B (x.cast J.weak.1)} = ∅)
    (hΩ_sat : ∀ J ∈ Ω,
      (J.toCSP.solutionSet d ∩ {σ | ∀ x, σ x ∈ D₁ (x.cast J.weak.1)}).Nonempty) :
    ∃ c ∈ I.constraints, z.val ∈ c.scope := by
  by_contra hno
  push Not at hno
  obtain ⟨B, hB⟩ := hℬ₀_ne
  obtain ⟨a₀, ha₀, hBeq, _⟩ := (hB₀_spec B).mp hB
  obtain ⟨J, hJΩ, hJmiss⟩ := hΩ_cov B hB
  obtain ⟨τ, hτJ, hτD⟩ := hΩ_sat J hJΩ
  let cls := {a : Fin d | ∃ ha : a ∈ I.domSet d z.val, a ∈ D₁ z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
  let F := Function.update D₁ z cls
  have hround_D₁ : arcRound d I D₁ = D₁ :=
    (arcRound_eq_self_iff_isOneConsistent hwf
      (isLocallyNonempty_of_isOneConsistentFamily hwf hD₁) hD₁.1 hD₁.2.1).mpr hD₁
  have hF_fix : arcRound d I F = F := funext fun x =>
    Set.Subset.antisymm ((arcRound_subset (I := I) F x).trans Set.inter_subset_left)
      fun a ha => by
      have hdom_a : a ∈ I.domSet d x.val := by
        by_cases hx : x = z
        · subst hx
          exact (by simpa only [F, Function.update_self] using ha : a ∈ cls).choose
        · exact hD₁.2.1 x (by simpa only [F, Function.update_of_ne hx] using ha)
      refine ⟨⟨ha, hdom_a⟩, fun c hc i hi => ?_⟩
      have hxz : x ≠ z := fun h => hno c hc (h ▸ hi ▸ List.getElem_mem i.isLt)
      have haD : a ∈ D₁ x := by simpa only [F, Function.update_of_ne hxz] using ha
      have haR : a ∈ arcRound d I D₁ x := by rwa [hround_D₁]
      obtain ⟨t, ht, hti, htd, hrep⟩ := haR.2 c hc i hi
      refine ⟨t, ht, hti, fun j => ⟨(htd j).1, (htd j).2.choose, ?_⟩, hrep⟩
      have hjz : (⟨c.scope[j.val], (htd j).2.choose⟩ : Fin I.numVars) ≠ z := fun h =>
        hno c hc (congrArg Fin.val h ▸ List.getElem_mem j.isLt)
      simpa only [F, Function.update_of_ne hjz] using (htd j).2.choose_spec
  have hiter : ∀ n, (arcRound d I)^[n] F = F := fun n =>
    Nat.rec rfl (fun _ ih => by rw [Function.iterate_succ_apply', ih, hF_fix]) n
  have hBF : B = F := hBeq.trans (hiter _)
  let zJ : Fin J.toCSP.numVars := z.cast J.weak.1.symm
  let τ' : Fin J.toCSP.numVars → Fin d := Function.update τ zJ a₀.val
  refine Set.notMem_empty τ' (hJmiss ▸ ⟨⟨fun x => ?_, fun c hc => ?_⟩, fun x => ?_⟩)
  · by_cases hx : x = zJ
    · subst hx
      rw [show τ' zJ = a₀.val from Function.update_self ..]
      exact ((J.toCSP.isWeakeningOf_spec J.weak).1 zJ.val).symm.subset a₀.property
    · rw [show τ' x = τ x from Function.update_of_ne hx ..]
      exact hτJ.1 x
  · obtain ⟨c₀, hc₀, idx, hidx, _⟩ := J.weak.2.2 c hc
    obtain ⟨h', ht⟩ := hτJ.2 c hc
    refine ⟨h', ?_⟩
    convert ht using 1
    funext i
    have hne : (⟨c.scope[i.val], h' i⟩ : Fin J.toCSP.numVars) ≠ zJ := fun h => by
      have hzv : c₀.scope[(idx i).val] = z.val := (hidx i).trans (congrArg Fin.val h)
      exact hno c₀ hc₀ (hzv ▸ List.getElem_mem (idx i).isLt)
    exact Function.update_of_ne hne ..
  · rw [hBF]
    by_cases hx : x = zJ
    · subst hx
      have hcast : zJ.cast J.weak.1 = z := Fin.ext rfl
      rw [hcast, show τ' zJ = a₀.val from Function.update_self ..,
        show F z = cls from Function.update_self ..]
      exact ⟨a₀.property, ha₀, hσ_refl a₀⟩
    · have hne : x.cast J.weak.1 ≠ z := fun h =>
        hx (Fin.ext (congrArg (Fin.val : Fin I.numVars → ℕ) h))
      rw [show τ' x = τ x from Function.update_of_ne hx ..,
        show F (x.cast J.weak.1) = D₁ (x.cast J.weak.1) from Function.update_of_ne hne ..]
      exact hτD x

/-- Nonempty-closure branch, subcase 2: every `J ∈ Ω` satisfies `(1b)` and is satisfiable in `D₁`.
Combines `subcase2_isLinearCong_sigma`, `subcase2_exists_crucial_union`,
`subcase2_bridge_from_core`, and `subcase2_bridge_from_tree` via
`isConnectedLinearType_of_bridges_from_var`. -/
theorem zhuk_crucial_case2_subcase2 {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hcc : I.IsCycleConsistent d) (hpoly : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).HasTaylorTerm)
    {D₁ : Fin I.numVars → Set (Fin d)} (hD₁ : IsGlobalStrongReduction I w hw_idem hpoly D₁)
    (hcr : I.IsCrucialFor d w hw_idem hwf hpoly {σ | ∀ x, σ x ∈ D₁ x})
    (hrect : ∀ c ∈ I.constraints, ∀ i : Fin c.scope.length, IsRectangularAt (c.domRelSet d I) i)
    (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (hdiv : (I.domWNUAlg d w hw_idem hpoly z).IsDividingCong σ {a | a.val ∈ D₁ z})
    (ℬ₀ : Finset (Fin I.numVars → Set (Fin d))) (hℬ₀_ne : ℬ₀.Nonempty)
    (hB₀_spec : ∀ B : Fin I.numVars → Set (Fin d), B ∈ ℬ₀ ↔
      ∃ a₀ : I.domSet d z.val, a₀.val ∈ D₁ z ∧
        let cls := {a : Fin d | ∃ ha : a ∈ I.domSet d z.val, a ∈ D₁ z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
        B = arcConsistentClosure d I (Function.update D₁ z cls) ∧ ∀ x, (B x).Nonempty)
    (Ω : List (CritWeakening d I w hw_idem))
    (hΩ_cov : ∀ B ∈ ℬ₀, ∃ J ∈ Ω,
      J.toCSP.solutionSet d ∩ {σ | ∀ x, σ x ∈ B (x.cast J.weak.1)} = ∅)
    (hΩ_min : ∀ idx : Fin Ω.length,
      let J := Ω[idx]
      ∃ B ∈ ℬ₀,
        (∀ idx' : Fin Ω.length, idx' ≠ idx →
          ((Ω[idx']).toCSP.solutionSet d ∩
            {σ | ∀ x, σ x ∈ B (x.cast (Ω[idx']).weak.1)}).Nonempty) ∧
        (∀ k : Fin J.toCSP.constraints.length,
          ∃ τ : Fin I.numVars → Fin d, (∀ x, τ x ∈ B x) ∧ SolvesRelaxed J k τ))
    (hΩ_sat : ∀ J ∈ Ω,
      (J.toCSP.solutionSet d ∩ {σ | ∀ x, σ x ∈ D₁ (x.cast J.weak.1)}).Nonempty)
    (hΩ_1b : ∀ J ∈ Ω,
      IsSubdirectSolutionSet d J.toCSP ∧
      IsConnectedLinearType J.toCSP w hw_idem J.wf J.poly) :
    IsConnectedLinearType I w hw_idem hwf hpoly := by
  have hlin_σ := subcase2_isLinearCong_sigma hw_idem hwf hcc hpoly ht hD₁ z hdiv ℬ₀ hℬ₀_ne
    hB₀_spec Ω hΩ_cov hΩ_min hΩ_sat hΩ_1b
  obtain ⟨T, φ, u₀, M, SK, hwfM, h1M, hpolyM, hTspec, heM, hsdM, hcrM, hMcases⟩ :=
    subcase2_exists_crucial_union hw_idem hwf hcc.1 hpoly hD₁.1 z ℬ₀ hℬ₀_ne hB₀_spec Ω hΩ_cov
      (fun J hJ => (hΩ_1b J hJ).1)
  have hz_act := isActive_of_dividing_omega hwf hD₁.1 z hdiv.1.1.1.refl ℬ₀ hℬ₀_ne hB₀_spec Ω
    hΩ_cov hΩ_sat
  have hpair (j : Fin I.constraints.length) (i : Fin I.constraints[j].scope.length) :
      let c := I.constraints[j]
      let hc := (hwf.2.2 c (List.getElem_mem j.isLt)).1
      (c.scopeAlg d I w hw_idem hpoly hc i).IsLinearCong (conAt (c.domRelSet d I) i) ∧
      ∃ (p : List PathStep)
        (δ : SetRel (I.domSet d z.val × I.domSet d z.val)
                    (I.domSet d c.scope[i.val] × I.domSet d c.scope[i.val])),
        I.IsPath z.val c.scope[i.val] p ∧
        IsCongBridge (I.domWNUAlg d w hw_idem hpoly z)
          (c.scopeAlg d I w hw_idem hpoly hc i) σ (conAt (c.domRelSet d I) i) δ ∧
        ∀ (a : I.domSet d z.val) (b : I.domSet d c.scope[i.val]),
          (a.val, b.val) ∈ pathRel d p → (a, b) ∈ bridgeDiag δ := by
    obtain ⟨_, hcrit, hdrop⟩ := hcr.2 j
    obtain ⟨hRs_sub, hRs_ssub, _⟩ := hcrit.2.1.uniqueCover_spec
    obtain ⟨s, hs, hds, hrest, hsRs⟩ := hdrop _ hRs_sub hRs_ssub
    have hs_cov : s ∈ I.allCoversSolutionSet d w hw_idem hwf hpoly := ⟨hds, fun j' => by
      by_cases hjj : j' = j
      · subst j'
        exact hsRs
      · exact fun _ hR' => hR'.2.subset (hrest j' hjj)⟩
    have hs_missM : s ∘ SK ∉ M.solutionSet d := fun hsol =>
      Set.notMem_empty (s ∘ SK) (hcrM.1 ▸ ⟨hsol, fun v => hs (SK v),
        ⟨s z, hds z⟩, hs z, fun v hv => ⟨hv ▸ hds z, by
          have heq : (⟨s z, hds z⟩ : I.domSet d z.val) = ⟨s (SK v), hv ▸ hds z⟩ :=
            Subtype.ext (congrArg s hv.symm)
          exact heq ▸ hdiv.1.1.1.refl _⟩⟩)
    obtain ⟨c', hc', b, hb, hsc', e, hidx, hr, hnot⟩ :=
      exists_original_of_allCovers_violated hcr heM hpolyM h1M hs_cov hs_missM
    obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hb
    have hjj : (⟨j', hj'⟩ : Fin I.constraints.length) = j := by
      by_contra hne
      have heq : (fun l => s (SK ⟨c'.scope[l.val], hsc' l⟩)) =
          (fun l => s ⟨I.constraints[j'].scope[l.val],
            (hwf.2.2 _ (List.getElem_mem hj')).1 _ (List.getElem_mem l.isLt)⟩) ∘ e :=
        funext fun l => congrArg s (Fin.ext (hidx l).symm)
      exact hnot (heq.symm ▸ (hr _).mp (hrest ⟨j', hj'⟩ hne))
    cases hjj
    obtain ⟨kM, hkM, rfl⟩ := List.mem_iff_getElem.mp hc'
    rcases hMcases ⟨kM, hkM⟩ with ⟨idx, cJ, hcJ, g, hg_sc, hg_rel⟩ |
      ⟨x₀, ιT, hinjT, hSKT, hextT, hscopeT, hsplice⟩
    · have hs_missJ : s ∘ Fin.cast Ω[idx].weak.1 ∉ Ω[idx].toCSP.solutionSet d := fun hsol => by
        obtain ⟨h', ht⟩ := hsol.2 cJ hcJ
        have hsat := hg_rel _ ht
        have heq : (fun l => s (SK ⟨M.constraints[kM].scope[l.val], hsc' l⟩)) =
            (fun l => (s ∘ Fin.cast Ω[idx].weak.1) ⟨cJ.scope[l.val], h' l⟩) ∘ g :=
          funext fun l => congrArg s (Fin.ext (hg_sc l))
        exact hnot (heq ▸ hsat)
      have heJ : IsExpandedCovering d Ω[idx].toCSP I (Fin.cast Ω[idx].weak.1) :=
        IsExpandedCovering.of_isWeakeningOf Ω[idx].wf Ω[idx].weak fun c hc => by
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
          exact (Ω[idx].crit ⟨k, hk⟩).1
      obtain ⟨cJ', hcJ', b', hb', hscJ', eJ, hidxJ, hrJ, hnotJ⟩ :=
        exists_original_of_allCovers_violated hcr heJ Ω[idx].poly Ω[idx].oneC hs_cov hs_missJ
      obtain ⟨j₂, hj₂, rfl⟩ := List.mem_iff_getElem.mp hb'
      have hjj₂ : (⟨j₂, hj₂⟩ : Fin I.constraints.length) = ⟨j', hj'⟩ := by
        by_contra hne
        have heq : (fun l => s ((Fin.cast Ω[idx].weak.1) ⟨cJ'.scope[l.val], hscJ' l⟩)) =
            (fun l => s ⟨I.constraints[j₂].scope[l.val],
              (hwf.2.2 _ (List.getElem_mem hj₂)).1 _ (List.getElem_mem l.isLt)⟩) ∘ eJ :=
          funext fun l => congrArg s (Fin.ext (hidxJ l).symm)
        exact hnotJ (heq.symm ▸ (hrJ _).mp (hrest ⟨j₂, hj₂⟩ hne))
      cases hjj₂
      obtain ⟨kJ, hkJ, rfl⟩ := List.mem_iff_getElem.mp hcJ'
      exact subcase2_bridge_from_core hw_idem hwf hcc hpoly ht hD₁ z hdiv
        ℬ₀ hB₀_spec Ω hΩ_cov hΩ_min hΩ_sat hΩ_1b idx ⟨j', hj'⟩ ⟨kJ, hkJ⟩ eJ hidxJ hrJ i
    · obtain ⟨hwfT₀, h1T₀, _, hacycT₀, hconnT₀, hcovT₀, _⟩ := hTspec x₀
      exact subcase2_bridge_from_tree hw_idem hwf hpoly ht hD₁ hrect z hdiv hlin_σ hwfM hpolyM
        heM hsdM hcrM hwfT₀ h1T₀ hacycT₀ hconnT₀ hcovT₀ hSKT hextT ⟨kM, hkM⟩
        ⟨j', hj'⟩ e hidx hr hscopeT hsplice i
  exact isConnectedLinearType_of_bridges_from_var hw_idem hwf hcc hpoly hrect z hdiv.1
    (fun j i => (hpair j i).1) (fun j i => (hpair j i).2)

/-- Inductive step for `ZhukStrongCrucialAt d m K` from the strictly smaller joint IH. -/
theorem zhuk_crucial_step (d m K : ℕ) [NeZero m]
    (ih : ∀ K' < K, ZhukStrongCrucialAt d m K' ∧ ZhukStrongStepSoundnessAt d m K') :
    ZhukStrongCrucialAt d m K := by
  classical
  intro I w hi wf cc irr hp spec D bound red cr
  have sub : IsSubalgFamily I w hi hp D :=
    fun x => ⟨red.1.1 x, red.1.2.1 x, (red.2 x).isSubalg_right⟩
  let B (x : Fin I.numVars) := {a : I.domSet d x.val | a.val ∈ D x}
  let A (x) := (red.2 x).isSubalg_right.subtypeAlg
  by_cases cut : ∃ x, ∃ C : Set (B x), C.Nonempty ∧ C ≠ Set.univ ∧
      ((A x).IsBinAbsorbing C ∨ (A x).IsCentralSubalg C)
  · obtain ⟨x, C, ne, proper, kind⟩ := cut
    let F : B x → Fin d := fun a => a.val.val
    have eq : {a : B x | a.val.val ∈ F '' C} = C :=
      Set.preimage_image_eq C (show Function.Injective F from
        fun _ _ e => Subtype.ext (Subtype.ext e))
    have lt : F '' C ⊂ D x := ⟨fun _ ⟨a, _, e⟩ => e ▸ a.property, fun h =>
      proper (Set.eq_univ_of_forall fun a => eq.subset (h a.property))⟩
    exact zhuk_crucial_case1_ba_or_central ih hi wf cc irr hp spec sub bound red cr x
      (ne.image F) lt (eq.symm ▸ kind)
  have free (x) : (A x).IsSFree := fun C ne proper h => cut ⟨x, C, ne, proper, .inl h.1⟩
  have big : ∃ z, (B z).Nontrivial := by
    by_contra hn
    refine zhukStrongCrucial_of_subsingleton hi wf hp red.1 (fun z a ha b hb => ?_) cr
    exact by_contra fun h => hn ⟨z, ⟨a, red.1.2.1 z ha⟩, ha, ⟨b, red.1.2.1 z hb⟩, hb,
      fun e => h (congrArg Subtype.val e)⟩
  obtain ⟨z, hz⟩ := big
  have ht (x) := (spec x).hasTaylorTerm
  obtain ⟨_, C, ne, lt, kind⟩ := exists_globalStrongStep_of_two_le_card (ht z) (red.2 z)
    (Set.one_lt_ncard_iff_nontrivial.mpr hz)
  have noCut : ¬ ((A z).IsBinAbsorbing (Subtype.val ⁻¹' C) ∨
      (A z).IsCentralSubalg (Subtype.val ⁻¹' C)) := fun h => cut ⟨z, _,
    ⟨⟨ne.choose, lt.subset ne.choose_spec⟩, ne.choose_spec⟩, fun e => lt.2 fun a ha =>
      Set.eq_univ_iff_forall.mp e ⟨a, ha⟩, h⟩
  obtain ⟨σ, div, _⟩ := (or_assoc.mpr kind).resolve_left noCut
  have smaller : ∀ j < K, ZhukStrongCrucialAt d m j := fun j hj => (ih j hj).1
  have par := zhuk_crucial_case2_parallelogram smaller hi wf cc irr hp spec bound red free cr z div
  refine ⟨par, ?_⟩
  have self : IsExpandedCovering d I I id :=
    IsExpandedCovering.of_isWeakeningOf wf
      ⟨rfl, rfl, fun c hc => ⟨c, hc, id, fun _ => rfl, fun _ h => h⟩⟩ fun c hc => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
        exact (cr.2 ⟨j, hj⟩).1
  by_cases lin : IsConnectedLinearType I w hi wf hp
  · by_cases sd : IsSubdirectSolutionSet d I
    · exact .inl ⟨sd, lin⟩
    refine .inr ⟨I, id, wf, hp, I, wf, hp, self, cc.1, cr, rfl, rfl, fun _ h => h, cc,
      isLocallyNonempty_of_isOneConsistentFamily wf red.1,
      isActiveLinked_of_crucial_not_subdirect hi cc.1 irr red.1 cr sd, ?_, sd, lin⟩
    intro e
    choose t h using red.1.1
    exact Set.eq_empty_iff_forall_notMem.mp cr.1 t ⟨⟨fun x => red.1.2.1 x (h x), fun c hc =>
      nomatch e ▸ hc⟩, h⟩
  have rect : ∀ c ∈ I.constraints, ∀ i, IsRectangularAt (c.domRelSet d I) i := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    exact isRectangularAt_of_hasParallelogram (par ⟨j, hj⟩)
  let F (a : I.domSet d z.val) := Function.update D z
    {b | ∃ h : b ∈ I.domSet d z.val, b ∈ D z ∧ (a, ⟨b, h⟩) ∈ σ}
  let good (E : Fin I.numVars → Set (Fin d)) := ∃ a : I.domSet d z.val, a.val ∈ D z ∧
    E = arcConsistentClosure d I (F a) ∧ ∀ x, (E x).Nonempty
  let U := (Set.toFinite {E | good E}).toFinset
  have hu (E) : E ∈ U ↔ good E := Set.Finite.mem_toFinset _
  by_cases hn : U.Nonempty
  · have le (E) (he : E ∈ U) (x) : E x ⊆ D x := by
      obtain ⟨a, _, rfl, _⟩ := (hu E).mp he
      apply (arcRound_iter_subset (I := I) (F a) (I.numVars * d + 1) x).trans
      by_cases e : x = z
      · subst x
        simp only [F, Function.update_self]
        exact fun _ h => h.choose_spec.1
      simp only [F, Function.update_of_ne e, Set.Subset.rfl]
    obtain ⟨Ω, cov, priv, cases⟩ := exists_omega_family hi wf cc.1 hp cr U le
    by_cases all : ∀ J ∈ Ω, IsSubdirectSolutionSet d J.toCSP ∧
        IsConnectedLinearType J.toCSP w hi J.wf J.poly
    · rcases cases with ⟨same, ne⟩ | sat
      · obtain ⟨J, hJ⟩ := List.exists_mem_of_ne_nil Ω ne
        have h := (all J hJ).2
        have transport : ∀ (L : MultiSortedCSP), L = I → ∀ wfL hpL,
            IsConnectedLinearType L w hi wfL hpL → IsConnectedLinearType I w hi wf hp := by
          rintro _ rfl _ _ p
          exact p
        exact False.elim (lin (transport J.toCSP (same J hJ) _ _ h))
      exact False.elim (lin (zhuk_crucial_case2_subcase2 hi wf cc hp ht red cr rect z div U hn hu
        Ω cov priv sat all))
    obtain ⟨J, bad⟩ := not_forall.mp all
    obtain ⟨mem, fail⟩ := not_imp.mp bad
    obtain ⟨i, hiΩ, rfl⟩ := List.mem_iff_getElem.mp mem
    exact .inr (zhuk_crucial_case2_subcase1 smaller hi wf cc irr hp spec bound red z div U hu
      Ω cov priv ⟨i, hiΩ⟩ fail)
  refine False.elim (lin (zhuk_crucial_case2_empty_B0 hi wf cc hp ht red cr rect z div ?_))
  intro a ha cls
  by_contra no
  exact hn ⟨_, (hu _).mpr ⟨a, ha, rfl, fun x => Set.ne_empty_iff_nonempty.mp
    fun e => no ⟨x, e⟩⟩⟩

/-- Inductive step for `ZhukStrongStepSoundnessAt d m K` given `ZhukStrongCrucialAt d m K`. -/
theorem zhuk_step_soundness_step (d m K : ℕ) [NeZero m]
    (hcrucK : ZhukStrongCrucialAt d m K) : ZhukStrongStepSoundnessAt d m K := by
  intro I w hw_idem hwf hcc hirr hpoly hspec D₁ D₂ hsub₁ hK hD₁ hD₂_1c hD₂_sub hD₂_kind hD₁_sat
  by_contra hunsat_ne
  obtain ⟨cs, hJwf, hJpoly, hJweak, hJ1c, hJcc_fn, hJloc_fn, hJcr⟩ :=
    I.exists_crucial_weakening w hw_idem hwf hcc.1 hpoly {σ | ∀ x, σ x ∈ D₂ x}
      (Set.not_nonempty_iff_eq_empty.mp hunsat_ne)
  let J : MultiSortedCSP := ⟨I.numVars, I.domains, cs⟩
  have hJlen := (hJloc_fn (isLocallyNonempty_of_solutionSet_nonempty hwf.1.le
    (hD₁_sat.mono Set.inter_subset_left))).2
  have hJirr : J.IsIrreducible d := fun L hLwf hLweak => hirr L hLwf
    ⟨hLweak.1.trans hJweak.1, hLweak.2.1.trans hJweak.2.1, fun c' hc' =>
      let ⟨b, hb, g, hg, hgb⟩ := hLweak.2.2 c' hc'
      let ⟨c₀, hc₀, f, hf, hfc⟩ := hJweak.2.2 b hb
      ⟨c₀, hc₀, f ∘ g, fun i => (hf (g i)).trans (hg i), fun t ht' => hgb _ (hfc t ht')⟩⟩
  have hJ_D₂_gs : ∀ x : Fin J.numVars,
      (J.domWNUAlg d w hw_idem hJpoly x).IsGlobalStrongSubalg Set.univ {a | a.val ∈ D₂ x} := by
    intro x
    by_cases heq : D₂ x = D₁ x
    · exact heq.symm ▸ hD₁.2 x
    · obtain ⟨k, hk, hst⟩ :=
        isTypedStrongStep_of_binAbs_or_central hsub₁ hD₂_sub hD₂_kind heq (hD₂_1c.1 x)
      rcases hk with rfl | rfl
      · exact (hD₁.2 x).trans (.step ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1,
          Or.inl hst.2.2.2.2⟩ (.refl hst.2.1 hst.2.2.2.1))
      · exact (hD₁.2 x).trans (.step ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1,
          Or.inr (Or.inl hst.2.2.2.2)⟩ (.refl hst.2.1 hst.2.2.2.1))
  have hJwc : HasWeakCovering d J I id := ⟨fun _ => rfl, fun c' hc' =>
    let ⟨c₀, hc₀, idx, hidx, hr⟩ := hJweak.2.2 c' hc'
    ⟨c₀, hc₀, idx, fun i => ⟨(hJwf.2.2 c' hc').1 _ (List.getElem_mem i.isLt), (hidx i).symm⟩, hr⟩⟩
  have hJ_D₂ : IsGlobalStrongReduction J w hw_idem hJpoly D₂ :=
    ⟨hJwc.pull_one hwf hJwf hD₂_1c, hJ_D₂_gs⟩
  have hJ_D₁_sat : (J.solutionSet d ∩ {σ | ∀ x, σ x ∈ D₁ x}).Nonempty :=
    let ⟨τ, hτ, hτD₁⟩ := hD₁_sat
    ⟨τ, (MultiSortedCSP.isWeakeningOf_spec hJweak).2.1 τ hτ, hτD₁⟩
  rcases (hcrucK hw_idem hJwf (hJcc_fn hcc) hJirr hJpoly hspec hK hJ_D₂ hJcr).2 with
    ⟨hsdJ, hconnJ⟩ | ⟨J', S, hwfJ', hpolyJ', Υ, hwfΥ, hpolyΥ, hExp, _, hJ'cr,
      hnΥ, hdΥ, hcΥ, hccΥ, hlocΥ, hlinkΥ, hneΥ, _, hconnΥ⟩
  · by_cases hcs : J.constraints.length = 0
    · choose σ hσ using hD₂_1c.1
      refine Set.eq_empty_iff_forall_notMem.mp hJcr.1 σ ⟨⟨fun x => hD₂_1c.2.1 x (hσ x), ?_⟩, hσ⟩
      intro c hc
      exact nomatch List.eq_nil_of_length_eq_zero hcs ▸ hc
    · let k₀ : Fin J.constraints.length := ⟨0, Nat.pos_of_ne_zero hcs⟩
      let i₀ : Fin J.constraints[k₀].scope.length :=
        ⟨0, lt_of_lt_of_le (by omega) (hJlen _ (List.getElem_mem k₀.isLt))⟩
      exact not_crucial_linear_of_subdirect_ba_or_central hw_idem hJwf hJpoly
        (fun x => (hspec x).hasTaylorTerm) hsdJ hsub₁ hD₁.2 hD₂_1c.1 hD₂_sub
        hD₂_kind hJ_D₁_sat hJcr k₀ i₀ (hconnJ.1 _ (List.getElem_mem k₀.isLt) i₀)
        (hconnJ.2.1 k₀ i₀)
  · have htr (x : Fin J'.numVars) (P : ∀ E : Set (Fin d), IdemAlg (wnuSig m) E → Prop)
        (hP : P _ (J.domWNUAlg d w hw_idem hJpoly (S x))) :
        P _ (J'.domWNUAlg d w hw_idem hpolyJ' x) := by
      let alg (E : Set (Fin d)) (h : ∀ u : Fin m → Fin d, (∀ k, u k ∈ E) → w u ∈ E) :=
        wnuAlg m (fun a : Fin m → E => ⟨w (fun k => (a k).val), h _ fun k => (a k).property⟩)
          (fun a => Subtype.ext (hw_idem a.val))
      have go {E F : Set (Fin d)} (e : E = F) (hE : ∀ u, (∀ k, u k ∈ E) → w u ∈ E)
          (hF : ∀ u, (∀ k, u k ∈ F) → w u ∈ F) : P F (alg F hF) → P E (alg E hE) := by
        subst F
        exact id
      exact go (hExp.1 x) (hpolyJ'.1 x.val x.isLt) (hJpoly.1 (S x).val (S x).isLt) hP
    have hsub₁J' : IsSubalgFamily J' w hw_idem hpolyJ' (D₁ ∘ S) := fun x =>
      ⟨(hsub₁ (S x)).1, (hsub₁ (S x)).2.1.trans (hExp.1 x).symm.subset,
        htr x (fun _ A => A.IsSubalg {a | a.val ∈ D₁ (S x)}) (hsub₁ (S x)).2.2⟩
    have hkindJ' := hD₂_kind.elim
      (fun hba => Or.inl fun x => htr x (fun _ A => ∀ h : A.IsSubalg {a | a.val ∈ D₁ (S x)},
        h.subtypeAlg.IsBinAbsorbing {a | a.val.val ∈ D₂ (S x)})
        (fun _ => hba (S x)) (hsub₁J' x).2.2)
      (fun hcent => Or.inr fun x => htr x (fun _ A => ∀ h : A.IsSubalg {a | a.val ∈ D₁ (S x)},
        h.subtypeAlg.IsCentralSubalg {a | a.val.val ∈ D₂ (S x)})
        (fun _ => hcent (S x)) (hsub₁J' x).2.2)
    have hJ'_unsat := not_solvable_of_oneC_step (hwfJ := hwfJ') (hpolyJ := hpolyJ') hw_idem
      (fun x => htr x (fun _ A => A.IsSpecialWNUTerm (wnuTerm m)) (hspec (S x)))
      hsub₁J' (fun x => hD₂_sub (S x)) hkindJ' hJ'cr hwfΥ hpolyΥ hnΥ hdΥ hcΥ
      hccΥ hlinkΥ hneΥ hlocΥ hconnΥ
    obtain ⟨τ, hτ, hτD₁⟩ := hJ_D₁_sat
    exact Set.eq_empty_iff_forall_notMem.mp hJ'_unsat (τ ∘ S)
      ⟨hExp.pull_solution hτ, fun x => hτD₁ (S x)⟩

public section

/-- Main simultaneous strong induction on `totalBoxCard`: at every bound `K`, establishes both
`ZhukStrongCrucialAt d m K` and two-stage `ZhukStrongStepSoundnessAt d m K`. -/
theorem zhuk_strong_induction (d m K : ℕ) [NeZero m] :
    ZhukStrongCrucialAt d m K ∧ ZhukStrongStepSoundnessAt d m K := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    have h1 : ZhukStrongCrucialAt d m K := zhuk_crucial_step d m K ih
    exact ⟨h1, zhuk_step_soundness_step d m K h1⟩

end

end Cslib.Complexity.FinCSP
