/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.NNF.Basic
public import CslibFrontier.Computability.Communication.MultiPartition

/-!
# Disjoint Balanced-Rectangle Partitions for Deterministic Decomposable NNFs

Every deterministic decomposable negation normal form (`d-DNNF`) `C : NNF ι N` over `|ι| ≥ 2`
variables admits a partition of its accepted set `C.toFun ⁻¹' {true}` into `C.size`
**pairwise-disjoint** balanced combinatorial rectangles
(`Cslib.Circuits.NNF.exists_disjoint_balanced_partition`), strengthening the balanced-rectangle
cover theorem `Cslib.Circuits.NNF.exists_isCover` for general DNNFs from a cover to an exact
disjoint partition under `Cslib.Circuits.NNF.IsDeterministic`
[Bova, Capelli, Mengel and Slivovsky][BovaCapelliMengelSlivovsky2016], [Darwiche][Darwiche2001].

For an input `x` accepted at the root (when `|ι| ≤ 3 * |C.vars C.root|`), a canonical descent
follows the heavier child at each unbalanced `∧`-gate (breaking ties to the left) and the uniquely
satisfied child at each unbalanced `∨`-gate, stopping either at a balanced node `v` or at an
unbalanced `∨`-gate `v = l ∨ r` whose satisfied child has scope strictly below `|ι| / 3`. Because
`3 * |C.vars v| > 2 * |ι|` forces at most one of `l, r` to have scope below `|ι| / 3`, all inputs
stopping at `v` share the same small child and form a single balanced rectangle, while determinism
and fixed tie-breaking make the stopping node unique for every accepted input.

## Main results

* `Cslib.Circuits.NNF.exists_disjoint_balanced_partition`: every `d-DNNF` `C` over `|ι| ≥ 2`
  variables admits `R : Fin C.size → Set (ι → Bool)` forming a `MultiPartition.IsCover` of
  `C.toFun ⁻¹' {true}` with `Pairwise (Disjoint on R)`.

## References

* [S. Bova, F. Capelli, S. Mengel, F. Slivovsky, *Knowledge compilation meets communication
  complexity*][BovaCapelliMengelSlivovsky2016]
* [A. Darwiche, *Decomposable negation normal form*][Darwiche2001]
-/

public section

namespace Cslib.Circuits.NNF

open Set Function Cslib.Circuits Cslib.Communication.MultiPartition

variable {ι N : Type*} [DecidableEq ι] [Fintype ι]

private theorem isBalanced_iff_card {X : Finset ι} :
    IsBalanced X ↔ Fintype.card ι ≤ 3 * X.card ∧ 3 * X.card ≤ 2 * Fintype.card ι := by
  have := X.card_le_univ
  simp only [IsBalanced, Finset.card_compl]
  omega

private theorem two_mul_lt_three_mul_of_not_isBalanced {X : Finset ι}
    (hlarge : Fintype.card ι ≤ 3 * X.card) (hnb : ¬ IsBalanced X) :
    2 * Fintype.card ι < 3 * X.card := by
  by_contra h
  exact hnb (isBalanced_iff_card.mpr ⟨hlarge, by omega⟩)

/-- Stopping conditions for the canonical deterministic heavy-child descent at a node `v`. -/
private inductive DetTerm (C : NNF ι N) (x : ι → Bool) (v : N) : Prop
  | balanced : C.eval x v = true → IsBalanced (C.vars v) → DetTerm C x v
  | smallOrLeft {l r : N} :
      ¬ IsBalanced (C.vars v) → C.gate v = .or l r → C.eval x l = true →
      3 * (C.vars l).card < Fintype.card ι → DetTerm C x v
  | smallOrRight {l r : N} :
      ¬ IsBalanced (C.vars v) → C.gate v = .or l r → C.eval x l = false → C.eval x r = true →
      3 * (C.vars r).card < Fintype.card ι → DetTerm C x v

/-- Deterministic heavy-child descent relation in a `d-DNNF`: `DetPath C x u v` holds when the
unique deterministic descent from `u` on input `x` terminates at `v`. -/
private inductive DetPath (C : NNF ι N) (x : ι → Bool) : N → N → Prop
  | stop {u : N} : DetTerm C x u → DetPath C x u u
  | stepAndLeft {u l r v : N} :
      ¬ IsBalanced (C.vars u) → C.gate u = .and l r → (C.vars r).card ≤ (C.vars l).card →
      C.eval x r = true → DetPath C x l v → DetPath C x u v
  | stepAndRight {u l r v : N} :
      ¬ IsBalanced (C.vars u) → C.gate u = .and l r → (C.vars l).card < (C.vars r).card →
      C.eval x l = true → DetPath C x r v → DetPath C x u v
  | stepOrLeft {u l r v : N} :
      ¬ IsBalanced (C.vars u) → C.gate u = .or l r → C.eval x l = true →
      ¬ (3 * (C.vars l).card < Fintype.card ι) → DetPath C x l v → DetPath C x u v
  | stepOrRight {u l r v : N} :
      ¬ IsBalanced (C.vars u) → C.gate u = .or l r → C.eval x l = false → C.eval x r = true →
      ¬ (3 * (C.vars r).card < Fintype.card ι) → DetPath C x r v → DetPath C x u v

private theorem detTerm_eval {C : NNF ι N} {x : ι → Bool} {v : N}
    (ht : DetTerm C x v) : C.eval x v = true := by
  cases ht with
  | balanced h _ => exact h
  | smallOrLeft _ hg hl _ => simp [NNF.eval_or hg, hl]
  | smallOrRight _ hg _ hr _ => simp [NNF.eval_or hg, hr]

private theorem detPath_eval_start {C : NNF ι N} {x : ι → Bool} {u v : N}
    (hp : DetPath C x u v) : C.eval x u = true := by
  induction hp with
  | stop ht => exact detTerm_eval ht
  | stepAndLeft _ hg _ hr _ ih => simp [NNF.eval_and hg, ih, hr]
  | stepAndRight _ hg _ hl _ ih => simp [NNF.eval_and hg, hl, ih]
  | stepOrLeft _ hg hl _ _ _ => simp [NNF.eval_or hg, hl]
  | stepOrRight _ hg _ hr _ _ _ => simp [NNF.eval_or hg, hr]

private theorem detPath_target_term {C : NNF ι N} {x : ι → Bool} {u v : N}
    (hp : DetPath C x u v) : DetTerm C x v := by
  induction hp with
  | stop ht => exact ht
  | stepAndLeft _ _ _ _ _ ih | stepAndRight _ _ _ _ _ ih
  | stepOrLeft _ _ _ _ _ ih | stepOrRight _ _ _ _ _ _ ih => exact ih

private theorem detPath_vars_subset {C : NNF ι N} {x : ι → Bool} {u v : N}
    (hp : DetPath C x u v) : C.vars v ⊆ C.vars u := by
  induction hp with
  | stop _ => exact Subset.rfl
  | stepAndLeft _ hg _ _ _ ih => exact ih.trans (NNF.vars_and hg ▸ Finset.subset_union_left)
  | stepAndRight _ hg _ _ _ ih => exact ih.trans (NNF.vars_and hg ▸ Finset.subset_union_right)
  | stepOrLeft _ hg _ _ _ ih => exact ih.trans (NNF.vars_or hg ▸ Finset.subset_union_left)
  | stepOrRight _ hg _ _ _ _ ih => exact ih.trans (NNF.vars_or hg ▸ Finset.subset_union_right)

private theorem heavy_and_child_large {C : NNF ι N} {u l r c : N}
    (hlarge : Fintype.card ι ≤ 3 * (C.vars u).card) (hnb : ¬ IsBalanced (C.vars u))
    (hg : C.gate u = .and l r) (hheavy : (C.vars l).card + (C.vars r).card ≤ 2 * (C.vars c).card) :
    Fintype.card ι ≤ 3 * (C.vars c).card := by
  have hcard : (C.vars u).card ≤ (C.vars l).card + (C.vars r).card :=
    NNF.vars_and hg ▸ Finset.card_union_le _ _
  have hbig := two_mul_lt_three_mul_of_not_isBalanced hlarge hnb
  omega

private theorem detPath_target_large {C : NNF ι N} {x : ι → Bool} {u v : N}
    (hp : DetPath C x u v) (hlarge : Fintype.card ι ≤ 3 * (C.vars u).card) :
    Fintype.card ι ≤ 3 * (C.vars v).card := by
  induction hp with
  | stop _ => exact hlarge
  | stepAndLeft hnb hg hcmp _ _ ih => exact ih (heavy_and_child_large hlarge hnb hg (by omega))
  | stepAndRight hnb hg hcmp _ _ ih => exact ih (heavy_and_child_large hlarge hnb hg (by omega))
  | stepOrLeft _ _ _ hns _ ih | stepOrRight _ _ _ _ hns _ ih => exact ih (by omega)

private theorem detPath_eq_of_detTerm {C : NNF ι N} {x : ι → Bool} {u v : N}
    (ht : DetTerm C x u) (hp : DetPath C x u v) : v = u := by
  cases hp with
  | stop => rfl
  | stepAndLeft hnb hg | stepAndRight hnb hg =>
    cases ht with
    | balanced _ hb => exact absurd hb hnb
    | smallOrLeft _ hg' | smallOrRight _ hg' => cases hg.symm.trans hg'
  | stepOrLeft hnb hg hl hns =>
    cases ht with
    | balanced _ hb => exact absurd hb hnb
    | smallOrLeft _ hg' _ hs =>
      cases hg.symm.trans hg'
      exact absurd hs hns
    | smallOrRight _ hg' hl' =>
      cases hg.symm.trans hg'
      simp [hl] at hl'
  | stepOrRight hnb hg hl _ hns =>
    cases ht with
    | balanced _ hb => exact absurd hb hnb
    | smallOrLeft _ hg' hl' =>
      cases hg.symm.trans hg'
      simp [hl] at hl'
    | smallOrRight _ hg' _ _ hs =>
      cases hg.symm.trans hg'
      exact absurd hs hns

private theorem detPath_unique {C : NNF ι N} {x : ι → Bool} {u v₁ v₂ : N}
    (h1 : DetPath C x u v₁) (h2 : DetPath C x u v₂) : v₁ = v₂ := by
  induction h1 generalizing v₂ with
  | stop ht => exact (detPath_eq_of_detTerm ht h2).symm
  | stepAndLeft hnb hg hcmp hr hsub ih =>
    cases h2 with
    | stop ht => exact detPath_eq_of_detTerm ht (.stepAndLeft hnb hg hcmp hr hsub)
    | stepOrLeft _ hg' | stepOrRight _ hg' => cases hg.symm.trans hg'
    | stepAndLeft _ hg' _ _ hp' =>
      cases hg.symm.trans hg'
      exact ih hp'
    | stepAndRight _ hg' hlt =>
      cases hg.symm.trans hg'
      omega
  | stepAndRight hnb hg hcmp hl hsub ih =>
    cases h2 with
    | stop ht => exact detPath_eq_of_detTerm ht (.stepAndRight hnb hg hcmp hl hsub)
    | stepOrLeft _ hg' | stepOrRight _ hg' => cases hg.symm.trans hg'
    | stepAndLeft _ hg' hle =>
      cases hg.symm.trans hg'
      omega
    | stepAndRight _ hg' _ _ hp' =>
      cases hg.symm.trans hg'
      exact ih hp'
  | stepOrLeft hnb hg hl hns hsub ih =>
    cases h2 with
    | stop ht => exact detPath_eq_of_detTerm ht (.stepOrLeft hnb hg hl hns hsub)
    | stepAndLeft _ hg' | stepAndRight _ hg' => cases hg.symm.trans hg'
    | stepOrLeft _ hg' _ _ hp' =>
      cases hg.symm.trans hg'
      exact ih hp'
    | stepOrRight _ hg' hl' =>
      cases hg.symm.trans hg'
      simp [hl] at hl'
  | stepOrRight hnb hg hl hr hns hsub ih =>
    cases h2 with
    | stop ht => exact detPath_eq_of_detTerm ht (.stepOrRight hnb hg hl hr hns hsub)
    | stepAndLeft _ hg' | stepAndRight _ hg' => cases hg.symm.trans hg'
    | stepOrLeft _ hg' hl' =>
      cases hg.symm.trans hg'
      simp [hl] at hl'
    | stepOrRight _ hg' _ _ _ hp' =>
      cases hg.symm.trans hg'
      exact ih hp'

private theorem exists_detPath (C : NNF ι N) (hn : 2 ≤ Fintype.card ι) (x : ι → Bool) (u : N)
    (heval : C.eval x u = true) (hlarge : Fintype.card ι ≤ 3 * (C.vars u).card) :
    ∃ v, DetPath C x u v := by
  induction u using NNF.induction_on with
  | h u ih =>
    by_cases hb : IsBalanced (C.vars u)
    · exact ⟨u, .stop (.balanced heval hb)⟩
    have hbig := two_mul_lt_three_mul_of_not_isBalanced hlarge hb
    cases hg : C.gate u with
    | lit _ _ | const _ =>
      have := C.card_vars_le_one_of_not_gate (v := u) (by simp [hg])
      omega
    | and l r =>
      have hlt := C.and_lt u l r hg
      have hev := NNF.eval_and hg ▸ heval
      rw [Bool.and_eq_true] at hev
      have hcard : (C.vars u).card ≤ (C.vars l).card + (C.vars r).card :=
        NNF.vars_and hg ▸ Finset.card_union_le _ _
      by_cases hcmp : (C.vars r).card ≤ (C.vars l).card
      · obtain ⟨v, hv⟩ := ih l hlt.1 hev.1 (by omega)
        exact ⟨v, .stepAndLeft hb hg hcmp hev.2 hv⟩
      · have hlt_r : (C.vars l).card < (C.vars r).card := Nat.lt_of_not_le hcmp
        obtain ⟨v, hv⟩ := ih r hlt.2 hev.2 (by omega)
        exact ⟨v, .stepAndRight hb hg hlt_r hev.1 hv⟩
    | or l r =>
      have hlt := C.or_lt u l r hg
      have hev := NNF.eval_or hg ▸ heval
      rw [Bool.or_eq_true] at hev
      cases hl : C.eval x l with
      | true =>
        by_cases hs : 3 * (C.vars l).card < Fintype.card ι
        · exact ⟨u, .stop (.smallOrLeft hb hg hl hs)⟩
        · obtain ⟨v, hv⟩ := ih l hlt.1 hl (by omega)
          exact ⟨v, .stepOrLeft hb hg hl hs hv⟩
      | false =>
        have hr : C.eval x r = true := by simpa [hl] using hev
        by_cases hs : 3 * (C.vars r).card < Fintype.card ι
        · exact ⟨u, .stop (.smallOrRight hb hg hl hr hs)⟩
        · obtain ⟨v, hv⟩ := ih r hlt.2 hr (by omega)
          exact ⟨v, .stepOrRight hb hg hl hr hs hv⟩

private theorem detPath_piecewise {C : NNF ι N} (hdec : C.IsDecomposable) (hdet : C.IsDeterministic)
    {y z : ι → Bool} {u v : N} (hy : DetPath C y u v)
    (hout : ∀ i ∉ C.vars v, z i = y i) (htail : DetPath C z v v) :
    DetPath C z u v := by
  induction hy with
  | stop _ => exact htail
  | @stepAndLeft u l r v hnb hg hcmp hyr hsub ih =>
    have hvars_sub := detPath_vars_subset hsub
    have hdisj : Disjoint (C.vars l) (C.vars r) := hdec u l r hg
    have hzr : C.eval z r = C.eval y r := C.eval_congr r fun i hir =>
      hout i fun hiv => Finset.disjoint_left.mp hdisj (hvars_sub hiv) hir
    exact .stepAndLeft hnb hg hcmp (hzr.trans hyr) (ih hout htail)
  | @stepAndRight u l r v hnb hg hcmp hyl hsub ih =>
    have hvars_sub := detPath_vars_subset hsub
    have hdisj : Disjoint (C.vars l) (C.vars r) := hdec u l r hg
    have hzl : C.eval z l = C.eval y l := C.eval_congr l fun i hil =>
      hout i fun hiv => Finset.disjoint_left.mp hdisj hil (hvars_sub hiv)
    exact .stepAndRight hnb hg hcmp (hzl.trans hyl) (ih hout htail)
  | @stepOrLeft u l r v hnb hg _ hns _ ih =>
    have hz_sub := ih hout htail
    exact .stepOrLeft hnb hg (detPath_eval_start hz_sub) hns hz_sub
  | @stepOrRight u l r v hnb hg _ _ hns _ ih =>
    have hz_sub := ih hout htail
    have hzr : C.eval z r = true := detPath_eval_start hz_sub
    have hzl : C.eval z l = false := by
      cases hl : C.eval z l with
      | false => rfl
      | true => exact absurd ⟨hl, hzr⟩ (hdet u l r hg z)
    exact .stepOrRight hnb hg hzl hzr hns hz_sub

/-- Balanced-rectangle closure for the fiber of inputs stopping at an unbalanced `∨`-gate `v` via
a unique small child `c` (`3 * |C.vars c| < |ι|`). -/
private theorem isBalancedRectangle_smallOr_fiber {C : NNF ι N} (hdec : C.IsDecomposable)
    (hdet : C.IsDeterministic) (hn : 2 ≤ Fintype.card ι) {v c : N}
    (hv_big : 2 * Fintype.card ι < 3 * (C.vars v).card) (hcv : C.vars c ⊆ C.vars v)
    (hsc : 3 * (C.vars c).card < Fintype.card ι)
    (heval : ∀ x, DetPath C x C.root v → C.eval x c = true)
    (hterm : ∀ z, C.eval z c = true → DetPath C z v v) :
    IsBalancedRectangle {x | DetPath C x C.root v} := by
  obtain ⟨X, hcX, hXv, hXb⟩ := exists_isBalanced hn hcv (by omega) (by omega)
  refine isBalancedRectangle_of_piecewise_mem hXb fun x hx y hy => ?_
  have hzc : C.eval (X.piecewise x y) c = true := by
    rw [C.eval_congr c fun i hi => Finset.piecewise_eq_of_mem _ _ _ (hcX hi)]
    exact heval x hx
  exact detPath_piecewise hdec hdet hy
    (fun i hi => Finset.piecewise_eq_of_notMem _ _ _ fun hiX => hi (hXv hiX)) (hterm _ hzc)

/-- Every stopping-node fiber `{x | DetPath C x C.root v}` is a balanced rectangle when the root
scope has `|ι| ≤ 3 * |C.vars C.root|`. -/
private theorem isBalancedRectangle_detPath_fiber {C : NNF ι N} (hdec : C.IsDecomposable)
    (hdet : C.IsDeterministic) (hn : 2 ≤ Fintype.card ι)
    (hroot_ge : Fintype.card ι ≤ 3 * (C.vars C.root).card) (v : N) :
    IsBalancedRectangle {x | DetPath C x C.root v} := by
  by_cases hne : ({x | DetPath C x C.root v} : Set (ι → Bool)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hv_large := detPath_target_large hx₀ hroot_ge
    by_cases hbv : IsBalanced (C.vars v)
    · refine isBalancedRectangle_of_piecewise_mem hbv fun x hx y hy => ?_
      have hxv : C.eval x v = true := by
        cases detPath_target_term hx with
        | balanced h _ => exact h
        | smallOrLeft hnb | smallOrRight hnb => exact absurd hbv hnb
      have hzv : C.eval ((C.vars v).piecewise x y) v = true := by
        rw [C.eval_congr v fun i hi => Finset.piecewise_eq_of_mem _ _ _ hi]
        exact hxv
      exact detPath_piecewise hdec hdet hy
        (fun i hi => Finset.piecewise_eq_of_notMem _ _ _ hi) (.stop (.balanced hzv hbv))
    · have hv_big := two_mul_lt_three_mul_of_not_isBalanced hv_large hbv
      cases detPath_target_term hx₀ with
      | balanced _ hb => exact absurd hb hbv
      | @smallOrLeft l r _ hg _ hsl =>
        have hcard : (C.vars v).card ≤ (C.vars l).card + (C.vars r).card :=
          NNF.vars_or hg ▸ Finset.card_union_le _ _
        refine isBalancedRectangle_smallOr_fiber hdec hdet hn hv_big
          (NNF.vars_or hg ▸ Finset.subset_union_left) hsl (fun x hx => ?_)
          fun z hzl => .stop (.smallOrLeft hbv hg hzl hsl)
        cases detPath_target_term hx with
        | balanced _ hb => exact absurd hb hbv
        | smallOrLeft _ hg' hl' _ =>
          cases hg.symm.trans hg'
          exact hl'
        | smallOrRight _ hg' _ _ hsr =>
          cases hg.symm.trans hg'
          omega
      | @smallOrRight l r _ hg _ _ hsr =>
        have hcard : (C.vars v).card ≤ (C.vars l).card + (C.vars r).card :=
          NNF.vars_or hg ▸ Finset.card_union_le _ _
        refine isBalancedRectangle_smallOr_fiber hdec hdet hn hv_big
          (NNF.vars_or hg ▸ Finset.subset_union_right) hsr (fun x hx => ?_) fun z hzr => ?_
        · cases detPath_target_term hx with
          | balanced _ hb => exact absurd hb hbv
          | smallOrLeft _ hg' _ hsl =>
            cases hg.symm.trans hg'
            omega
          | smallOrRight _ hg' _ hr' _ =>
            cases hg.symm.trans hg'
            exact hr'
        · have hzl : C.eval z l = false := Bool.eq_false_iff.mpr fun hl =>
            hdet v l r hg z ⟨hl, hzr⟩
          exact .stop (.smallOrRight hbv hg hzl hzr hsr)
  · obtain ⟨X₀, -, -, hX₀⟩ := exists_isBalanced hn (Finset.empty_subset Finset.univ)
      (by simp) (by simp only [Finset.card_univ]; omega)
    rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isBalancedRectangle_empty hX₀

/-- **Disjoint balanced-rectangle partition for `d-DNNF`s.** Every deterministic decomposable NNF
(`d-DNNF`) `C : NNF ι N` with literal and constant leaves and node-count size `C.size` over
`|ι| ≥ 2` variables partitions its accepted inputs `C.toFun ⁻¹' {true}` into `C.size`
pairwise-disjoint balanced combinatorial rectangles (`IsCover` together with
`Pairwise (Disjoint on R)`)
[Bova, Capelli, Mengel and Slivovsky][BovaCapelliMengelSlivovsky2016], [Darwiche][Darwiche2001]. -/
theorem exists_disjoint_balanced_partition [Fintype N] {C : NNF ι N}
    (hdec : C.IsDecomposable) (hdet : C.IsDeterministic) (hn : 2 ≤ Fintype.card ι) :
    ∃ R : Fin C.size → Set (ι → Bool),
      IsCover (C.toFun ⁻¹' {true}) R ∧ Pairwise (Disjoint on R) := by
  classical
  let eN : N ≃ Fin C.size := Fintype.equivFin N
  by_cases hroot : 3 * (C.vars C.root).card < Fintype.card ι
  · obtain ⟨X, hX, -, hXb⟩ := exists_isBalanced hn (Finset.subset_univ (C.vars C.root))
      (by omega) (by simp only [Finset.card_univ]; omega)
    refine ⟨fun i => if eN.symm i = C.root then C.toFun ⁻¹' {true} else ∅,
      ⟨fun i => ?_, ?_⟩, fun i j hij => ?_⟩
    · dsimp only
      split_ifs
      · refine isBalancedRectangle_of_piecewise_mem hXb fun x hx _ _ => ?_
        simp only [mem_preimage, mem_singleton_iff, NNF.toFun] at hx ⊢
        rwa [C.eval_congr C.root fun k hk => Finset.piecewise_eq_of_mem _ _ _ (hX hk)]
      · exact isBalancedRectangle_empty hXb
    · refine subset_antisymm (iUnion_subset fun _ => by split_ifs <;> simp) fun x hx =>
        mem_iUnion.mpr ⟨eN C.root, by simpa [eN.symm_apply_apply] using hx⟩
    · dsimp only [onFun]
      split_ifs with hi hj
      · exact absurd (eN.symm.injective (hi.trans hj.symm)) hij
      · exact disjoint_bot_right
      · exact disjoint_bot_left
      · exact disjoint_bot_left
  · have hroot_ge := Nat.le_of_not_lt hroot
    refine ⟨fun i => {x | DetPath C x C.root (eN.symm i)},
      ⟨fun i => isBalancedRectangle_detPath_fiber hdec hdet hn hroot_ge (eN.symm i),
        subset_antisymm (iUnion_subset fun _ _ hx => detPath_eval_start hx) fun x hx => ?_⟩,
      fun i j hij => Set.disjoint_left.mpr fun _ h1 h2 =>
        hij (eN.symm.injective (detPath_unique h1 h2))⟩
    obtain ⟨v, hv⟩ := exists_detPath C hn x C.root hx hroot_ge
    exact mem_iUnion.mpr ⟨eN v, by simpa [eN.symm_apply_apply] using hv⟩

end Cslib.Circuits.NNF
