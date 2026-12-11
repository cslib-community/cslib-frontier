/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.GomoryHu.WeightedCut
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Core
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Bounds
import CslibFrontier.Algorithms.WordRAM.ResidualBfs.Semantics
import CslibFrontier.Foundations.Data.Fin.Prefix
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relocatable dense Edmonds–Karp solver, resource bounds, and specification

Defines the relocatable solver subroutine `Cslib.Algorithms.WordRAM.EdmondsKarp.ekProg` together
with its exact-basis realization, `O(n ^ 5)` memory budget (`ekCost`), history admissibility, frame
property, return-value bound, flow-network correctness (`ekProg_flow_spec`), and minimum-cut
correctness (`ekProg_spec`).

## Main definitions

* `Cslib.Algorithms.WordRAM.EdmondsKarp.ekProg`, `ekCost`: the relocatable dense Edmonds–Karp
  subroutine and its `O(n ^ 5)` memory-operation budget.

## Main results

* `Cslib.Algorithms.WordRAM.EdmondsKarp.ekProg_realizes`: compilation to `Basis.exact`.
* `Cslib.Algorithms.WordRAM.EdmondsKarp.memoryCost_ekProg_le`, `validHistory_ekProg`,
  `preservesAt_ekProg`, `ekProg_result_le`: cost, admissibility, frame, and return-value bound.
* `Cslib.Algorithms.WordRAM.EdmondsKarp.ekProg_flow_spec`: flow-network correctness of `ekProg`
  (maximum flow `f` stored at `sb + u * n + v`, minimum `s`–`t` cut `C = f.reachableCut`, and
  return value `N.cutCapacity C`).
* `Cslib.Algorithms.WordRAM.EdmondsKarp.ekProg_spec`: correctness of `ekProg` for minimum `s`–`t`
  cuts (`IsMinCutBetween (cutWeight W)`).
-/

public section

namespace Cslib.Algorithms.WordRAM.EdmondsKarp

open Cslib.Algorithms.Lean.MaxFlow Cslib.Algorithms.Lean.GomoryHu Cslib.WeightedCut
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.EdmondsKarp.Internal
open Cslib.Algorithms.WordRAM.ResidualBfs
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Semantics: the augmenting path, its bottleneck, and the augmentation -/

section Walks

variable {n mb sb B : ℕ} {W : Fin n → Fin n → ℕ} {src snk : Fin n}

/-- The bottleneck walk computes, from `δ`, the minimum of `δ` and the residual capacities along
the path to `cur` built from the parent function. -/
private theorem iterate_bnStep_spec (hB : ∀ u v, W u v ≤ B) {t : Memory.State}
    (hW : MatLoaded n mb W t) (f : (Network.mk W src snk).Flow) (hf : FlowStored sb f t)
    (parOf : Fin n → Fin n)
    (hpar : ∀ x : Fin n, 0 < f.resDist x → f.resDist x < n →
      f.resDist (parOf x) + 1 = f.resDist x ∧ 0 < f.resCap (parOf x) x)
    (hp_mem : ∀ x : Fin n, 0 < f.resDist x → f.resDist x < n →
      t.mem (predAddr ⟨n, mb, sb, B⟩ x.val) = (parOf x).val) :
    ∀ rem (cur : Fin n) (δ : ℕ), rem < n → f.resDist cur = rem →
      let δ' := ((Memory.spec 0).clientResult t
        (iterate bnStep ⟨n, mb, sb, B⟩ rem (cur.val, δ))).2
      δ' ≤ δ ∧ (∀ e ∈ List.consecutivePairs (buildPath parOf rem cur), δ' ≤ f.resCap e.1 e.2) ∧
        (δ' = δ ∨ ∃ e ∈ List.consecutivePairs (buildPath parOf rem cur), δ' = f.resCap e.1 e.2)
  | 0, cur, δ, _, _ => by
    refine ⟨le_rfl, ?_, Or.inl rfl⟩
    simp [buildPath, List.consecutivePairs_singleton]
  | rem + 1, cur, δ, hrem, hcur => by
    obtain ⟨hd_p, hrc_p⟩ := hpar cur (by omega) (by omega)
    have hp_rem : f.resDist (parOf cur) = rem := by omega
    have hpv := hp_mem cur (by omega) (by omega)
    set δ₁ := if f.resCap (parOf cur) cur ≤ δ then f.resCap (parOf cur) cur else δ with hδ₁
    have hstep : (Memory.spec 0).clientResult t (bnStep (⟨n, mb, sb, B⟩, (cur.val, δ))) =
        ((parOf cur).val, δ₁) := by
      unfold bnStep
      dsimp only
      rw [clientResult_bind_read, ite_eq_left cur.isLt, clientResult_bind_read, hpv,
        ite_eq_left (parOf cur).isLt, clientResult_bind,
        readResCap_state, readResCap_spec hB hW hf (parOf cur) cur]
      rw [hδ₁]
      split_ifs <;> rfl
    have hred : ((Memory.spec 0).clientResult t
        (iterate bnStep ⟨n, mb, sb, B⟩ (rem + 1) (cur.val, δ))).2 =
        ((Memory.spec 0).clientResult t
          (iterate bnStep ⟨n, mb, sb, B⟩ rem ((parOf cur).val, δ₁))).2 := by
      change ((Memory.spec 0).clientResult t
        (bnStep (⟨n, mb, sb, B⟩, (cur.val, δ)) >>= iterate bnStep ⟨n, mb, sb, B⟩ rem)).2 = _
      rw [clientResult_bind, bnStep_state, hstep]
    have hih := iterate_bnStep_spec hB hW f hf parOf hpar hp_mem rem (parOf cur) δ₁
      (by omega) hp_rem
    dsimp only at hih ⊢
    rw [hred, pathArcs_buildPath_succ]
    obtain ⟨h1, h2, h3⟩ := hih
    have hδ₁δ : δ₁ ≤ δ := by rw [hδ₁]; split_ifs <;> omega
    have hδ₁r : δ₁ ≤ f.resCap (parOf cur) cur := by rw [hδ₁]; split_ifs <;> omega
    refine ⟨h1.trans hδ₁δ, fun e he => ?_, ?_⟩
    · rcases List.mem_append.mp he with he | he
      · exact h2 e he
      · obtain rfl := List.mem_singleton.mp he
        exact h1.trans hδ₁r
    · rcases h3 with h3 | ⟨e, he, h3⟩
      · rw [h3, hδ₁]
        split_ifs
        · exact Or.inr ⟨(parOf cur, cur), List.mem_append_right _ (List.mem_singleton_self _),
            rfl⟩
        · exact Or.inl rfl
      · exact Or.inr ⟨e, List.mem_append_left _ he, h3⟩

end Walks


private theorem augStep_spec {c : Ctx} {δ cur p : ℕ} (hcur : cur < c.n) (hp : p < c.n)
    {t : Memory.State} (hpred : t.mem (predAddr c cur) = p)
    (hfB : t.mem (flowAddr c p cur) ≤ c.capBound) (hδ : δ ≤ 2 * c.capBound) :
    (Memory.spec 0).clientResult t (augStep ((c, δ), cur)) = p ∧
    (Memory.spec 0).clientState t (augStep ((c, δ), cur)) =
      ⟨Function.update (Function.update t.mem (flowAddr c cur p)
          (t.mem (flowAddr c cur p) - min δ (t.mem (flowAddr c cur p))))
        (flowAddr c p cur) (t.mem (flowAddr c p cur) + (δ - min δ (t.mem (flowAddr c cur p)))),
        t.frontier⟩ := by
  unfold augStep
  dsimp only
  exact ⟨by
      rw [clientResult_bind_read, ite_eq_left hcur, clientResult_bind_read, hpred,
        ite_eq_left hp, clientResult_bind_read, clientResult_bind_read, ite_eq_left ⟨hfB, hδ⟩]
      rfl,
    by
      rw [clientState_bind_read, ite_eq_left hcur, clientState_bind_read, hpred,
        ite_eq_left hp, clientState_bind_read, clientState_bind_read, ite_eq_left ⟨hfB, hδ⟩]
      rfl⟩

section AugWalk

variable {n mb sb B : ℕ} {W : Fin n → Fin n → ℕ} {src snk : Fin n}

/-- The augmentation walk pushes `δ` along the path to `cur` built from the parent function,
cancelling reverse flow first, exactly as `Network.Flow.augmentFun`. -/
private theorem iterate_augStep_spec (hB : ∀ u v, W u v ≤ B) (f : (Network.mk W src snk).Flow)
    (parOf : Fin n → Fin n)
    (hpar : ∀ x : Fin n, 0 < f.resDist x → f.resDist x < n →
      f.resDist (parOf x) + 1 = f.resDist x ∧ 0 < f.resCap (parOf x) x)
    (δ : ℕ) (hδ : δ ≤ 2 * B) :
    ∀ rem (cur : Fin n) (u_st : Memory.State), rem < n → f.resDist cur = rem →
      (∀ x : Fin n, 0 < f.resDist x → f.resDist x < n →
        u_st.mem (predAddr ⟨n, mb, sb, B⟩ x.val) = (parOf x).val) →
      (∀ x y : Fin n,
        ((x, y) ∈ List.consecutivePairs (buildPath parOf rem cur) ∨
          (y, x) ∈ List.consecutivePairs (buildPath parOf rem cur)) →
        u_st.mem (flowAddr ⟨n, mb, sb, B⟩ x.val y.val) = f x y) →
      ∀ x y : Fin n,
        ((Memory.spec 0).clientState u_st
          (iterate augStep (⟨n, mb, sb, B⟩, δ) rem cur.val)).mem
            (flowAddr ⟨n, mb, sb, B⟩ x.val y.val) =
          if (x, y) ∈ (buildPath parOf rem cur).consecutivePairs then f x y + (δ - min δ (f y x))
          else if (y, x) ∈ (buildPath parOf rem cur).consecutivePairs then f x y - min δ (f x y)
          else u_st.mem (flowAddr ⟨n, mb, sb, B⟩ x.val y.val) := by
  let c : Ctx := ⟨n, mb, sb, B⟩
  intro rem cur s hrem hcur hp_mem hf_sub
  refine (iterate_augment_spec augStep (c, δ) f δ parOf
    (fun x => predAddr c x.val) (fun x y => flowAddr c x.val y.val)
    (Set.Ici (distAddr c 0)) (fun x => by
      change sb + n * n ≤ sb + n * n + n + x.val
      omega)
    (fun _ _ ha => preservesAt_augStep (Or.inr ha)) hpar
    ?_ rem cur s hrem hcur hp_mem hf_sub).2
  intro t cur _ _ hparent hf_fwd hf_rev
  have hfB : t.mem (flowAddr c (parOf cur).val cur.val) ≤ c.capBound := by
    change t.mem (flowAddr c (parOf cur).val cur.val) = f (parOf cur) cur at hf_fwd
    rw [hf_fwd]
    exact (f.le_cap _ _).trans (hB _ _)
  obtain ⟨hres1, hst1⟩ := augStep_spec (c := c) (δ := δ) cur.isLt (parOf cur).isLt
    hparent hfB hδ
  refine ⟨hres1, fun x y => ?_⟩
  rw [hst1]
  dsimp only
  rw [hf_rev, hf_fwd]
  simp only [Function.update_apply, flowAddr, Nat.add_assoc, Nat.add_right_inj,
    List.fin_mul_add_inj, Prod.mk.injEq, and_comm]
  split_ifs with h h
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · rfl

end AugWalk


/-! ### Semantics: one round -/

section Round

variable {n mb sb B : ℕ} {W : Fin n → Fin n → ℕ} {src snk : Fin n}

/-- One running round from a state storing the flow `f`: either `t` is not reached, and the
round leaves the flow alone and stores the residual distances, or it pushes the bottleneck along
a shortest augmenting path. -/
private theorem roundStep_spec (hst : src ≠ snk) (hB : ∀ u v, W u v ≤ B)
    (hlay : mb + n * n ≤ sb) {t : Memory.State} (hW : MatLoaded n mb W t)
    (f : (Network.mk W src snk).Flow) (hf : FlowStored sb f t) :
    let r := (Memory.spec 0).clientResult t (roundStep ((⟨n, mb, sb, B⟩, (src.val, snk.val)), 0))
    let t' := (Memory.spec 0).clientState t (roundStep ((⟨n, mb, sb, B⟩, (src.val, snk.val)), 0))
    (r = 1 ∧ FlowStored sb f t' ∧
        (∀ x : Fin n, t'.mem (distAddr ⟨n, mb, sb, B⟩ x.val) = f.resDist x) ∧ f.resDist snk = n) ∨
      (r = 0 ∧ ∃ (p : List (Fin n)) (hp : f.IsShortestAugmentingPath p),
        FlowStored sb (f.augmentByBottleneck p hp.isAugmentingPath) t') := by
  intro r t'
  set c : Ctx := ⟨n, mb, sb, B⟩
  obtain ⟨hb_low, hb_dist, hb_par⟩ := bfsProg_spec (B := B) (src := src) (snk := snk) hB hlay hW
    f hf
  set tb := (Memory.spec 0).clientState t (bfsProg (c, src.val))
  have hfb : FlowStored sb f tb := hf.congr hb_low
  have hWb : MatLoaded n mb W tb := hW.congr hlay hb_low
  let rest : Memory.Prog ℕ := do
    let dt ← Memory.read (distAddr c snk.val)
    if 0 < dt ∧ dt < c.n then
      let r ← iterate bnStep c dt (snk.val, 2 * c.capBound)
      let _ ← iterate augStep (c, r.2) dt snk.val
      pure 0
    else pure 1
  have ⟨hred_r, hred_s⟩ :
      r = (Memory.spec 0).clientResult tb rest ∧ t' = (Memory.spec 0).clientState tb rest := by
    change (Memory.spec 0).clientResult t (roundStep ((c, (src.val, snk.val)), 0)) = _ ∧
      (Memory.spec 0).clientState t (roundStep ((c, (src.val, snk.val)), 0)) = _
    dsimp only [roundStep]
    exact ⟨by rw [clientResult_bind_read, ite_eq_left rfl, clientResult_bind],
      by rw [clientState_bind_read, ite_eq_left rfl, clientState_bind]⟩
  dsimp only [rest] at hred_r hred_s
  rw [clientResult_bind_read, hb_dist snk] at hred_r
  rw [clientState_bind_read, hb_dist snk] at hred_s
  by_cases hreach : 0 < f.resDist snk ∧ f.resDist snk < c.n
  · right
    rw [ite_eq_left hreach] at hred_r hred_s
    refine ⟨by rw [hred_r, clientResult_bind, clientResult_bind, clientResult_pure], ?_⟩
    choose! parOf hp_mem hpar using hb_par
    set k := f.resDist snk
    let p := buildPath parOf k snk
    obtain ⟨hhead, -, hnd, harcs⟩ := buildPath_props f parOf hpar k snk hreach.2 rfl
    have hp : f.IsShortestAugmentingPath p :=
      ⟨⟨hnd, hhead, buildPath_getLast? parOf k snk, fun e he => harcs e he⟩,
        length_pathArcs_buildPath parOf k snk⟩
    obtain ⟨hδ1, hδ2, hδ3⟩ := iterate_bnStep_spec hB hWb f hfb parOf hpar hp_mem k snk
      (2 * B) hreach.2 rfl
    set δ := ((Memory.spec 0).clientResult tb (iterate bnStep c k (snk.val, 2 * B))).2
    have hne : p.consecutivePairs ≠ [] :=
      List.ne_nil_of_length_pos (hreach.1.trans_eq (length_pathArcs_buildPath parOf k snk).symm)
    have hδ_eq : δ = f.bottleneck p := by
      obtain ⟨e₀, he₀, hbe₀⟩ := f.exists_mem_pathArcs_resCap_eq_bottleneck hne
      refine le_antisymm ((hδ2 e₀ he₀).trans hbe₀.le) ?_
      rcases hδ3 with h | ⟨e, he, h⟩
      · rw [h]
        have hrc := f.resCap_le_cap_add_cap e₀.1 e₀.2
        have h1 := hB e₀.1 e₀.2
        have h2 := hB e₀.2 e₀.1
        change f.resCap e₀.1 e₀.2 ≤ W e₀.1 e₀.2 + W e₀.2 e₀.1 at hrc
        exact (f.bottleneck_le_resCap he₀).trans (by omega)
      · exact h ▸ f.bottleneck_le_resCap he
    have hflows := iterate_augStep_spec (mb := mb) (sb := sb) hB f parOf hpar δ hδ1 k snk tb
      hreach.2 rfl hp_mem (fun x y _ => hfb x y)
    have hst_eq : t' = (Memory.spec 0).clientState tb (iterate augStep (c, δ) k snk.val) := by
      rw [hred_s, clientState_bind,
        clientState_iterate_eq_of _ _ (fun _ t'' => bnStep_state _ t''),
        clientState_bind, clientState_pure]
    refine ⟨p, hp, fun x y => ?_⟩
    rw [hst_eq]
    change _ = Network.Flow.augmentFun f p (f.bottleneck p) x y
    rw [hflows x y, ← hδ_eq, hfb x y]
    rfl
  · left
    rw [ite_eq_right hreach, clientResult_pure] at hred_r
    rw [ite_eq_right hreach, clientState_pure] at hred_s
    have hle : f.resDist snk ≤ n := (f.resDist_le_card snk).trans_eq (Fintype.card_fin n)
    have hpos : f.resDist snk ≠ 0 := fun h0 => hst (f.eq_source_of_resDist_eq_zero h0).symm
    refine ⟨hred_r, hred_s ▸ hfb, hred_s ▸ hb_dist, ?_⟩
    change ¬(0 < f.resDist snk ∧ f.resDist snk < n) at hreach
    omega

end Round


/-! ### Semantics: the cut sum and the whole solver -/

private theorem sum_filter_lt_full {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (g : Fin n → ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n => x.val < n ∧ P x), g x =
      ∑ x ∈ Finset.univ.filter P, g x := by
  congr 1
  ext x
  simp

private theorem sum_sum_le_sq {n B : ℕ} {W : Fin n → Fin n → ℕ} (hB : ∀ u v, W u v ≤ B)
    (S T : Finset (Fin n)) : ∑ x ∈ S, ∑ y ∈ T, W x y ≤ n * n * B := by
  calc ∑ x ∈ S, ∑ y ∈ T, W x y ≤ ∑ x ∈ S, ∑ y ∈ T, B :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hB x y
    _ = S.card * (T.card * B) := by simp
    _ ≤ n * (n * B) := Nat.mul_le_mul (by simpa using S.card_le_univ)
          (Nat.mul_le_mul_right _ (by simpa using T.card_le_univ))
    _ = n * n * B := by ring

section Final

variable {n mb sb B : ℕ} {W : Fin n → Fin n → ℕ}

private theorem iterate_cutInner_spec (hB : ∀ u v, W u v ≤ B) {t : Memory.State}
    (hW : MatLoaded n mb W t) (C : Finset (Fin n))
    (hC : ∀ x : Fin n, (t.mem (distAddr ⟨n, mb, sb, B⟩ x.val) = n ↔ x ∉ C))
    (u : Fin n) (acc : ℕ) (hacc : acc + ∑ y ∈ Finset.univ \ C, W u y ≤ n * n * B) :
    ((Memory.spec 0).clientResult t
      (iterate cutInnerStep (⟨n, mb, sb, B⟩, u.val) n (0, acc))).2 =
      acc + ∑ y ∈ Finset.univ \ C, W u y := by
  have hinv := iterate_invariant_of cutInnerStep (⟨n, mb, sb, B⟩, u.val)
    (fun rem (va : ℕ × ℕ) t' => va.1 + rem = n ∧
      va.2 = acc + ∑ y ∈ Finset.univ.filter (fun y : Fin n => y.val < va.1 ∧ y ∉ C), W u y ∧
      t' = t)
    (fun rem va t' ⟨hsum, hacc', ht'⟩ => by
      subst ht'
      have hv : va.1 < n := by omega
      set vFin : Fin n := ⟨va.1, hv⟩ with hvFin
      have hpart_le : ∑ y ∈ Finset.univ.filter (fun y : Fin n => y.val < va.1 ∧ y ∉ C), W u y ≤
          ∑ y ∈ Finset.univ \ C, W u y := by
        refine Finset.sum_le_sum_of_subset fun y hy => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp [hy.2]
      have hres : (Memory.spec 0).clientResult t' (cutInnerStep ((⟨n, mb, sb, B⟩, u.val), va)) =
          (va.1 + 1, if vFin ∉ C then va.2 + W u vFin else va.2) := by
        unfold cutInnerStep
        dsimp only
        rw [clientResult_bind_read, clientResult_bind_read]
        have hcap : t'.mem (capAddr ⟨n, mb, sb, B⟩ u.val va.1) = W u vFin := hW u vFin
        rw [hcap]
        by_cases hvC : vFin ∈ C
        · have hd : t'.mem (distAddr ⟨n, mb, sb, B⟩ va.1) ≠ n := fun h => (hC vFin).mp h hvC
          rw [ite_eq_right (fun h => hd h.1), ite_eq_right (not_not.mpr hvC),
            clientResult_pure]
        · have hd := (hC vFin).mpr hvC
          rw [ite_eq_left ⟨hd, hB u vFin, by omega⟩, ite_eq_left hvC, clientResult_pure]
      refine ⟨?_, ?_, cutInnerStep_state _ t'⟩
      · rw [hres]
        dsimp only
        omega
      · rw [hres]
        dsimp only
        rw [Fin.sum_filter_val_lt_succ hv (fun y => y ∉ C), ← hvFin]
        split_ifs <;> omega)
    (n := n) (a := (0, acc)) (s := t) ⟨Nat.zero_add _, by simp, rfl⟩
  obtain ⟨hsum_end, hacc_end, -⟩ := hinv
  rw [hacc_end, show ((Memory.spec 0).clientResult t
    (iterate cutInnerStep (⟨n, mb, sb, B⟩, u.val) n (0, acc))).1 = n by omega,
    sum_filter_lt_full]
  congr 2
  ext y
  simp

private theorem iterate_cutOuter_spec (hB : ∀ u v, W u v ≤ B) {t : Memory.State}
    (hW : MatLoaded n mb W t) (C : Finset (Fin n))
    (hC : ∀ x : Fin n, (t.mem (distAddr ⟨n, mb, sb, B⟩ x.val) = n ↔ x ∉ C))
    (hC' : ∀ x : Fin n, (t.mem (distAddr ⟨n, mb, sb, B⟩ x.val) < n ↔ x ∈ C)) :
    ((Memory.spec 0).clientResult t (iterate cutOuterStep ⟨n, mb, sb, B⟩ n (0, 0))).2 =
      cutWeight W C := by
  have hinv := iterate_invariant_of cutOuterStep ⟨n, mb, sb, B⟩
    (fun rem (ua : ℕ × ℕ) t' => ua.1 + rem = n ∧
      ua.2 = ∑ x ∈ Finset.univ.filter (fun x : Fin n => x.val < ua.1 ∧ x ∈ C),
        ∑ y ∈ Finset.univ \ C, W x y ∧ t' = t)
    (fun rem ua t' ⟨hsum, hacc', ht'⟩ => by
      subst ht'
      have hu : ua.1 < n := by omega
      set uFin : Fin n := ⟨ua.1, hu⟩ with huFin
      have hsplit := Fin.sum_filter_val_lt_succ hu (fun x => x ∈ C)
        (fun x => ∑ y ∈ Finset.univ \ C, W x y)
      have hres : (Memory.spec 0).clientResult t' (cutOuterStep (⟨n, mb, sb, B⟩, ua)) =
          (ua.1 + 1, if uFin ∈ C then ua.2 + ∑ y ∈ Finset.univ \ C, W uFin y else ua.2) := by
        unfold cutOuterStep
        dsimp only
        rw [clientResult_bind_read]
        by_cases huC : uFin ∈ C
        · rw [ite_eq_left ((hC' uFin).mpr huC), ite_eq_left huC, clientResult_bind,
            clientResult_pure]
          congr 1
          refine iterate_cutInner_spec hB hW C hC uFin ua.2 ?_
          rw [hacc']
          have := sum_sum_le_sq hB
            (Finset.univ.filter (fun x : Fin n => x.val < ua.1 + 1 ∧ x ∈ C)) (Finset.univ \ C)
          rw [hsplit, ite_eq_left huC] at this
          exact this
        · rw [ite_eq_right (fun h => huC ((hC' uFin).mp h)), ite_eq_right huC,
            clientResult_pure]
      refine ⟨?_, ?_, cutOuterStep_state _ t'⟩
      · rw [hres]
        dsimp only
        omega
      · rw [hres]
        dsimp only
        rw [hsplit, ← huFin]
        split_ifs <;> omega)
    (n := n) (a := (0, 0)) (s := t) ⟨Nat.zero_add _, by simp, rfl⟩
  obtain ⟨hsum_end, hacc_end, -⟩ := hinv
  rw [hacc_end, show ((Memory.spec 0).clientResult t
    (iterate cutOuterStep ⟨n, mb, sb, B⟩ n (0, 0))).1 = n by omega, sum_filter_lt_full,
    show Finset.univ.filter (· ∈ C) = C by
      ext
      simp]
  rfl

end Final


private theorem roundStep_idle {d : (Ctx × (ℕ × ℕ)) × ℕ} (h : d.2 ≠ 0) (t : Memory.State) :
    (Memory.spec 0).clientResult t (roundStep d) = 1 ∧
      (Memory.spec 0).clientState t (roundStep d) = t := by
  rcases d with ⟨⟨c, ⟨s, t'⟩⟩, flag⟩
  dsimp only at h
  unfold roundStep
  dsimp only
  exact ⟨by rw [clientResult_bind_read, ite_eq_right h, clientResult_pure],
    by rw [clientState_bind_read, ite_eq_right h, clientState_pure]⟩


/-! ### The dense Edmonds–Karp solver (`ekProg`), its bounds, and specification -/

/-- **Dense Edmonds–Karp** (`d = (c, (s, t))`): clear the flow, run `n ^ 3` rounds (rounds after
`t` stops being reached do nothing), and return the weight of the reached set of the final
search. -/
def ekProg (d : Ctx × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let c := d.1
  fillConstProg (flowAddr c 0 0) 0 (c.n * c.n)
  let _ ← iterate roundStep d (c.n * c.n * c.n) 0
  let r ← iterate cutOuterStep c c.n (0, 0)
  pure r.2

theorem ekProg_realizes :
    Realizes .exact ekProg (WordEncoding.encode (α := Ctx × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => let (c, s, t) := d; CtxFits w c ∧ s < c.n ∧ t < c.n) (fun _ _ => 0) := by
  unfold ekProg
  realize [realizes_fillConstProg_of_fits, roundStep_realizes, cutOuterStep_realizes]
  all_goals
    obtain ⟨⟨hlay, hws, hwb⟩, hs, ht⟩ := h
    try ek_omega
    try
      apply Fits.of_le hws
      ek_omega
    try
      apply Fits.of_le hwb
      ek_omega
  · exact iterationSafe_of_stepInv _ _ w _ (fun _ _ _ => True)
      (fun _ _ _ _ => ⟨⟨⟨hlay, hws, hwb⟩, hs, ht⟩, trivial⟩) trivial
  · exact iterationSafe_of_stepInv _ _ w _ (fun rem (ua : ℕ × ℕ) _ => ua.1 + rem = d.1.n)
      (fun _ _ _ hsum => ⟨⟨⟨hlay, hws, hwb⟩, by
          dsimp only
          omega⟩,
        by
          rw [clientResult_cutOuterStep_fst]
          omega⟩) (Nat.zero_add _)

/-- Memory-operation budget of `ekProg` on `n` vertices, `O(n ^ 5)`. -/
abbrev ekCost (n : ℕ) : ℕ := 20 * (n + 1) ^ 5

theorem memoryCost_ekProg_le (c : Ctx) (s t : ℕ) (st : Memory.State) :
    memoryCost (ekProg (c, (s, t))) st ≤ ekCost c.n := by
  unfold ekProg
  dsimp only
  set n := c.n
  refine le_trans (memoryCost_bind_le (memoryCost_fillConstProg_le _ _ _ st) fun _ t1 =>
    memoryCost_bind_le (memoryCost_iterate_le_of roundStep (13 * (n + 1) ^ 2) (c, (s, t))
      (fun _ _ => memoryCost_roundStep_le _ _) (n * n * n) 0 t1) fun _ t2 =>
      memoryCost_bind_le (memoryCost_iterate_le_of cutOuterStep (1 + 2 * n) c
        (fun _ _ => memoryCost_cutOuterStep_le _ _) n (0, 0) t2) fun _ t3 =>
        (memoryCost_pure _ t3).le) ?_
  have h1 : 13 * (n + 1) ^ 2 * (n * n * n) ≤ 13 * (n + 1) ^ 5 := by
    have : n * n * n ≤ (n + 1) ^ 3 := by
      have := Nat.pow_le_pow_left (Nat.le_succ n) 3
      simpa [pow_succ, pow_zero, one_mul, mul_assoc] using this
    calc 13 * (n + 1) ^ 2 * (n * n * n) ≤ 13 * (n + 1) ^ 2 * (n + 1) ^ 3 :=
          Nat.mul_le_mul_left _ this
      _ = 13 * (n + 1) ^ 5 := by ring
  have h2 : (1 + 2 * n) * n + n * n ≤ 7 * (n + 1) ^ 5 := by
    have : (n + 1) ^ 2 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
    nlinarith
  dsimp only [ekCost]
  omega

theorem validHistory_ekProg {w : ℕ} {c : Ctx} {src snk : ℕ} {s : Memory.State}
    (hc : CtxFits w c) (hs : src < c.n) (ht : snk < c.n)
    (hwf : Memory.WellFormed w s) (hfr : c.scratchBase + ekScratch c.n ≤ s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (ekProg (c, (src, snk)))) := by
  have hr : EkReady w c s := ⟨hwf, hfr⟩
  unfold ekProg
  dsimp only
  have hfill := validHistory_fillConstProg (base := flowAddr c 0 0) (val := 0) (count := c.n * c.n)
    hwf
    (by ek_omega) (fits_zero w)
  refine validHistory_bind_step hfill ?_
  have hr1 : EkReady w c _ := MonotoneMemInv.pres hr hfill
  have hrounds := validHistory_iterate_inv (EkReady w c) roundStep (c, (src, snk))
    (fun a t' ht' => validHistory_roundStep (d := ((c, (src, snk)), a)) hc hs ht ht')
    (c.n * c.n * c.n) 0 hr1
  refine validHistory_bind_step hrounds ?_
  have hr2 : EkReady w c _ := MonotoneMemInv.pres hr1 hrounds
  refine validHistory_bind_step
    (validHistory_iterate_fst (Inv := EkReady w c) c.n 0 0
      (fun u hu b t' ht' => ⟨validHistory_cutOuterStep (d := (c, (u, b))) hc.1
        (by
          dsimp only
          omega) ht',
        ?_⟩) hr2) (validHistory_pure _ _ _)
  exact clientResult_cutOuterStep_fst _ _ _

theorem preservesAt_ekProg {a : ℕ} {c : Ctx} {src snk : ℕ} (hs : src < c.n)
    (ha : a < c.scratchBase ∨ c.scratchBase + ekScratch c.n ≤ a) :
    PreservesAt a (ekProg (c, (src, snk))) := by
  unfold ekProg
  dsimp only
  refine preservesAt_bind (fun s => (fillConstProg_state _ _ _ s).2 _ (by ek_omega)) fun _ => ?_
  refine preservesAt_bind (preservesAt_iterate
    (fun sv => preservesAt_roundStep (c := c) (src := src) (snk := snk) (sv := sv)
      hs ha) _ _) fun _ => ?_
  exact preservesAt_bind (fun t => congrArg (fun st : Memory.State => st.mem a)
    (clientState_iterate_eq_of _ _ (fun _ t' => cutOuterStep_state _ t') _ _ t))
    fun _ => preservesAt_pure _ _

theorem ekProg_result_le (c : Ctx) (s t : ℕ) (st : Memory.State) :
    (Memory.spec 0).clientResult st (ekProg (c, (s, t))) ≤
      c.n * c.n * c.capBound + c.capBound := by
  unfold ekProg
  rw [clientResult_bind, clientResult_bind,
    clientResult_bind, clientResult_pure]
  exact iterate_invariant_of cutOuterStep c
    (fun _ (ua : ℕ × ℕ) _ => ua.2 ≤ c.n * c.n * c.capBound + c.capBound)
    (fun _ ua t' hua => cutOuterStep_acc_le (c, ua) t' hua) (Nat.zero_le _)

/-- Extend a shortest-augmenting sequence of length `k` by one shortest augmenting path `p`. -/
private theorem isShortestAugmentingSeq_snoc {n : ℕ} {N : Network (Fin n)} {k : ℕ}
    {flows : ℕ → N.Flow} {paths : ℕ → List (Fin n)}
    (hseq : N.IsShortestAugmentingSeq k flows paths)
    {p : List (Fin n)} (hp : (flows k).IsShortestAugmentingPath p) :
    ∃ (flows' : ℕ → N.Flow) (paths' : ℕ → List (Fin n)),
      N.IsShortestAugmentingSeq (k + 1) flows' paths' ∧
      flows' (k + 1) = (flows k).augmentByBottleneck p hp.isAugmentingPath := by
  let flows' : ℕ → N.Flow := fun i =>
    if i ≤ k then flows i else (flows k).augmentByBottleneck p hp.isAugmentingPath
  let paths' : ℕ → List (Fin n) := fun i => if i = k then p else paths i
  refine ⟨flows', paths', fun j hj => ?_, by
    simp only [flows', show ¬ k + 1 ≤ k by omega, ↓reduceIte]⟩
  by_cases hjk : j = k
  · subst hjk
    simp only [flows', paths', ite_eq_left (le_refl j),
      ite_eq_right (show ¬ j + 1 ≤ j by omega), ↓reduceIte]
    exact ⟨hp, trivial⟩
  · simp only [flows', paths', ite_eq_left (show j ≤ k by omega),
      ite_eq_left (show j + 1 ≤ k by omega), ite_eq_right hjk]
    exact hseq j (by omega)

/-- Running `n ^ 3` iterations of `roundStep` from the zero flow reaches termination (`sv = 1`),
leaving a stored flow `f` with `f.resDist N.t = n` and residual distances recorded at `distAddr`. -/
private theorem iterate_roundStep_spec {n mb sb B : ℕ} (N : Network (Fin n)) (hst : N.s ≠ N.t)
    (hB : ∀ u v, N.cap u v ≤ B) (hlay : mb + n * n ≤ sb) {s1 : Memory.State}
    (hW1 : MatLoaded n mb N.cap s1) (hf1 : FlowStored sb (Network.Flow.zero N) s1) :
    let c : Ctx := ⟨n, mb, sb, B⟩
    let s2 := (Memory.spec 0).clientState s1
      (iterate roundStep (c, (N.s.val, N.t.val)) (n * n * n) 0)
    MatLoaded n mb N.cap s2 ∧
      ∃ f : N.Flow, FlowStored sb f s2 ∧
        (∀ x : Fin n, s2.mem (distAddr c x.val) = f.resDist x) ∧
        f.resDist N.t = n := by
  intro c s2
  have hn : 0 < n := Nat.zero_lt_of_lt N.s.isLt
  have hmb_lt (u v : Fin n) : mb + u.val * n + v.val < sb :=
    ((Nat.add_assoc mb (u.val * n) v.val).symm ▸
      Nat.add_lt_add_left (List.mul_add_lt_sq u.isLt v.isLt) mb).trans_le hlay
  have hloop := iterate_invariant_of roundStep (c, (N.s.val, N.t.val))
    (fun rem (sv : ℕ) tt => sv ≤ 1 ∧ MatLoaded n mb N.cap tt ∧
      ∃ (k : ℕ) (flows : ℕ → N.Flow) (paths : ℕ → List (Fin n)),
        N.IsShortestAugmentingSeq k flows paths ∧ FlowStored sb (flows k) tt ∧
        (sv = 0 → k + rem = n * n * n) ∧
        (sv = 1 → (∀ x : Fin n, tt.mem (distAddr c x.val) = (flows k).resDist x) ∧
          (flows k).resDist N.t = n))
    (fun rem sv tt ⟨hsv, hWt, k, flows, paths, hseq, hft, h0, h1⟩ => by
      by_cases hsv0 : sv = 0
      · subst hsv0
        have hWt' : MatLoaded n mb N.cap
            ((Memory.spec 0).clientState tt (roundStep ((c, (N.s.val, N.t.val)), 0))) :=
          fun u v => (preservesAt_roundStep (c := c) (src := N.s.val) (snk := N.t.val) (sv := 0)
            N.s.isLt (Or.inl (hmb_lt u v)) tt).trans (hWt u v)
        rcases roundStep_spec (B := B) hst hB hlay hWt (flows k) hft with
          ⟨hr, hf', hd, hrt⟩ | ⟨hr, p, hp, hf'⟩
        · exact ⟨le_of_eq hr, hWt', k, flows, paths, hseq, hf',
            fun h => absurd (hr.symm.trans h) one_ne_zero, fun _ => ⟨hd, hrt⟩⟩
        · obtain ⟨flows', paths', hseq', hf_snoc⟩ := isShortestAugmentingSeq_snoc hseq hp
          refine ⟨hr.symm ▸ Nat.zero_le _, hWt', k + 1, flows', paths', hseq',
            hf_snoc.symm ▸ hf', fun _ => ?_, fun h => absurd (hr.symm.trans h) zero_ne_one⟩
          have := h0 rfl
          omega
      · obtain ⟨hr, hs⟩ := roundStep_idle (d := ((c, (N.s.val, N.t.val)), sv)) hsv0 tt
        rw [hr, hs]
        exact ⟨le_rfl, hWt, k, flows, paths, hseq, hft, fun h => absurd h one_ne_zero,
          fun _ => h1 (by omega)⟩)
    (n := n * n * n) (a := 0) (s := s1)
    ⟨Nat.zero_le _, hW1, 0, fun _ => Network.Flow.zero N, fun _ => [],
      fun j hj => absurd hj (Nat.not_lt_zero _), hf1, fun _ => by omega,
      fun h => absurd h zero_ne_one⟩
  obtain ⟨hsv, hW2, k, flows, paths, hseq, hf2, h0, h1⟩ := hloop
  have hsv1 : (Memory.spec 0).clientResult s1
      (iterate roundStep (c, (N.s.val, N.t.val)) (n * n * n) 0) = 1 := by
    by_contra hne
    have hk := h0 (by omega)
    have hb := N.shortestAugmentingSeq_length_le hst hseq
    have hsym := N.card_symArcs_le_card_sq
    rw [Fintype.card_fin] at hb hsym
    have h2 : N.symArcs.card * (n / 2) ≤ n * n * (n / 2) := Nat.mul_le_mul_right _ hsym
    have h3 : n * n * (n / 2) < n * n * n :=
      Nat.mul_lt_mul_of_pos_left (Nat.div_lt_self hn (by norm_num)) (Nat.mul_pos hn hn)
    omega
  obtain ⟨hdist, hres_t⟩ := h1 hsv1
  exact ⟨hW2, flows k, hf2, hdist, hres_t⟩

/-- **Correctness of dense Edmonds–Karp on a flow network.** On a state holding the capacities
`N.cap ≤ B` at `mb`, `ekProg` leaves memory outside its scratch area unchanged, stores an integral
maximum flow `f` at `sb + u * n + v`, marks `C = f.reachableCut` via `distAddr < n` as a minimum
`s`–`t` cut with `f.value = N.cutCapacity C`, and returns `N.cutCapacity C`. -/
theorem ekProg_flow_spec {n mb sb B : ℕ} (N : Network (Fin n)) (hst : N.s ≠ N.t)
    (hB : ∀ u v, N.cap u v ≤ B) (hlay : mb + n * n ≤ sb) {st : Memory.State}
    (hW : ∀ u v : Fin n, st.mem (mb + u.val * n + v.val) = N.cap u v) :
    let c : Ctx := ⟨n, mb, sb, B⟩
    let st' := (Memory.spec 0).clientState st (ekProg (c, (N.s.val, N.t.val)))
    let C : Finset (Fin n) := Finset.univ.filter fun x => st'.mem (distAddr c x.val) < n
    (∀ a, (a < sb ∨ sb + ekScratch n ≤ a) → st'.mem a = st.mem a) ∧
      ∃ f : N.Flow,
        (∀ u v : Fin n, st'.mem (sb + u.val * n + v.val) = f u v) ∧
        (∀ x : Fin n, st'.mem (distAddr c x.val) ≤ n) ∧
        f.IsMaxFlow ∧ N.IsMinCut C ∧ C = f.reachableCut ∧
        f.value = (N.cutCapacity C : ℤ) ∧
        (Memory.spec 0).clientResult st (ekProg (c, (N.s.val, N.t.val))) = N.cutCapacity C := by
  dsimp only
  set c : Ctx := ⟨n, mb, sb, B⟩
  have hmb_lt (u v : Fin n) : mb + u.val * n + v.val < sb :=
    ((Nat.add_assoc mb (u.val * n) v.val).symm ▸
      Nat.add_lt_add_left (List.mul_add_lt_sq u.isLt v.isLt) mb).trans_le hlay
  have hframe : ∀ a, (a < sb ∨ sb + ekScratch n ≤ a) →
      ((Memory.spec 0).clientState st (ekProg (c, (N.s.val, N.t.val)))).mem a = st.mem a :=
    fun a ha => preservesAt_ekProg (c := c) (src := N.s.val) (snk := N.t.val) N.s.isLt ha st
  set s1 := (Memory.spec 0).clientState st (fillConstProg (flowAddr c 0 0) 0 (n * n))
  have hs1 := fillConstProg_state (flowAddr c 0 0) 0 (n * n) st
  have hW1 : MatLoaded n mb N.cap s1 := fun u v =>
    (hs1.2 _ (Or.inl (by
      have := hmb_lt u v
      dsimp only [flowAddr, c]
      omega))).trans (hW u v)
  have hf1 : FlowStored sb (Network.Flow.zero N) s1 := fun x y => by
    have h := hs1.1 (x.val * n + y.val) (List.mul_add_lt_sq x.isLt y.isLt)
    rwa [show flowAddr c 0 0 + (x.val * n + y.val) = sb + x.val * n + y.val by
      dsimp only [flowAddr, c]
      ring] at h
  obtain ⟨hW2, f, hf2, hdist, hres_t⟩ := iterate_roundStep_spec N hst hB hlay hW1 hf1
  set s2 := (Memory.spec 0).clientState s1 (iterate roundStep (c, (N.s.val, N.t.val)) (n * n * n) 0)
  have hst_eq : (Memory.spec 0).clientState st (ekProg (c, (N.s.val, N.t.val))) = s2 := by
    unfold ekProg
    dsimp only
    rw [clientState_bind, clientState_bind, clientState_bind,
      clientState_iterate_eq_of _ _ (fun _ t' => cutOuterStep_state _ t'), clientState_pure]
  have hres_eq : (Memory.spec 0).clientResult st (ekProg (c, (N.s.val, N.t.val))) =
      ((Memory.spec 0).clientResult s2 (iterate cutOuterStep c n (0, 0))).2 := by
    unfold ekProg
    dsimp only
    rw [clientResult_bind, clientResult_bind, clientResult_bind, clientResult_pure]
  rw [hst_eq] at hframe
  rw [hst_eq, hres_eq]
  set C : Finset (Fin n) := Finset.univ.filter fun x => s2.mem (distAddr c x.val) < n
  have hle : ∀ x : Fin n, s2.mem (distAddr c x.val) ≤ n := fun x =>
    (hdist x).trans_le ((f.resDist_le_card x).trans_eq (Fintype.card_fin n))
  have hC' : ∀ x : Fin n, (s2.mem (distAddr c x.val) < n ↔ x ∈ C) := fun x =>
    ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩, fun h => (Finset.mem_filter.mp h).2⟩
  have hC : ∀ x : Fin n, (s2.mem (distAddr c x.val) = n ↔ x ∉ C) := fun x => by
    have := hle x
    rw [← hC' x]
    omega
  have hno : ¬ ∃ p, f.IsAugmentingPath p := by
    rw [f.exists_augmentingPath_iff_resReachable, ← f.resDist_lt_card_iff_resReachable,
      Fintype.card_fin]
    omega
  have hC_eq : C = f.reachableCut := by
    ext x
    rw [f.mem_reachableCut_iff, ← f.resDist_lt_card_iff_resReachable, Fintype.card_fin,
      ← hdist x, hC' x]
  exact ⟨hframe, f, fun u v => hf2 u v, hle,
    (f.isMaxFlow_iff_not_exists_augmentingPath hst).mpr hno,
    hC_eq ▸ f.isMinCut_of_value_eq_cutCapacity (f.reachableCut_isCut hno)
      (f.value_eq_cutCapacity_reachableCut hno),
    hC_eq, hC_eq ▸ f.value_eq_cutCapacity_reachableCut hno,
    iterate_cutOuter_spec hB hW2 C hC hC'⟩

/-- **Correctness of dense Edmonds–Karp.** On a state holding the capacities `W ≤ B` at `mb`,
`ekProg` leaves memory outside its scratch area unchanged, the set `C` of vertices whose final
distance is below `n` is a minimum `s`–`t` cut of `cutWeight W`, and the returned value is
`cutWeight W C`. -/
theorem ekProg_spec {n mb sb B : ℕ} {W : Fin n → Fin n → ℕ} {s t : Fin n} (hst : s ≠ t)
    (hB : ∀ u v, W u v ≤ B) (hlay : mb + n * n ≤ sb) {st : Memory.State}
    (hW : ∀ u v : Fin n, st.mem (mb + u.val * n + v.val) = W u v) :
    let c : Ctx := ⟨n, mb, sb, B⟩
    let st' := (Memory.spec 0).clientState st (ekProg (c, (s.val, t.val)))
    let C : Finset (Fin n) := Finset.univ.filter fun x => st'.mem (distAddr c x.val) < n
    (∀ a, (a < sb ∨ sb + ekScratch n ≤ a) → st'.mem a = st.mem a) ∧
      IsMinCutBetween (cutWeight W) s t C ∧
      (Memory.spec 0).clientResult st (ekProg (c, (s.val, t.val))) = cutWeight W C := by
  obtain ⟨hframe, _, _, _, _, hmin, _, _, hres⟩ :=
    ekProg_flow_spec (Network.mk W s t) hst hB hlay hW
  exact ⟨hframe, hmin.isMinCutBetween, hres⟩

/-! ### Shared helpers for uniform Edmonds–Karp reductions -/

namespace Internal

/-- Joint `(clientState, clientResult)` evaluation of a `Memory.Prog` at width `0`. -/
@[expose] def clientEval {α : Type} (s : Memory.State) (p : Memory.Prog α) :
    Memory.State × α :=
  ((Memory.spec 0).clientState s p, (Memory.spec 0).clientResult s p)

/-- Bind reduction for `clientEval`. -/
theorem clientEval_bind {α β : Type} (s : Memory.State) (p : Memory.Prog α)
    (k : α → Memory.Prog β) :
    clientEval s (p >>= k) =
      clientEval ((Memory.spec 0).clientState s p) (k ((Memory.spec 0).clientResult s p)) := by
  unfold clientEval
  rw [clientState_bind, clientResult_bind]

/-- Read-bind reduction for `clientEval`. -/
theorem clientEval_bind_read {β : Type} (s : Memory.State) (a : ℕ) (k : ℕ → Memory.Prog β) :
    clientEval s (Memory.read a >>= k) = clientEval s (k (s.mem a)) := by
  unfold clientEval
  rw [clientState_bind_read, clientResult_bind_read]

/-- Pure reduction for `clientEval`. -/
theorem clientEval_pure {α : Type} (s : Memory.State) (x : α) :
    clientEval s (pure x) = (s, x) := by
  unfold clientEval
  rw [clientState_pure, clientResult_pure]

/-- Convert a linear step bound in `memoryCost` and a polynomial `memoryCost ≤ K * p` bound into
`steps + 1 ≤ (c₂ * C₀ + 2) * p`. -/
theorem step_bound_of_cost_le {steps C₀ mc K c₁ c₂ p : ℕ} (hp : 1 ≤ p)
    (hbound : steps + 1 ≤ C₀ * (mc + c₁) + 1) (hmc : mc ≤ K * p) (hK : K + c₁ ≤ c₂) :
    steps + 1 ≤ (c₂ * C₀ + 2) * p := by
  have h1 : mc + c₁ ≤ c₂ * p := by nlinarith
  have h2 : C₀ * (mc + c₁) ≤ C₀ * (c₂ * p) := Nat.mul_le_mul_left C₀ h1
  nlinarith

/-- Bound `ekCost nv` when `nv + 1 ≤ 3 * k`. -/
theorem ekCost_three_mul_le {nv k : ℕ} (hnv : nv + 1 ≤ 3 * k) :
    ekCost nv ≤ 4860 * k ^ 5 := by
  have hpow : (nv + 1) ^ 5 ≤ (3 * k) ^ 5 := Nat.pow_le_pow_left hnv 5
  have h35 : (3 * k) ^ 5 = 243 * k ^ 5 := by ring
  dsimp only [ekCost]
  omega

/-- Updating a row-major `n × n` matrix cell `(a, b)` at `base` transforms a pointwise matrix
invariant `f` into `f'`. -/
theorem rowMajor_update_eq {base n a b v : ℕ} {f f' : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (ha : a < n) (hb : b < n)
    (hmat : ∀ x y : Fin n, mem (base + x.val * n + y.val) = f x.val y.val)
    (hF : ∀ x y, x < n → y < n → (if x = a ∧ y = b then v else f x y) = f' x y) :
    ∀ x y : Fin n,
      Function.update mem (base + a * n + b) v (base + x.val * n + y.val) = f' x.val y.val := by
  intro x y
  have hc : base + x.val * n + y.val = base + a * n + b ↔ x.val = a ∧ y.val = b := by
    simpa only [Nat.add_assoc, Nat.add_right_inj, Fin.ext_iff] using
      (List.fin_mul_add_inj (x₁ := x) (y₁ := y) (x₂ := ⟨a, ha⟩) (y₂ := ⟨b, hb⟩))
  simp only [Function.update_apply, hc, hmat]
  exact hF x.val y.val x.isLt y.isLt

end Internal

end Cslib.Algorithms.WordRAM.EdmondsKarp
