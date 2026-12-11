/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.Basic
public import Mathlib.Logic.Function.DependsOn
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD

/-!
# Syntactic Backward-Cone Soundness for `t`-Local Circuits

Proves that every wire of a well-formed De Morgan circuit whose capped backward cone
`coneInputsCap (t + 1) n gates` has length at most `t` semantically depends only on those `≤ t`
input coordinates, yielding `RangeAvoidanceInstance.dependsOn_of_isKLocal`.

## Main definitions

* `Cslib.Complexity.insertCap3`, `unionCap3`, `coneInputs`: `cap = 3` specializations of
  `insertCap`, `unionCap`, `coneInputsCap` for syntactic 2-locality (`NC⁰₂`).

## Main results

* `Cslib.Complexity.coneInputs_basic`: length, `Nodup`, cap `≤ 3`, and input-range bounds for
  `coneInputs`.
* `Cslib.Complexity.evalOutput_eq_of_coneInputs`: semantic dependence of any wire with 2-local
  backward cone on the inputs in `coneInputs`.
* `Cslib.Complexity.RangeAvoidanceInstance.dependsOn_of_isKLocal`: every admitted `IsKLocal t`
  circuit is semantically `t`-local.

## References

* [V. Guruswami, X. Lyu, X. Wang, *Range Avoidance for Low-Depth Circuits and Connections to
  Pseudorandomness*][GuruswamiLyuWang2022]
-/

public section

namespace Cslib.Complexity

open Cslib.Circuits Cslib.Circuits.Boolean

/-- `cap = 3` specialization of `insertCap` for syntactic `2`-locality. -/
abbrev insertCap3 (acc : List ℕ) (x : ℕ) : List ℕ := insertCap 3 acc x

/-- `cap = 3` specialization of `unionCap` for syntactic `2`-locality. -/
abbrev unionCap3 (a b : List ℕ) : List ℕ := unionCap 3 a b

/-- `cap = 3` specialization of `coneInputsCap` for syntactic `2`-locality. -/
abbrev coneInputs (n : ℕ) (gates : List (Boolean.Op × List ℕ)) : List (List ℕ) :=
  coneInputsCap 3 n gates

private theorem length_insertCap_ge (cap : ℕ) (acc : List ℕ) (x : ℕ) :
    acc.length ≤ (insertCap cap acc x).length := by
  unfold insertCap
  split_ifs
  · exact le_rfl
  · simp
  · exact le_rfl

private theorem length_insertCap_le (cap : ℕ) (acc : List ℕ) (x : ℕ) (h : acc.length ≤ cap) :
    (insertCap cap acc x).length ≤ cap := by
  unfold insertCap
  split_ifs with _ h2
  · exact h
  · simp only [List.length_append, List.length_singleton]
    omega
  · exact h

private theorem mem_insertCap_of_mem {cap : ℕ} {acc : List ℕ} {x y : ℕ} (hy : y ∈ acc) :
    y ∈ insertCap cap acc x := by
  unfold insertCap
  split_ifs
  · exact hy
  · exact List.mem_append_left _ hy
  · exact hy

private theorem mem_insertCap_self_of_lt {cap : ℕ} {acc : List ℕ} {x : ℕ} (h : acc.length < cap) :
    x ∈ insertCap cap acc x := by
  unfold insertCap
  split_ifs with h1
  · exact h1
  · simp

private theorem forall_mem_insertCap {P : ℕ → Prop} {cap : ℕ} {acc : List ℕ} {x : ℕ}
    (hacc : ∀ y ∈ acc, P y) (hx : P x) : ∀ y ∈ insertCap cap acc x, P y := by
  unfold insertCap
  split_ifs
  · exact hacc
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hacc y hy
    · rw [List.mem_singleton.mp hy]
      exact hx
  · exact hacc

private theorem nodup_insertCap {cap : ℕ} {acc : List ℕ} {x : ℕ} (h : acc.Nodup) :
    (insertCap cap acc x).Nodup := by
  unfold insertCap
  split_ifs with h1
  · exact h
  · rw [List.nodup_append]
    refine ⟨h, List.nodup_singleton x, fun a ha b hb heq => ?_⟩
    rw [List.mem_singleton.mp hb] at heq
    exact h1 (heq ▸ ha)
  · exact h

private theorem length_unionCap_ge (cap : ℕ) (a b : List ℕ) :
    a.length ≤ (unionCap cap a b).length := by
  unfold unionCap
  induction b generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (length_insertCap_ge cap a x).trans (ih _)

private theorem length_unionCap_le (cap : ℕ) (a b : List ℕ) (ha : a.length ≤ cap) :
    (unionCap cap a b).length ≤ cap := by
  unfold unionCap
  induction b generalizing a with
  | nil => exact ha
  | cons x xs ih => exact ih _ (length_insertCap_le cap a x ha)

private theorem mem_unionCap_left {cap : ℕ} {a b : List ℕ} {y : ℕ} (hy : y ∈ a) :
    y ∈ unionCap cap a b := by
  unfold unionCap
  induction b generalizing a with
  | nil => exact hy
  | cons x xs ih => exact ih (mem_insertCap_of_mem hy)

private theorem mem_unionCap_right_of_len_le {t : ℕ} {a b : List ℕ}
    (hlen : (unionCap (t + 1) a b).length ≤ t) {y : ℕ} (hy : y ∈ b) :
    y ∈ unionCap (t + 1) a b := by
  unfold unionCap at hlen ⊢
  induction b generalizing a with
  | nil => cases hy
  | cons x xs ih =>
    simp only [List.foldl_cons] at hlen ⊢
    rcases List.mem_cons.mp hy with rfl | hy'
    · have hlt : a.length < t + 1 := by
        have hge := length_unionCap_ge (t + 1) (insertCap (t + 1) a y) xs
        have hge2 := length_insertCap_ge (t + 1) a y
        unfold unionCap at hge
        omega
      exact mem_unionCap_left (mem_insertCap_self_of_lt hlt)
    · exact ih hlen hy'

private theorem forall_mem_unionCap {P : ℕ → Prop} {cap : ℕ} {a b : List ℕ}
    (ha : ∀ y ∈ a, P y) (hb : ∀ y ∈ b, P y) : ∀ y ∈ unionCap cap a b, P y := by
  unfold unionCap
  induction b generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (forall_mem_insertCap ha (hb x List.mem_cons_self))
      (fun y hy => hb y (List.mem_cons_of_mem x hy))

private theorem nodup_unionCap {cap : ℕ} {a b : List ℕ} (ha : a.Nodup) :
    (unionCap cap a b).Nodup := by
  unfold unionCap
  induction b generalizing a with
  | nil => exact ha
  | cons x xs ih => exact ih (nodup_insertCap ha)

private theorem length_le_of_nodup_subset {a b : List ℕ} (ha : a.Nodup)
    (hsub : ∀ z ∈ a, z ∈ b) : a.length ≤ b.length := by
  have h1 : a.toFinset.card = a.length := List.toFinset_card_of_nodup ha
  have h2 : b.toFinset.card ≤ b.length := List.toFinset_card_le b
  have h3 : a.toFinset ⊆ b.toFinset := fun z hz =>
    List.mem_toFinset.mpr (hsub z (List.mem_toFinset.mp hz))
  have h4 := Finset.card_le_card h3
  omega

private theorem foldl_unionCap_props {t n : ℕ} (tbl : List (List ℕ)) (ws : List ℕ) (acc : List ℕ)
    (hacc_nodup : acc.Nodup) (hacc_len : acc.length ≤ t + 1)
    (hacc_lt : ∀ i ∈ acc, i < n)
    (htbl_lt : ∀ c ∈ tbl, ∀ i ∈ c, i < n) :
    let res := ws.foldl (fun a w => unionCap (t + 1) a (tbl.getD w [])) acc
    res.Nodup ∧ res.length ≤ t + 1 ∧ (∀ i ∈ res, i < n) ∧
      (res.length ≤ t → ∀ w ∈ ws, ∀ i ∈ tbl.getD w [], i ∈ res) := by
  induction ws generalizing acc with
  | nil =>
    exact ⟨hacc_nodup, hacc_len, hacc_lt, fun _ _ hw => by cases hw⟩
  | cons w ws ih =>
    simp only [List.foldl_cons]
    have hw_lt : ∀ i ∈ tbl.getD w [], i < n := by
      by_cases h : w < tbl.length
      · rw [List.getD_eq_getElem _ _ h]
        exact htbl_lt _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
        intro _ hi
        cases hi
    have hstep_nodup : (unionCap (t + 1) acc (tbl.getD w [])).Nodup := nodup_unionCap hacc_nodup
    have hstep_len : (unionCap (t + 1) acc (tbl.getD w [])).length ≤ t + 1 :=
      length_unionCap_le (t + 1) acc _ hacc_len
    have hstep_lt : ∀ i ∈ unionCap (t + 1) acc (tbl.getD w []), i < n :=
      forall_mem_unionCap hacc_lt hw_lt
    obtain ⟨hn, hl, hlt, hmem⟩ :=
      ih (unionCap (t + 1) acc (tbl.getD w [])) hstep_nodup hstep_len hstep_lt
    refine ⟨hn, hl, hlt, fun hle u hu i hi => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu'
    · have hge : ∀ (l : List ℕ) (a : List ℕ), a.length ≤
          (l.foldl (fun a w => unionCap (t + 1) a (tbl.getD w [])) a).length := by
        intro l
        induction l with
        | nil =>
          intro a
          exact le_rfl
        | cons z zs ihz =>
          intro a
          exact (length_unionCap_ge (t + 1) a _).trans (ihz _)
      have hge' := hge ws (unionCap (t + 1) acc (tbl.getD u []))
      have hmem_step : i ∈ unionCap (t + 1) acc (tbl.getD u []) :=
        mem_unionCap_right_of_len_le (hge'.trans hle) hi
      have hpres : ∀ (l : List ℕ) (a : List ℕ), i ∈ a →
          i ∈ l.foldl (fun a w => unionCap (t + 1) a (tbl.getD w [])) a := by
        intro l
        induction l with
        | nil =>
          intro _ ha
          exact ha
        | cons z zs ihz =>
          intro _ ha
          exact ihz _ (mem_unionCap_left ha)
      exact hpres ws _ hmem_step
    · exact hmem hle u hu' i hi

private theorem coneInputsCap_append_singleton (cap n : ℕ) (gates : List (Boolean.Op × List ℕ))
    (g : Boolean.Op × List ℕ) :
    coneInputsCap cap n (gates ++ [g]) =
      coneInputsCap cap n gates ++
        [g.2.foldl (fun acc w => unionCap cap acc ((coneInputsCap cap n gates).getD w [])) []] := by
  simp [coneInputsCap, List.foldl_append]

private theorem coneInputsCap_basic (t n : ℕ) (gates : List (Boolean.Op × List ℕ)) :
    (coneInputsCap (t + 1) n gates).length = n + gates.length ∧
    (∀ c ∈ coneInputsCap (t + 1) n gates, c.Nodup ∧ c.length ≤ t + 1 ∧ ∀ i ∈ c, i < n) := by
  induction gates using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [coneInputsCap], fun c hc => ?_⟩
    simp only [coneInputsCap, List.foldl_nil, List.mem_map, List.mem_range] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    exact ⟨List.nodup_singleton i, by simp, fun j hj => List.mem_singleton.mp hj ▸ hi⟩
  | append_singleton gates g ih =>
    obtain ⟨hlen, hprops⟩ := ih
    rw [coneInputsCap_append_singleton]
    set tbl := coneInputsCap (t + 1) n gates
    set cone := g.2.foldl (fun acc w => unionCap (t + 1) acc (tbl.getD w [])) []
    obtain ⟨hc_nodup, hc_len, hc_lt, -⟩ := foldl_unionCap_props (t := t) tbl g.2 []
      List.nodup_nil (Nat.zero_le _) (fun _ hi => by cases hi)
      (fun c hc => (hprops c hc).2.2)
    refine ⟨by simp [hlen, Nat.add_assoc], fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact hprops c hc
    · rw [List.mem_singleton.mp hc]
      exact ⟨hc_nodup, hc_len, hc_lt⟩

/-- Length, `Nodup`, cap `≤ 3`, and input-index bounds for `coneInputs`. -/
theorem coneInputs_basic (n : ℕ) (gates : List (Boolean.Op × List ℕ)) :
    (coneInputs n gates).length = n + gates.length ∧
    (∀ c ∈ coneInputs n gates, c.Nodup ∧ c.length ≤ 3 ∧ ∀ i ∈ c, i < n) :=
  coneInputsCap_basic 2 n gates

/-- On a well-formed gate list, every wire `w` whose `(t + 1)`-capped backward cone has length
`≤ t` depends only on the input bits listed in `(coneInputsCap (t + 1) n gates).getD w []`. -/
private theorem evalOutput_eq_of_coneInputsCap {t n : ℕ} {gates : List (Boolean.Op × List ℕ)}
    (hcode : Program.IsCodeFrom Boolean.signature n 0 gates)
    {x x' : List Bool} (hx : x.length = n) (hx' : x'.length = n)
    {w : ℕ} (hw : w < n + gates.length)
    (hlen : ((coneInputsCap (t + 1) n gates).getD w []).length ≤ t)
    (hagree : ∀ i ∈ (coneInputsCap (t + 1) n gates).getD w [],
      x.getD i false = x'.getD i false) :
    evalOutput x gates w = evalOutput x' gates w := by
  induction gates using List.reverseRecOn generalizing w with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hw
    have hcone : (coneInputsCap (t + 1) n []).getD w [] = [w] :=
      List.getD_map_range (fun i => [i]) [] hw
    rw [hcone] at hagree
    simp only [evalOutput]
    exact hagree w List.mem_cons_self
  | append_singleton gates g ih =>
    rw [Program.isCodeFrom_append] at hcode
    obtain ⟨hcode_prev, hcode_g⟩ := hcode
    simp only [Nat.zero_add] at hcode_g
    obtain ⟨⟨harity, hwires_lt⟩, -⟩ := hcode_g
    obtain ⟨hlen_tbl, hprops_tbl⟩ := coneInputsCap_basic t n gates
    rw [coneInputsCap_append_singleton] at hlen hagree
    set tbl := coneInputsCap (t + 1) n gates
    set cone := g.2.foldl (fun acc u => unionCap (t + 1) acc (tbl.getD u [])) []
    obtain ⟨-, -, -, hc_mem⟩ := foldl_unionCap_props (t := t) tbl g.2 []
      List.nodup_nil (Nat.zero_le _) (fun _ hi => by cases hi)
      (fun c hc => (hprops_tbl c hc).2.2)
    have hlen_eval (y : List Bool) (hy : y.length = n) :
        (evalCode Boolean.interpretation false y gates).length = n + gates.length := by
      rw [length_evalCode, hy]
    by_cases hw_old : w < n + gates.length
    · have hget_tbl : (tbl ++ [cone]).getD w [] = tbl.getD w [] :=
        List.getD_append _ _ _ _ (by omega)
      rw [hget_tbl] at hlen hagree
      unfold evalOutput
      have hxl : (evalCode Boolean.interpretation false x gates).length = n + gates.length :=
        hlen_eval x hx
      have hx'l : (evalCode Boolean.interpretation false x' gates).length = n + gates.length :=
        hlen_eval x' hx'
      rw [evalCode_append_singleton, evalCode_append_singleton,
        List.getD_append _ _ _ _ (hxl.symm ▸ hw_old),
        List.getD_append _ _ _ _ (hx'l.symm ▸ hw_old)]
      exact ih hcode_prev hw_old hlen hagree
    · have hw_eq : w = n + gates.length := by
        simp only [List.length_append, List.length_singleton] at hw
        omega
      subst hw_eq
      have hget_last : (tbl ++ [cone]).getD (n + gates.length) [] = cone := by
        rw [List.getD_append_right _ _ _ _ (by omega)]
        simp [hlen_tbl]
      rw [hget_last] at hlen hagree
      unfold evalOutput
      rw [evalCode_append_singleton, evalCode_append_singleton,
        List.getD_append_right _ _ _ _ (by rw [hlen_eval x hx]),
        List.getD_append_right _ _ _ _ (by rw [hlen_eval x' hx']),
        hlen_eval x hx, hlen_eval x' hx', Nat.sub_self, List.getD_cons_zero, List.getD_cons_zero]
      congr 1
      funext a
      have ha : a.val < g.2.length := by
        rw [harity]
        exact a.isLt
      have hw_in : g.2[a.val] ∈ g.2 := List.getElem_mem ha
      have hlt_u : g.2[a.val] < n + gates.length := hwires_lt _ hw_in
      have hsub : ∀ i ∈ tbl.getD g.2[a.val] [], i ∈ cone := hc_mem hlen _ hw_in
      have hnodup_u : (tbl.getD g.2[a.val] []).Nodup := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact (hprops_tbl _ (List.getElem_mem (by omega))).1
      have hlen_u : (tbl.getD g.2[a.val] []).length ≤ t :=
        (length_le_of_nodup_subset hnodup_u hsub).trans hlen
      rw [List.getElem?_eq_getElem ha]
      simp only [Option.elim_some]
      exact ih hcode_prev hlt_u hlen_u fun i hi => hagree i (hsub i hi)

/-- On a well-formed gate list, every wire `w` whose capped backward cone has length `≤ 2`
depends only on the input bits listed in `(coneInputs n gates).getD w []`. -/
theorem evalOutput_eq_of_coneInputs {n : ℕ} {gates : List (Boolean.Op × List ℕ)}
    (hcode : Program.IsCodeFrom Boolean.signature n 0 gates)
    {x x' : List Bool} (hx : x.length = n) (hx' : x'.length = n)
    {w : ℕ} (hw : w < n + gates.length)
    (hlen : ((coneInputs n gates).getD w []).length ≤ 2)
    (hagree : ∀ i ∈ (coneInputs n gates).getD w [], x.getD i false = x'.getD i false) :
    evalOutput x gates w = evalOutput x' gates w :=
  evalOutput_eq_of_coneInputsCap (t := 2) hcode hx hx' hw hlen hagree

/-- Every admitted `IsKLocal t` circuit is semantically `t`-local: each output bit `j` depends on a
set of at most `t` input coordinates. -/
theorem RangeAvoidanceInstance.dependsOn_of_isKLocal {t : ℕ} (a : RangeAvoidanceInstance)
    (ht : a.val.IsKLocal t) (j : Fin a.val.outputLen) :
    ∃ S : Finset (Fin a.val.inputLen), S.card ≤ t ∧
      DependsOn
        (fun x : BitString a.val.inputLen =>
          (evalCircuitOutputs a.val.code (List.ofFn x)).getD j.val false) S := by
  have hof := Circuit.isSome_ofCode_iff.mp a.property.2
  obtain ⟨hcode, hout_len, hout_lt⟩ := hof
  have hj_lt : j.val < a.val.code.2.length := by omega
  set o := a.val.code.2[j.val]
  have ho_mem : o ∈ a.val.code.2 := List.getElem_mem hj_lt
  have ho_lt : o < a.val.inputLen + a.val.code.1.length := hout_lt o ho_mem
  have hcone_len :
      ((coneInputsCap (t + 1) a.val.inputLen a.val.code.1).getD o []).length ≤ t :=
    ht o ho_mem
  obtain ⟨hlen_tbl, hprops_tbl⟩ := coneInputsCap_basic t a.val.inputLen a.val.code.1
  have hcone_props :=
    hprops_tbl ((coneInputsCap (t + 1) a.val.inputLen a.val.code.1).getD o []) (by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem (by omega))
  let S : Finset (Fin a.val.inputLen) :=
    Finset.univ.filter fun i =>
      i.val ∈ (coneInputsCap (t + 1) a.val.inputLen a.val.code.1).getD o []
  refine ⟨S, ?_, fun x x' hxx => ?_⟩
  · have hcard_le : S.card ≤
        ((coneInputsCap (t + 1) a.val.inputLen a.val.code.1).getD o []).length := by
      have hinj : Function.Injective (Fin.val : Fin a.val.inputLen → ℕ) := Fin.val_injective
      calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S hinj).symm
        _ ≤ ((coneInputsCap (t + 1) a.val.inputLen a.val.code.1).getD o []).toFinset.card := by
            refine Finset.card_le_card fun k hk => ?_
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
            exact List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
        _ ≤ ((coneInputsCap (t + 1) a.val.inputLen a.val.code.1).getD o []).length :=
            List.toFinset_card_le _
    exact hcard_le.trans hcone_len
  · have heval_getD (y : BitString a.val.inputLen) :
        (evalCircuitOutputs a.val.code (List.ofFn y)).getD j.val false =
          evalOutput (List.ofFn y) a.val.code.1 o := by
      rw [a.evalCircuitOutputs_eq_toCircuit, List.getD_ofFn_of_lt _ j.isLt,
        Circuit.eval_eq_evalOutput]
      have hc := a.code_toCircuit
      have h1 : a.toCircuit.code.1 = a.val.code.1 := congrArg Prod.fst hc
      have h2' : (a.toCircuit.outputs j).toNat = o := by
        have hget := congrArg (fun p => p.2[j.val]?) hc
        simp only [Circuit.code, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
          List.getElem?_eq_getElem hj_lt, Option.some.injEq] at hget
        exact hget
      rw [h1, h2']
    dsimp only
    rw [heval_getD x, heval_getD x']
    refine evalOutput_eq_of_coneInputsCap hcode List.length_ofFn List.length_ofFn ho_lt hcone_len
      fun i hi => ?_
    have hi_lt : i < a.val.inputLen := hcone_props.2.2 i hi
    have hiS : (⟨i, hi_lt⟩ : Fin a.val.inputLen) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [List.getD_ofFn_of_lt _ hi_lt, List.getD_ofFn_of_lt _ hi_lt]
    exact hxx ⟨i, hi_lt⟩ hiS

end Cslib.Complexity
