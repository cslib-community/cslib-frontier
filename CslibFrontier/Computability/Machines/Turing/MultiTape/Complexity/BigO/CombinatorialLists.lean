/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial list enumerators and `linearPolyBox` combinators

Reusable deterministic multi-tape Turing machine (`ComputableInOWithOutput` / `linearPolyBox`)
combinators for combinatorial list operations:

* `nodup_allMasks`: duplicate-freeness of `allMasks`;
* `sublistsOfLen`: iterative `k`-sublist enumeration via `iterFlatMap` with exact length,
  duplicate-freeness, predicate-count, and `linearPolyBox` certificates;
* `allBaseTuples`: iterative enumeration of all `len`-tuples over `{0, …, base - 1}`;
* `computableInO_streamLength_box`, `computableInO_cartProd_box`, `computableInO_listFoldl_box`:
  `linearPolyBox` streaming list length, mapped Cartesian product, and left fold.

## Main definitions

* `Turing.MultiTapeTM.sublistsStep`, `Turing.MultiTapeTM.sublistsOfLen`: iterative `k`-sublist
  enumerator.
* `Turing.MultiTapeTM.allBaseTuples`: all `len`-tuples over `{0, …, base - 1}`.

## Main results

* `Turing.MultiTapeTM.nodup_allMasks`: `(allMasks b).Nodup`.
* `Turing.MultiTapeTM.length_sublistsOfLen`, `Turing.MultiTapeTM.mem_sublistsOfLen_spec`,
  `Turing.MultiTapeTM.nodup_sublistsOfLen_toFinset`, `Turing.MultiTapeTM.countP_all_sublistsOfLen`,
  `Turing.MultiTapeTM.computableInO_sublistsOfLen_box`: correctness and `linearPolyBox` certificate
  for `sublistsOfLen`.
* `Turing.MultiTapeTM.length_allBaseTuples`, `Turing.MultiTapeTM.mem_allBaseTuples_iff`,
  `Turing.MultiTapeTM.nodup_allBaseTuples`, `Turing.MultiTapeTM.computableInO_allBaseTuples_box`:
  correctness and `linearPolyBox` certificate for `allBaseTuples`.
* `Turing.MultiTapeTM.computableInO_streamLength_box`,
  `Turing.MultiTapeTM.computableInO_cartProd_box`,
  `Turing.MultiTapeTM.computableInO_listFoldl_box`,
  `Turing.MultiTapeTM.computableInO_pickIndexed_box`,
  `Turing.MultiTapeTM.computableInO_of_polyTime_box`,
  `Turing.MultiTapeTM.computableInO_allMasks_box`,
  `Turing.MultiTapeTM.linearPolyBox_comp_weaken`,
  `Turing.MultiTapeTM.linearPolyBox_pow_width_add_weaken`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.collapse_linearPolyBox_pow_width`: `linearPolyBox`
  streaming list combinators and width/composition weakenings.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.BitString ComputableInPolyTime

/-! ### 1. General `linearPolyBox` and list-iteration helpers -/

/-- Monotonicity of a symmetric `linearPolyBox` certificate in its width parameter `W`. -/
theorem ComputableInOWithOutput.weaken_linearPolyBox_width {ι α : Type}
    {encIn : ι ↪ List Bool} {encOut : α ↪ List Bool}
    {f : ι → α} {E N W₁ W₂ : ι → ℕ} {d : ℕ}
    (hf : ComputableInOWithOutput f encIn encOut
      (fun q => linearPolyBox (E q) (N q) (W₁ q) d)
      (fun q => linearPolyBox (E q) (N q) (W₁ q) d))
    (hW : ∀ q, W₁ q ≤ W₂ q) :
    ComputableInOWithOutput f encIn encOut
      (fun q => linearPolyBox (E q) (N q) (W₂ q) d)
      (fun q => linearPolyBox (E q) (N q) (W₂ q) d) :=
  hf.weaken
    (BigOLe.of_le fun q => linearPolyBox_mono le_rfl le_rfl (hW q) le_rfl)
    (BigOLe.of_le fun q => linearPolyBox_mono le_rfl le_rfl (hW q) le_rfl)

/-- `allMasks b` is duplicate-free. -/
theorem nodup_allMasks (b : ℕ) : (allMasks b).Nodup := by
  rw [allMasks_eq]
  exact List.nodup_range.map_on fun a ha c hc hab => by
    have ha' : a < 2 ^ b := List.mem_range.mp ha
    have hc' : c < 2 ^ b := List.mem_range.mp hc
    exact Nat.eq_of_testBit_eq fun j => by
      by_cases hj : j < b
      · have := congrArg (fun l => l.getD j false) hab
        simpa [lowBits, List.getD_eq_getElem?_getD, hj] using this
      · rw [Nat.testBit_lt_two_pow (ha'.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (hc'.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- Iterating a `flatMap` distributes over list append. -/
theorem flatMap_iterate_append {α : Type*} (f : α → List α) (k : ℕ) (l₁ l₂ : List α) :
    (fun L : List α => L.flatMap f)^[k] (l₁ ++ l₂) =
      ((fun L : List α => L.flatMap f)^[k] l₁) ++ ((fun L : List α => L.flatMap f)^[k] l₂) := by
  induction k generalizing l₁ l₂ with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, List.flatMap_append]
    exact ih _ _

/-- Iterating a `flatMap` on the empty list stays empty. -/
theorem flatMap_iterate_nil {α : Type*} (f : α → List α) (k : ℕ) :
    (fun L : List α => L.flatMap f)^[k] [] = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply, ih]

/-! ### 2. Iterative `k`-sublist enumeration (`sublistsOfLen`) -/

/-- One `flatMap` step of iterative `k`-sublist generation on `(remaining, tail, picked)`. -/
@[expose] def sublistsStep : ℕ × List ℕ × List ℕ → List (ℕ × List ℕ × List ℕ)
  | (0, _, picked) => [(0, [], picked)]
  | (r + 1, tail, picked) =>
    (List.range tail.length).map fun idx =>
      (r, tail.drop (idx + 1), tail.getD idx 0 :: picked)

/-- Iterative `k`-sublist enumeration matching `List.sublistsLen k xs` (up to element reversal),
designed for direct `linearPolyBox` `MultiTapeTM` certification via `iterFlatMap`. -/
@[expose] def sublistsOfLen (k : ℕ) (xs : List ℕ) : List (List ℕ) :=
  ((fun L : List (ℕ × List ℕ × List ℕ) => L.flatMap sublistsStep)^[k] [(k, xs, [])]).map
    fun (_, _, picked) => picked

private theorem sublistsStep_iter_zero (k : ℕ) (xs mon : List ℕ) :
    ((fun L => L.flatMap sublistsStep)^[k] [(0, xs, mon)]).map (·.2.2) = [mon] := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [Function.iterate_succ_apply]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, sublistsStep]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      simpa [sublistsStep] using ih

private theorem sublistsStep_iter_succ_cons (k d a : ℕ) (rest mon : List ℕ) :
    (fun L => L.flatMap sublistsStep)^[k + 1] [(d + 1, a :: rest, mon)] =
      ((fun L => L.flatMap sublistsStep)^[k] [(d, rest, a :: mon)]) ++
        ((fun L => L.flatMap sublistsStep)^[k + 1] [(d + 1, rest, mon)]) := by
  rw [Function.iterate_succ_apply (n := k), Function.iterate_succ_apply (n := k)]
  have h1 : [(d + 1, a :: rest, mon)].flatMap sublistsStep =
      [(d, rest, a :: mon)] ++ [(d + 1, rest, mon)].flatMap sublistsStep := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, sublistsStep,
      List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
      List.drop_succ_cons, List.drop_zero, List.getD_cons_zero, List.getD_cons_succ,
      List.singleton_append]
  rw [h1, flatMap_iterate_append]

private theorem sublistsStep_iter_succ_nil (k d : ℕ) (mon : List ℕ) :
    (fun L => L.flatMap sublistsStep)^[k + 1] [(d + 1, [], mon)] = [] := by
  rw [Function.iterate_succ_apply]
  simpa [sublistsStep] using flatMap_iterate_nil sublistsStep k

/-- Iterating `sublistsStep` from a non-empty suffix `mon` appends `mon` to every picked sublist. -/
theorem sublistsStep_iter_map_append (xs : List ℕ) :
    ∀ (k d : ℕ) (mon : List ℕ), d ≤ k →
      ((fun L => L.flatMap sublistsStep)^[k] [(d, xs, mon)]).map (fun (_, _, picked) => picked) =
        (((fun L => L.flatMap sublistsStep)^[k] [(d, xs, [])]).map
          (fun (_, _, picked) => picked)).map (· ++ mon) := by
  induction xs with
  | nil =>
    intro k d mon hdk
    cases d with
    | zero => simp [sublistsStep_iter_zero]
    | succ d =>
      cases k with
      | zero => omega
      | succ k => simp [sublistsStep_iter_succ_nil]
  | cons a rest ih =>
    intro k d mon hdk
    cases d with
    | zero => simp [sublistsStep_iter_zero]
    | succ d =>
      cases k with
      | zero => omega
      | succ k =>
        rw [sublistsStep_iter_succ_cons, sublistsStep_iter_succ_cons, List.map_append,
          List.map_append, List.map_append]
        congr 1
        · rw [ih k d (a :: mon) (by omega), ih k d [a] (by omega),
            List.map_map (g := (· ++ mon))]
          exact List.map_congr_left fun s _ => by simp [List.append_assoc]
        · exact ih (k + 1) (d + 1) mon hdk

/-- Running `sublistsStep` for `m ≥ d` steps produces the same picked lists as `sublistsOfLen d`. -/
theorem sublistsStep_iter_extra (xs : List ℕ) (m d : ℕ) (hdm : d ≤ m) :
    ((fun L => L.flatMap sublistsStep)^[m] [(d, xs, [])]).map (fun (_, _, picked) => picked) =
      sublistsOfLen d xs := by
  have htail : ∀ (r : ℕ) (L : List (ℕ × List ℕ × List ℕ)),
      (∀ x ∈ L, x.1 = 0) →
      ((fun M => M.flatMap sublistsStep)^[r] L).map (·.2.2) = L.map (·.2.2) := by
    intro r
    induction r with
    | zero => intro L _; rfl
    | succ r ihr =>
      intro L hL
      rw [Function.iterate_succ_apply]
      have hstep0 : L.flatMap sublistsStep = L.map fun x => (0, [], x.2.2) := by
        induction L with
        | nil => rfl
        | cons x L ihL =>
          rcases x with ⟨rx, xtl, xpicked⟩
          have hx0 : rx = 0 := hL (rx, xtl, xpicked) List.mem_cons_self
          subst hx0
          simp only [List.flatMap_cons, List.map_cons, sublistsStep, List.singleton_append]
          exact congrArg _ (ihL fun y hy => hL y (List.mem_cons_of_mem _ hy))
      rw [hstep0, ihr _ (by simp), List.map_map]
      rfl
  have hzero : ∀ (t : ℕ) (L : List (ℕ × List ℕ × List ℕ)),
      (∀ x ∈ L, x.1 ≤ t) →
      ∀ x ∈ (fun M => M.flatMap sublistsStep)^[t] L, x.1 = 0 := by
    intro t
    induction t with
    | zero => intro L hL x hx; exact Nat.le_zero.mp (hL x hx)
    | succ t iht =>
      intro L hL x hx
      rw [Function.iterate_succ_apply] at hx
      refine iht _ (fun y hy => ?_) x hx
      obtain ⟨⟨rz, ztl, zpicked⟩, hz, hyz⟩ := List.mem_flatMap.mp hy
      have hzle : rz ≤ t + 1 := hL (rz, ztl, zpicked) hz
      cases rz with
      | zero =>
        simp only [sublistsStep, List.mem_singleton] at hyz
        subst hyz
        omega
      | succ r =>
        simp only [sublistsStep, List.mem_map, List.mem_range] at hyz
        rcases hyz with ⟨_, _, rfl⟩
        omega
  obtain ⟨gap, hgap⟩ := Nat.exists_eq_add_of_le hdm
  rw [hgap, Nat.add_comm, Function.iterate_add_apply]
  exact htail gap _ (hzero d _ (by simp))

private theorem sublistsStep_iter_length (xs : List ℕ) :
    ∀ (r : ℕ) (mon : List ℕ) (t : ℕ), t ≤ r →
      ((fun L => L.flatMap sublistsStep)^[t] [(r, xs, mon)]).length = xs.length.choose t := by
  induction xs with
  | nil =>
    intro r mon t ht
    cases t with
    | zero => simp
    | succ t =>
      cases r with
      | zero => omega
      | succ r => simp [sublistsStep_iter_succ_nil]
  | cons a rest ih =>
    intro r mon t ht
    cases t with
    | zero => simp
    | succ t =>
      cases r with
      | zero => omega
      | succ r =>
        rw [sublistsStep_iter_succ_cons, List.length_append, ih r (a :: mon) t (by omega),
          ih (r + 1) mon (t + 1) ht, List.length_cons, Nat.choose_succ_succ]

/-- Exact number of `k`-sublists produced by `sublistsOfLen k xs`: `xs.length.choose k`. -/
@[simp, scoped grind =]
theorem length_sublistsOfLen (k : ℕ) (xs : List ℕ) :
    (sublistsOfLen k xs).length = xs.length.choose k := by
  simpa [sublistsOfLen] using sublistsStep_iter_length xs k [] k le_rfl

/-- Every sublist in `sublistsOfLen k xs` has length `k` and elements drawn from `xs`. -/
theorem mem_sublistsOfLen_spec {k : ℕ} {xs s : List ℕ} (hs : s ∈ sublistsOfLen k xs) :
    s.length = k ∧ ∀ i ∈ s, i ∈ xs := by
  have hgen : ∀ (xs : List ℕ) (m d : ℕ) (mon : List ℕ), d ≤ m →
      ∀ st ∈ (fun L => L.flatMap sublistsStep)^[m] [(d, xs, mon)],
        st.2.2.length = d + mon.length ∧ ∀ i ∈ st.2.2, i ∈ xs ∨ i ∈ mon := by
    intro xs
    induction xs with
    | nil =>
      intro m d mon hdm st hst
      cases d with
      | zero =>
        have hmem : st.2.2 ∈ [mon] :=
          sublistsStep_iter_zero m [] mon ▸ List.mem_map_of_mem hst
        simp only [List.mem_singleton] at hmem
        exact ⟨by simp [hmem], fun i hi => Or.inr (hmem ▸ hi)⟩
      | succ d =>
        cases m with
        | zero => omega
        | succ m => simp [sublistsStep_iter_succ_nil] at hst
    | cons a rest ih =>
      intro m d mon hdm st hst
      cases d with
      | zero =>
        have hmem : st.2.2 ∈ [mon] :=
          sublistsStep_iter_zero m (a :: rest) mon ▸ List.mem_map_of_mem hst
        simp only [List.mem_singleton] at hmem
        exact ⟨by simp [hmem], fun i hi => Or.inr (hmem ▸ hi)⟩
      | succ d =>
        cases m with
        | zero => omega
        | succ m =>
          rw [sublistsStep_iter_succ_cons, List.mem_append] at hst
          rcases hst with h1 | h2
          · obtain ⟨hl, hsub⟩ := ih m d (a :: mon) (by omega) st h1
            refine ⟨by simp [hl]; omega, fun i hi => ?_⟩
            rcases hsub i hi with hr | hm
            · exact Or.inl (List.mem_cons_of_mem a hr)
            · exact (List.mem_cons.mp hm).elim (fun h => Or.inl (h ▸ List.mem_cons_self)) Or.inr
          · obtain ⟨hl, hsub⟩ := ih (m + 1) (d + 1) mon hdm st h2
            exact ⟨hl, fun i hi => (hsub i hi).imp (List.mem_cons_of_mem a) id⟩
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hl, hsub⟩ := hgen xs k k [] le_rfl st hst
  exact ⟨by simpa using hl, fun i hi => (hsub i hi).resolve_right (by simp)⟩

private theorem nodup_sublistsStep_zero (m : ℕ) (xs mon : List ℕ) (hmn : mon.Nodup) :
    (∀ st ∈ (fun L => L.flatMap sublistsStep)^[m] [(0, xs, mon)], st.2.2.Nodup) ∧
      (((fun L => L.flatMap sublistsStep)^[m] [(0, xs, mon)]).map fun st =>
        st.2.2.toFinset).Nodup := by
  have hmap : ((fun L => L.flatMap sublistsStep)^[m] [(0, xs, mon)]).map (·.2.2) = [mon] :=
    sublistsStep_iter_zero m xs mon
  refine ⟨fun st hst => ?_, ?_⟩
  · have : st.2.2 ∈ [mon] := hmap ▸ List.mem_map_of_mem hst
    exact (List.mem_singleton.mp this) ▸ hmn
  · have : (((fun L => L.flatMap sublistsStep)^[m] [(0, xs, mon)]).map fun st =>
        st.2.2.toFinset) = [mon.toFinset] := by
      rw [show (fun st : ℕ × List ℕ × List ℕ => st.2.2.toFinset) = List.toFinset ∘ (·.2.2) from rfl,
        ← List.map_map, hmap]
      rfl
    rw [this]
    exact List.nodup_singleton _

/-- If `xs` has no duplicates, then every sublist in `sublistsOfLen k xs` is duplicate-free, and
distinct entries have distinct `Finset` images. -/
theorem nodup_sublistsOfLen_toFinset {k : ℕ} {xs : List ℕ} (hnd : xs.Nodup) :
    (∀ s ∈ sublistsOfLen k xs, s.Nodup) ∧ ((sublistsOfLen k xs).map List.toFinset).Nodup := by
  have hgen : ∀ (xs : List ℕ), xs.Nodup → ∀ (m d : ℕ) (mon : List ℕ), d ≤ m →
      mon.Nodup → (∀ i ∈ mon, i ∉ xs) →
      (∀ st ∈ (fun L => L.flatMap sublistsStep)^[m] [(d, xs, mon)], st.2.2.Nodup) ∧
        (((fun L => L.flatMap sublistsStep)^[m] [(d, xs, mon)]).map fun st =>
          st.2.2.toFinset).Nodup := by
    intro xs hxs
    induction xs with
    | nil =>
      intro m d mon hdm hmn _
      cases d with
      | zero => exact nodup_sublistsStep_zero m [] mon hmn
      | succ d =>
        cases m with
        | zero => omega
        | succ m => simp [sublistsStep_iter_succ_nil]
    | cons a rest ih =>
      intro m d mon hdm hmn hdisj
      rw [List.nodup_cons] at hxs
      cases d with
      | zero => exact nodup_sublistsStep_zero m (a :: rest) mon hmn
      | succ d =>
        cases m with
        | zero => omega
        | succ m =>
          have ha_not_mon : a ∉ mon := fun ha => hdisj a ha List.mem_cons_self
          have hdisj_l : ∀ i ∈ a :: mon, i ∉ rest := fun i hi =>
            (List.mem_cons.mp hi).elim (fun h => h ▸ hxs.1) fun hi' hr =>
              hdisj i hi' (List.mem_cons_of_mem a hr)
          have hdisj_r : ∀ i ∈ mon, i ∉ rest := fun i hi hr =>
            hdisj i hi (List.mem_cons_of_mem a hr)
          obtain ⟨h1_nd, h1_fs⟩ := ih hxs.2 m d (a :: mon) (by omega)
            (List.nodup_cons.mpr ⟨ha_not_mon, hmn⟩) hdisj_l
          obtain ⟨h2_nd, h2_fs⟩ := ih hxs.2 (m + 1) (d + 1) mon hdm hmn hdisj_r
          rw [sublistsStep_iter_succ_cons]
          refine ⟨fun st hst => (List.mem_append.mp hst).elim (h1_nd st) (h2_nd st), ?_⟩
          rw [List.map_append, List.nodup_append]
          refine ⟨h1_fs, h2_fs, fun S hS1 S' hS2 heq => ?_⟩
          subst heq
          obtain ⟨st1, hst1, rfl⟩ := List.mem_map.mp hS1
          obtain ⟨st2, hst2, hS2eq⟩ := List.mem_map.mp hS2
          have h1_mem : a ∈ st1.2.2 := by
            have hmem := List.mem_map_of_mem (f := (·.2.2)) hst1
            rw [sublistsStep_iter_map_append rest m d (a :: mon) (by omega), List.mem_map] at hmem
            rcases hmem with ⟨pre, _, hpre⟩
            exact hpre ▸ List.mem_append_right pre List.mem_cons_self
          have h2_not : a ∉ st2.2.2 := by
            have hmem := List.mem_map_of_mem (f := (·.2.2)) hst2
            rw [sublistsStep_iter_map_append rest (m + 1) (d + 1) mon hdm,
              sublistsStep_iter_extra rest (m + 1) (d + 1) hdm, List.mem_map] at hmem
            rcases hmem with ⟨pre, hpre, hpre_eq⟩
            rw [← hpre_eq, List.mem_append]
            exact fun h => h.elim (fun h1 => hxs.1 ((mem_sublistsOfLen_spec hpre).2 a h1))
              ha_not_mon
          exact h2_not (List.mem_toFinset.mp (hS2eq ▸ List.mem_toFinset.mpr h1_mem))
  obtain ⟨h1, h2⟩ := hgen xs hnd k k [] le_rfl List.nodup_nil (by simp)
  exact ⟨fun s hs => by
      obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hs
      exact h1 st hst,
    by simpa [sublistsOfLen, List.map_map, Function.comp_def] using h2⟩

/-- The number of `k`-sublists of `xs` whose elements all satisfy `p` equals
`(xs.countP p).choose k`. -/
theorem countP_all_sublistsOfLen (p : ℕ → Bool) (k : ℕ) (xs : List ℕ) :
    ((sublistsOfLen k xs).countP (fun s => s.all p)) = (xs.countP p).choose k := by
  have hgen : ∀ (xs : List ℕ) (t d : ℕ), d ≤ t →
      (((fun L => L.flatMap sublistsStep)^[t] [(d, xs, [])]).map (·.2.2)).countP
          (fun s => s.all p) = (xs.countP p).choose d := by
    intro xs
    induction xs with
    | nil =>
      intro t d hdt
      cases d with
      | zero => rw [sublistsStep_iter_zero]; simp
      | succ d =>
        cases t with
        | zero => omega
        | succ t => simp [sublistsStep_iter_succ_nil]
    | cons a rest ih =>
      intro t d hdt
      cases d with
      | zero => rw [sublistsStep_iter_zero]; simp
      | succ d =>
        cases t with
        | zero => omega
        | succ t =>
          rw [sublistsStep_iter_succ_cons, List.map_append, List.countP_append,
            sublistsStep_iter_map_append rest t d [a] (by omega), List.countP_map,
            ih (t + 1) (d + 1) hdt]
          simp only [Function.comp_def, List.all_append, List.all_cons, List.all_nil,
            Bool.and_true, List.countP_cons]
          cases ha : p a
          · simp
          · simp only [Bool.and_true, ↓reduceIte]
            rw [ih t d (by omega), Nat.choose_succ_succ]
  exact hgen xs k k le_rfl

private theorem sublistsStep_iter_sublist (xs : List ℕ) (k : ℕ) :
    ∀ j ≤ k, ∀ st ∈ (fun M => M.flatMap sublistsStep)^[j] [(k, xs, [])],
      st.1 = k - j ∧ (st.2.2.reverse ++ st.2.1).Sublist xs := by
  intro j
  induction j with
  | zero =>
    intro _ st hst
    simp only [Function.iterate_zero_apply, List.mem_singleton] at hst
    subst hst
    exact ⟨by omega, by simp⟩
  | succ j ih =>
    intro hj st hst
    rw [Function.iterate_succ_apply'] at hst
    obtain ⟨⟨rp, ptl, ppicked⟩, hprev, hst'⟩ := List.mem_flatMap.mp hst
    obtain ⟨hp1, hsub⟩ := ih (by omega) (rp, ptl, ppicked) hprev
    have hpos : rp = (k - j - 1) + 1 := by omega
    subst hpos
    simp only [sublistsStep, List.mem_map, List.mem_range] at hst'
    rcases hst' with ⟨idx, hidx, rfl⟩
    have hget : ptl.getD idx 0 = ptl[idx] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    have hdrop : (ptl[idx] :: ptl.drop (idx + 1)).Sublist ptl :=
      (List.drop_eq_getElem_cons hidx).symm ▸ List.drop_sublist idx ptl
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, hget]
    exact ⟨by omega, (List.Sublist.append_left hdrop ppicked.reverse).trans hsub⟩

/-- `linearPolyBox` `MultiTapeTM` certificate for `sublistsOfLen`. -/
theorem computableInO_sublistsOfLen_box {ι : Type} {encIn : ι ↪ List Bool}
    {E N W : ι → ℕ} {dK dX : ℕ} {kFn : ι → ℕ} {xsFn : ι → List ℕ}
    (hk : ComputableInOWithOutput kFn encIn encNat
      (fun q => linearPolyBox (E q) (N q) (W q) dK)
      (fun q => linearPolyBox (E q) (N q) (W q) dK))
    (hxs : ComputableInOWithOutput xsFn encIn (encList encNat)
      (fun q => linearPolyBox (E q) (N q) (W q) dX)
      (fun q => linearPolyBox (E q) (N q) (W q) dX))
    (hk_le : kFn ≼ W)
    (hxs_sz : (fun q => (encList encNat (xsFn q)).length) ≼ W)
    (hN_bound : ∃ c, ∀ q j, j ≤ kFn q → (xsFn q).length.choose j ≤ c * (N q + 1)) :
    ∃ d, ComputableInOWithOutput (fun q => sublistsOfLen (kFn q) (xsFn q))
      encIn (encList (encList encNat))
      (fun q => linearPolyBox (E q) (N q) (W q) d)
      (fun q => linearPolyBox (E q) (N q) (W q) d) := by
  let encSt : (ℕ × List ℕ × List ℕ) ↪ List Bool :=
    encProd encNat (encProd (encList encNat) (encList encNat))
  have hstep : ComputableInPolyTime sublistsStep encSt (encList encSt) := by
    have hraw : ComputableInPolyTime
        (fun st : ℕ × List ℕ × List ℕ =>
          if decide (st.1 = 0) then [(0, ([] : List ℕ), st.2.2)]
          else (List.range st.2.1.length).map fun idx =>
            (st.1 - 1, st.2.1.drop (idx + 1), st.2.1.getD idx 0 :: st.2.2))
        encSt (encList encSt) := by polytime
    exact hraw.of_enc_eq fun ⟨r, tl, picked⟩ => by cases r <;> simp [sublistsStep]
  have hpair_sz : (fun q => (encProd encNat (encList encNat) (kFn q, xsFn q)).length) ≼ W := by
    have hksz := (BigOLe.of_le fun q => length_encNat_le_self (kFn q)).trans hk_le
    exact (BigOLe.of_le fun q => by enc_len).trans
      ((hksz.const_mul 2).add (hxs_sz.add (BigOLe.const 1 W)))
  obtain ⟨_, hinit⟩ := computableInO_comp_polyTime_box (computableInO_prod_box hk hxs)
    (by polytime : ComputableInPolyTime (fun p : ℕ × List ℕ => [(p.1, p.2, ([] : List ℕ))])
      (encProd encNat (encList encNat)) (encList encSt)) hpair_sz
  obtain ⟨cN, hcN⟩ := hN_bound; have ⟨cK, hcK⟩ := hk_le; obtain ⟨cX, hcX⟩ := hxs_sz
  have hbound_st : ∀ (q : ι) (j : ℕ), j ≤ kFn q →
      ∀ st ∈ (fun M => M.flatMap sublistsStep)^[j] [(kFn q, xsFn q, [])],
        (encSt st).length ≤ (2 * cK + 3 * cX + 4) * (W q + 1) := by
    intro q j hj st hst
    obtain ⟨hs1, hsub⟩ := sublistsStep_iter_sublist (xsFn q) (kFn q) j hj st hst
    have h1 : (encNat st.1).length ≤ kFn q := (length_encNat_le_self _).trans (by omega)
    have h2 := length_encList_sublist encNat ((List.sublist_append_right _ _).trans hsub)
    have h3 : (encList encNat st.2.2).length ≤ (encList encNat (xsFn q)).length :=
      (length_encList_reverse encNat st.2.2).symm ▸
        length_encList_sublist encNat ((List.sublist_append_left _ _).trans hsub)
    have := hcK q; have := hcX q
    have hlen : (encSt st).length ≤ 2 * (encNat st.1).length + 2 * (encList encNat st.2.1).length +
        (encList encNat st.2.2).length + 2 := by enc_len [encSt]
    nlinarith
  obtain ⟨_, hiter⟩ := computableInO_iterFlatMap_box hk hinit hstep hk_le
    ⟨max cN (2 * cK + 3 * cX + 4), fun q j hj =>
      ⟨(sublistsStep_iter_length (xsFn q) (kFn q) [] j hj).le.trans
        ((hcN q j hj).trans (Nat.mul_le_mul_right _ (le_max_left _ _))),
      fun st hst => (hbound_st q j hj st hst).trans
        (Nat.mul_le_mul_right _ (le_max_right _ _))⟩⟩
  exact computableInO_streamMap_box hiter
    (by polytime : ComputableInPolyTime (fun st : ℕ × List ℕ × List ℕ => st.2.2)
      encSt (encList encNat))
    ⟨cN, fun q => (sublistsStep_iter_length (xsFn q) (kFn q) [] (kFn q) le_rfl).le.trans
      (hcN q (kFn q) le_rfl)⟩
    ⟨2 * cK + 3 * cX + 4, fun q st hst => hbound_st q (kFn q) le_rfl st hst⟩

/-! ### 3. Base-`b` tuple enumeration (`allBaseTuples`) -/

private def baseTupleStep (st : ℕ × List ℕ) : List (ℕ × List ℕ) :=
  (List.range st.1).map fun d => (st.1, d :: st.2)

/-- All `len`-tuples over `{0, …, base - 1}` (exact length `base ^ len`). -/
def allBaseTuples (len base : ℕ) : List (List ℕ) :=
  ((fun L => L.flatMap baseTupleStep)^[len] [(base, [])]).map Prod.snd

@[simp, scoped grind =]
theorem length_allBaseTuples (len base : ℕ) : (allBaseTuples len base).length = base ^ len := by
  have hgen : ∀ k, ((fun L => L.flatMap baseTupleStep)^[k] [(base, [])]).length = base ^ k ∧
      ∀ st ∈ (fun L => L.flatMap baseTupleStep)^[k] [(base, [])], st.1 = base := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', List.length_flatMap]
      refine ⟨?_, fun st hst => ?_⟩
      · have hsum : (((fun L => L.flatMap baseTupleStep)^[k] [(base, [])]).map
            fun st => (baseTupleStep st).length).sum =
            (((fun L => L.flatMap baseTupleStep)^[k] [(base, [])]).map fun _ => base).sum :=
          congrArg List.sum (List.map_congr_left fun st hst => by
            simp [baseTupleStep, ih.2 st hst])
        rw [hsum, List.map_const', List.sum_replicate, smul_eq_mul, ih.1, pow_succ]
      · obtain ⟨prev, hprev, hst'⟩ := List.mem_flatMap.mp hst
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hst'
        exact ih.2 prev hprev
  simpa [allBaseTuples] using (hgen len).1

private theorem baseTupleStep_iter_mem (base : ℕ) : ∀ k (st : ℕ × List ℕ),
    st ∈ (fun L => L.flatMap baseTupleStep)^[k] [(base, [])] ↔
      st.1 = base ∧ st.2.length = k ∧ ∀ d ∈ st.2, d < base := by
  intro k
  induction k with
  | zero =>
    intro ⟨b, xs⟩
    simp only [Function.iterate_zero_apply, List.mem_singleton, Prod.mk.injEq,
      List.length_eq_zero_iff]
    exact ⟨fun ⟨h1, h2⟩ => by simp [h1, h2], fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
  | succ k ih =>
    intro ⟨b, xs⟩
    rw [Function.iterate_succ_apply', List.mem_flatMap]
    constructor
    · rintro ⟨prev, hprev, hst⟩
      obtain ⟨hb, hl, hlt⟩ := (ih prev).mp hprev
      simp only [baseTupleStep, List.mem_map, List.mem_range] at hst
      rcases hst with ⟨d, hd, hpair⟩
      injection hpair with hb' hxs
      subst hb'
      subst hxs
      exact ⟨hb, by simp [hl], fun u hu =>
        (List.mem_cons.mp hu).elim (fun h => h ▸ (hb ▸ hd)) (hlt u)⟩
    · rintro ⟨rfl, hlen, hlt⟩
      cases xs with
      | nil => simp at hlen
      | cons d rest =>
        refine ⟨(b, rest), (ih (b, rest)).mpr ⟨rfl,
          by simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen; exact hlen,
          fun u hu => hlt u (List.mem_cons_of_mem d hu)⟩, ?_⟩
        simp only [baseTupleStep, List.mem_map, List.mem_range]
        exact ⟨d, hlt d List.mem_cons_self, rfl⟩

/-- Every `len`-tuple with entries `< base` appears in `allBaseTuples len base`. -/
theorem mem_allBaseTuples_iff {len base : ℕ} {xs : List ℕ} :
    xs ∈ allBaseTuples len base ↔ xs.length = len ∧ ∀ d ∈ xs, d < base := by
  simp only [allBaseTuples, List.mem_map]
  constructor
  · rintro ⟨st, hst, rfl⟩
    exact ((baseTupleStep_iter_mem base len st).mp hst).2
  · rintro ⟨hl, hlt⟩
    exact ⟨(base, xs), (baseTupleStep_iter_mem base len (base, xs)).mpr ⟨rfl, hl, hlt⟩, rfl⟩

/-- `allBaseTuples len base` is duplicate-free. -/
theorem nodup_allBaseTuples (len base : ℕ) : (allBaseTuples len base).Nodup := by
  have hgen : ∀ k, ((fun L => L.flatMap baseTupleStep)^[k] [(base, [])]).Nodup ∧
      ∀ st ∈ (fun L => L.flatMap baseTupleStep)^[k] [(base, [])], st.1 = base := by
    intro k
    induction k with
    | zero => exact ⟨List.nodup_singleton _, fun st hst => by simp at hst; simp [hst]⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨List.nodup_flatMap.mpr ⟨fun st _ => List.nodup_range.map fun _ _ h => by
          injection h with _ h2
          injection h2,
        ih.1.imp_of_mem fun _ _ hne x hx1 hx2 => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1
          obtain ⟨_, _, h2⟩ := List.mem_map.mp hx2
          injection h2 with h1 htl
          injection htl with _ hrest
          exact hne (Prod.ext h1.symm hrest.symm)⟩, fun st hst => by
        obtain ⟨prev, hprev, hst'⟩ := List.mem_flatMap.mp hst
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hst'
        exact ih.2 prev hprev⟩
  exact (hgen len).1.map_on fun st₁ h1 st₂ h2 heq =>
    Prod.ext (((hgen len).2 st₁ h1).trans ((hgen len).2 st₂ h2).symm) heq

/-- Native `MultiTapeTM` `linearPolyBox` certificate for `allBaseTuples`. -/
theorem computableInO_allBaseTuples_box {ι : Type} {encIn : ι ↪ List Bool}
    {E N W : ι → ℕ} {dL dB : ℕ} {lenFn baseFn : ι → ℕ}
    (hlen : ComputableInOWithOutput lenFn encIn encNat
      (fun q => linearPolyBox (E q) (N q) (W q) dL)
      (fun q => linearPolyBox (E q) (N q) (W q) dL))
    (hbase : ComputableInOWithOutput baseFn encIn encUnary
      (fun q => linearPolyBox (E q) (N q) (W q) dB)
      (fun q => linearPolyBox (E q) (N q) (W q) dB))
    (hlen_le : lenFn ≼ W) (hbase_le : baseFn ≼ W)
    (hN_bound : ∃ c, ∀ q, (baseFn q) ^ (lenFn q) ≤ c * (N q + 1)) :
    ∃ d, ComputableInOWithOutput (fun q => allBaseTuples (lenFn q) (baseFn q))
      encIn (encList (encList encNat))
      (fun q => linearPolyBox (E q) (N q) (W q) d)
      (fun q => linearPolyBox (E q) (N q) (W q) d) := by
  let encSt := encProd encUnary (encList encNat)
  have hstep : ComputableInPolyTime baseTupleStep encSt (encList encSt) := by
    have hrange : ComputableInPolyTime (fun st : ℕ × List ℕ => List.range st.1)
        encSt (encList encNat) :=
      ((ComputableInPolyTime.map unary_to_binary).comp
        (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun _ =>
          congrArg (encList encNat) (by simp)
    exact ComputableInPolyTime.mapWithInput hrange (by polytime)
  obtain ⟨_, hinit⟩ := computableInO_comp_polyTime_box hbase
    (by polytime : ComputableInPolyTime (fun b : ℕ => [(b, ([] : List ℕ))])
      encUnary (encList encSt))
    (by simpa [encUnary_apply] using hbase_le)
  obtain ⟨cN, hcN⟩ := hN_bound
  have ⟨cL, hcL⟩ := hlen_le
  obtain ⟨cB, hcB⟩ := hbase_le
  let W2 : ι → ℕ := fun q => (W q + 1) ^ 2
  have hW_le : ∀ q, W q ≤ W2 q := fun q => by
    dsimp only [W2]
    nlinarith
  have hst_bound : ∀ q k, k ≤ lenFn q →
      ∀ st ∈ (fun L => L.flatMap baseTupleStep)^[k] [(baseFn q, [])],
        (encSt st).length ≤ 16 * (cL + cB + 1) ^ 2 * (W q + 1) ^ 2 := by
    intro q k hk st hst
    have hmem := (baseTupleStep_iter_mem (baseFn q) k st).mp hst
    have hl2 : (encList encNat st.2).length ≤ lenFn q * (2 * baseFn q + 1) :=
      length_encList_le_mul encNat (by omega) fun d hd =>
        (length_encNat_le_self d).trans (hmem.2.2 d hd).le
    have hlen_st : (encSt st).length ≤ 2 * baseFn q + 1 + (encList encNat st.2).length := by
      have hm1 := hmem.1
      enc_len [encSt]
    set C := (cL + cB + 1) * (W q + 1)
    have : lenFn q ≤ C := (hcL q).trans (Nat.mul_le_mul_right _ (by omega))
    have : baseFn q ≤ C := (hcB q).trans (Nat.mul_le_mul_right _ (by omega))
    have : 1 ≤ C := Nat.mul_pos (by omega) (Nat.succ_pos _)
    have hsq : C * C = (cL + cB + 1) ^ 2 * (W q + 1) ^ 2 := by
      dsimp only [C]
      ring
    nlinarith
  have hpow_le : ∀ q k, k ≤ lenFn q → (baseFn q) ^ k ≤ max 1 ((baseFn q) ^ (lenFn q)) := by
    intro q k hk
    rcases Nat.eq_zero_or_pos (baseFn q) with h0 | hpos
    · cases k <;> simp [h0]
    · exact (Nat.pow_le_pow_right hpos hk).trans (le_max_right _ _)
  obtain ⟨_, hiter⟩ := computableInO_iterFlatMap_box (hlen.weaken_linearPolyBox_width hW_le)
    (hinit.weaken_linearPolyBox_width hW_le) hstep (hlen_le.trans (BigOLe.of_le hW_le))
    ⟨max (cN + 1) (16 * (cL + cB + 1) ^ 2), fun q k hk => by
      have hlen_k : ((fun L => L.flatMap baseTupleStep)^[k] [(baseFn q, [])]).length =
          (baseFn q) ^ k := by simpa [allBaseTuples] using length_allBaseTuples k (baseFn q)
      refine ⟨hlen_k.le.trans ((hpow_le q k hk).trans ?_), fun st hst =>
        (hst_bound q k hk st hst).trans (Nat.mul_le_mul (le_max_right _ _) (Nat.le_succ _))⟩
      have := hcN q
      exact (max_le (by nlinarith) (this.trans (Nat.mul_le_mul_right _ (by omega)))).trans
        (Nat.mul_le_mul_right _ (le_max_left _ _))⟩
  obtain ⟨dM, hmap⟩ := computableInO_streamMap_box hiter (ComputableInPolyTime.snd encUnary _)
    ⟨cN + 1, fun q => by
      have hlen_f : ((fun L => L.flatMap baseTupleStep)^[lenFn q] [(baseFn q, [])]).length =
          (baseFn q) ^ (lenFn q) := by simpa [allBaseTuples] using length_allBaseTuples _ _
      exact hlen_f.le.trans ((hcN q).trans (Nat.mul_le_mul_right _ (by omega)))⟩
    ⟨16 * (cL + cB + 1) ^ 2, fun q st hst =>
      (hst_bound q (lenFn q) le_rfl st hst).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  have hcoll : (fun q => linearPolyBox (E q) (N q) (W2 q) dM) ≼
      fun q => linearPolyBox (E q) (N q) (W q) (2 * dM) :=
    BigOLe.linearPolyBox_of_pow_width BigOLe.linearPolyBox_base (BigOLe.refl N)
      (BigOLe.refl W2) le_rfl
  exact ⟨2 * dM, hmap.weaken hcoll hcoll⟩

/-! ### 4. Streaming list length, Cartesian product, and left fold -/

/-- Element indexing of a mapped Cartesian product `as.flatMap (fun a => bs.map (f (a, ·)))`. -/
theorem getElem_cartProd {α β γ : Type*} (f : α × β → γ) (as : List α) (bs : List β)
    (k : ℕ) (hk : k < as.length * bs.length) :
    (as.flatMap fun a => bs.map fun b => f (a, b))[k]'(by simpa [List.length_flatMap] using hk) =
      f (as[k / bs.length]'((Nat.div_lt_iff_lt_mul
          (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk)).mpr hk),
        bs[k % bs.length]'(Nat.mod_lt k
          (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk))) := by
  induction as generalizing k with
  | nil => simp at hk
  | cons a as iha =>
    have hbs_pos : 0 < bs.length := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk
    change (bs.map (fun b => f (a, b)) ++ as.flatMap fun a => bs.map fun b => f (a, b))[k]'_ = _
    by_cases hkb : k < bs.length
    · rw [List.getElem_append_left (by simpa using hkb), List.getElem_map]
      simp [Nat.div_eq_of_lt hkb, Nat.mod_eq_of_lt hkb]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hkb)]
      have hk' : k - bs.length < as.length * bs.length := by
        simp only [List.length_cons, Nat.succ_mul] at hk
        omega
      have hdiv_s : k / bs.length = (k - bs.length) / bs.length + 1 :=
        Nat.div_eq_sub_div hbs_pos (Nat.le_of_not_lt hkb)
      simpa [List.length_map, hdiv_s, Nat.mod_eq_sub_mod (Nat.le_of_not_lt hkb)] using
        iha (k - bs.length) hk'

/-- Native `MultiTapeTM` `linearPolyBox` certificate for the length of a streamed list. -/
theorem computableInO_streamLength_box {ι α : Type} {encIn : ι ↪ List Bool}
    {encA : α ↪ List Bool} {E N W : ι → ℕ} {dL : ℕ} {L : ι → List α}
    (hL : ComputableInOWithOutput L encIn (encList encA)
      (fun x => linearPolyBox (E x) (N x) (W x) dL)
      (fun x => linearPolyBox (E x) (N x) (W x) dL))
    (hNsz : (fun x => (N x).size) ≼ W)
    (hL_len : (fun x => (L x).length) ≼ N)
    (hL_mem : ∃ c, ∀ x, ∀ a ∈ L x, (encA a).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput (fun x => (L x).length) encIn encNat
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨_, h1⟩ := computableInO_streamMap_box hL (const (encOut := encNat) (1 : ℕ)) hL_len hL_mem
  obtain ⟨d2, h2⟩ := computableInO_streamSum_box h1 (by simpa using hL_len)
    (BigOLe.size_of_le_bound (by simpa using hL_len) hNsz)
    ⟨(encNat 1).length, fun x a ha => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩
  exact ⟨d2, h2.of_enc_eq fun x => congrArg encNat (by simp)⟩

/-- Native `MultiTapeTM` `linearPolyBox` certificate for mapped Cartesian products of lists. -/
theorem computableInO_cartProd_box {ι α β γ : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {N W : ι → ℕ} {d1 d2 : ℕ} (dfltA : α) (dfltB : β)
    {L1 : ι → List α} {L2 : ι → List β} {f : α × β → γ}
    (h1 : ComputableInOWithOutput L1 encIn (encList encA)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d1)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d1))
    (h2 : ComputableInOWithOutput L2 encIn (encList encB)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d2)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d2))
    (hf : ComputableInPolyTime f (encProd encA encB) encC)
    (hNsz : (fun x => (N x).size) ≼ W)
    (h1_len : (fun x => (L1 x).length) ≼ N)
    (h2_len : (fun x => (L2 x).length) ≼ N)
    (hprod_len : (fun x => (L1 x).length * (L2 x).length) ≼ N)
    (h1_mem : ∃ c, ∀ x, ∀ a ∈ L1 x, (encA a).length ≤ c * (W x + 1))
    (h2_mem : ∃ c, ∀ x, ∀ b ∈ L2 x, (encB b).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput
      (fun x => (L1 x).flatMap fun a => (L2 x).map fun b => f (a, b))
      encIn (encList encC)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d) := by
  obtain ⟨_, hn1_sum⟩ := computableInO_streamLength_box h1 hNsz h1_len h1_mem
  obtain ⟨_, hn2_sum⟩ := computableInO_streamLength_box h2 hNsz h2_len h2_mem
  have h1_sz : (fun x => (encNat (L1 x).length).length) ≼ W :=
    (BigOLe.of_le fun x => by rw [length_encNat_eq_size]).trans
      (BigOLe.size_of_le_bound h1_len hNsz)
  have h2_sz : (fun x => (encNat (L2 x).length).length) ≼ W :=
    (BigOLe.of_le fun x => by rw [length_encNat_eq_size]).trans
      (BigOLe.size_of_le_bound h2_len hNsz)
  have hp_sz :
      (fun x => (encProd encNat encNat ((L1 x).length, (L2 x).length)).length) ≼ W :=
    (BigOLe.of_le fun x => by enc_len).trans
      ((h1_sz.const_mul 2).add (h2_sz.add (BigOLe.const 1 W)))
  obtain ⟨_, hmul⟩ := computableInO_comp_polyTime_box (computableInO_prod_box hn1_sum hn2_sum)
    (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * p.2)
      (encProd encNat encNat) encNat) hp_sz
  have hprod_sz : (fun x => (encNat ((L1 x).length * (L2 x).length)).length) ≼ W :=
    (BigOLe.of_le fun x => by rw [length_encNat_eq_size]).trans
      (BigOLe.size_of_le_bound hprod_len hNsz)
  obtain ⟨_, hrange⟩ := computableInO_listRange_box hmul hprod_len hprod_sz
  obtain ⟨cP, hcP⟩ := hprod_sz
  have hidx_le : ∀ x idx, idx < (L1 x).length * (L2 x).length →
      (encNat idx).length ≤ cP * (W x + 1) := fun x idx hidx => by
    rw [length_encNat_eq_size]
    exact (Nat.size_le_size hidx.le).trans ((length_encNat_eq_size _).symm.le.trans (hcP x))
  have hrange_mem : ∃ c, ∀ x, ∀ idx ∈ List.range ((L1 x).length * (L2 x).length),
      (encNat idx).length ≤ c * (W x + 1) :=
    ⟨cP, fun x idx h => hidx_le x idx (List.mem_range.mp h)⟩
  obtain ⟨_, hq1⟩ := computableInO_streamMapWith_box hn2_sum hrange
    (binary_div.comp (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2, p.1))
      (encProd encNat encNat) (encProd encNat encNat)))
    h2_sz (by simpa using hprod_len) hrange_mem
  obtain ⟨_, hq2⟩ := computableInO_streamMapWith_box hn2_sum hrange
    (binary_mod.comp (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2, p.1))
      (encProd encNat encNat) (encProd encNat encNat)))
    h2_sz (by simpa using hprod_len) hrange_mem
  have hq1_mem : ∃ c, ∀ x, ∀ q ∈ (List.range ((L1 x).length * (L2 x).length)).map
      (fun idx => idx / (L2 x).length), (encNat q).length ≤ c * (W x + 1) :=
    ⟨cP, fun x _ h => by
      obtain ⟨idx, hi, rfl⟩ := List.mem_map.mp h
      exact hidx_le x _ ((Nat.div_le_self _ _).trans_lt (List.mem_range.mp hi))⟩
  have hq2_mem : ∃ c, ∀ x, ∀ r ∈ (List.range ((L1 x).length * (L2 x).length)).map
      (fun idx => idx % (L2 x).length), (encNat r).length ≤ c * (W x + 1) :=
    ⟨cP, fun x _ h => by
      obtain ⟨idx, hi, rfl⟩ := List.mem_map.mp h
      exact hidx_le x _ ((Nat.mod_le _ _).trans_lt (List.mem_range.mp hi))⟩
  obtain ⟨_, hg1⟩ := computableInO_listMap_getD_box dfltA h1 hq1 hNsz h1_len h1_mem
    (by simpa using hprod_len) hq1_mem
  obtain ⟨_, hg2⟩ := computableInO_listMap_getD_box dfltB h2 hq2 hNsz h2_len h2_mem
    (by simpa using hprod_len) hq2_mem
  obtain ⟨dz, hzip⟩ := computableInO_listZipWith_box hg1 hg2 hf hNsz
    (by simpa using hprod_len) (mem_map_getD_len_le encA dfltA h1_mem)
    (by simpa using hprod_len) (mem_map_getD_len_le encB dfltB h2_mem)
  refine ⟨dz, hzip.of_enc_eq fun x => congrArg (encList encC) ?_⟩
  apply List.ext_getElem
  · simp [List.length_flatMap]
  · intro idx h1' _
    have hidx : idx < (L1 x).length * (L2 x).length := by simpa using h1'
    have hn2_pos : 0 < (L2 x).length := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hidx
    rw [getElem_cartProd f (L1 x) (L2 x) idx hidx]
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, Function.comp_apply,
      List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem ((Nat.div_lt_iff_lt_mul hn2_pos).mpr hidx),
      List.getElem?_eq_getElem (Nat.mod_lt idx hn2_pos), Option.getD_some, Function.curry]

/-- Lift `ComputableInOWithOutput.listFoldl` into a `linearPolyBox` `MultiTapeTM` certificate. -/
theorem computableInO_listFoldl_box {ι σ α : Type}
    {encIn : ι ↪ List Bool} {encS : σ ↪ List Bool} {encA : α ↪ List Bool}
    {E N W : ι → ℕ} {dI dL : ℕ} {initFn : ι → σ} {LFn : ι → List α} {step : σ × α → σ}
    (hinit : ComputableInOWithOutput initFn encIn encS
      (fun x => linearPolyBox (E x) (N x) (W x) dI)
      (fun x => linearPolyBox (E x) (N x) (W x) dI))
    (hL : ComputableInOWithOutput LFn encIn (encList encA)
      (fun x => linearPolyBox (E x) (N x) (W x) dL)
      (fun x => linearPolyBox (E x) (N x) (W x) dL))
    (hstep : ComputableInPolyTime step (encProd encS encA) encS)
    (hinit_sz : (fun x => (encS (initFn x)).length) ≼ W)
    (hL_len : (fun x => (LFn x).length) ≼ N)
    (hL_mem : ∃ c, ∀ x, ∀ a ∈ LFn x, (encA a).length ≤ c * (W x + 1))
    (hS_pref : ∃ c, ∀ x j, j ≤ (LFn x).length →
      (encS (((LFn x).take j).foldl (fun s a => step (s, a)) (initFn x))).length ≤
        c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput (fun x => (LFn x).foldl (fun s a => step (s, a)) (initFn x))
      encIn encS
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨dF, hfold⟩ := ComputableInOWithOutput.listFoldl (encA := encA) (encS := encS) step hstep
  obtain ⟨cA, hcA⟩ := hL_mem
  obtain ⟨cS, hcS⟩ := hS_pref
  let D := max (max (max dI dL) dF) 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hpair : (fun x => (encProd encS (encList encA) (initFn x, LFn x)).length) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun x => by enc_len).trans
      (((BigOLe.width_linearPolyBox hinit_sz hD1).const_mul 2).add
        ((BigOLe.encList_linearPolyBox encA hL_len ⟨cA, hcA⟩ hD1).add (BigOLe.const 1 _)))
  have hS_max : (fun x => listMax (fun j =>
      (encS (((LFn x).take j).foldl (fun s a => step (s, a)) (initFn x))).length)
      (List.range ((LFn x).length + 1))) ≼ W :=
    ⟨cS, fun x => listMax_le fun j hj => hcS x j (by have := List.mem_range.mp hj; omega)⟩
  have hW_all := (hS_max.add (BigOLe.listMax_of_mem_le hcA)).add (BigOLe.const 1 W)
  have hstep_b : (fun x => linearPolyBox (E x) (N x) (W x) (max dI dL) +
      ((encProd encS (encList encA) (initFn x, LFn x)).length +
        ((LFn x).length + 1) *
          (listMax (fun j => (encS (((LFn x).take j).foldl (fun s a => step (s, a))
            (initFn x))).length) (List.range ((LFn x).length + 1)) +
           listMax (fun a => (encA a).length) (LFn x) + 1) ^ dF)) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)).add
      (hpair.add (BigOLe.mul_pow_linearPolyBox (hL_len.add (BigOLe.const 1 N)) hW_all (by omega)))
  exact ⟨D, (hfold.comp (computableInO_prod_box hinit hL)).weaken hstep_b hstep_b⟩

/-- Collapse a `linearPolyBox` certificate whose width parameter is `(W x + 1) ^ k` back down to
width `W x` with exponent `k * d + 1`. -/
theorem ComputableInOWithOutput.collapse_linearPolyBox_pow_width {α β : Type}
    {f : α → β} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {E N W : α → ℕ} {k d : ℕ}
    (hf : ComputableInOWithOutput f encA encB
      (fun x => linearPolyBox (E x) (N x) ((W x + 1) ^ k) d)
      (fun x => linearPolyBox (E x) (N x) ((W x + 1) ^ k) d)) :
    ComputableInOWithOutput f encA encB
      (fun x => linearPolyBox (E x) (N x) (W x) (k * d + 1))
      (fun x => linearPolyBox (E x) (N x) (W x) (k * d + 1)) := by
  have hcol := BigOLe.linearPolyBox_of_pow_width
    (E₁ := E) (E₂ := E) (N₁ := N) (N₂ := N)
    (W₁ := fun x => (W x + 1) ^ k) (W₂ := W) (k := k) (d := d) (D := k * d + 1)
    BigOLe.linearPolyBox_base (BigOLe.refl N) (BigOLe.refl _) (by omega)
  exact hf.weaken hcol hcol

/-- Generic weakening for composing two `linearPolyBox` computations when the intermediate input
size and width are `≼ W`. -/
theorem linearPolyBox_comp_weaken {ι : Type} {E₁ E₂ N₁ N₂ N W₁ W₂ W : ι → ℕ} {d₁ d₂ : ℕ}
    (hN₁ : ∀ x, N₁ x ≤ N x) (hN₂ : ∀ x, N₂ x ≤ N x) (hW₁ : ∀ x, W₁ x ≤ W x)
    (hE₂ : E₂ ≼ W) (hW₂ : W₂ ≼ W) :
    (fun x => linearPolyBox (E₁ x) (N₁ x) (W₁ x) d₁ + linearPolyBox (E₂ x) (N₂ x) (W₂ x) d₂) ≼
      fun x => linearPolyBox (E₁ x) (N x) (W x) (max (max d₁ d₂) 1) := by
  let D := max (max d₁ d₂) 1
  obtain ⟨cE, hcE⟩ := hE₂
  obtain ⟨cW, hcW⟩ := hW₂
  refine ⟨(cW + 1) ^ d₂ + cE + 4, fun x => ?_⟩
  have h1 : linearPolyBox (E₁ x) (N₁ x) (W₁ x) d₁ ≤ linearPolyBox (E₁ x) (N x) (W x) D :=
    linearPolyBox_mono le_rfl (hN₁ x) (hW₁ x) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hw2 : W₂ x + 1 ≤ (cW + 1) * (W x + 1) := by have := hcW x; nlinarith
  have hwp : (W₂ x + 1) ^ d₂ ≤ (cW + 1) ^ d₂ * (W x + 1) ^ D :=
    ((Nat.pow_le_pow_left hw2 d₂).trans_eq (Nat.mul_pow _ _ _)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _)
        (le_trans (le_max_right _ _) (le_max_left _ _))))
  have hprod : (N₂ x + 1) * (W₂ x + 1) ^ d₂ ≤ (cW + 1) ^ d₂ * ((N x + 1) * (W x + 1) ^ D) :=
    (Nat.mul_le_mul (Nat.add_le_add_right (hN₂ x) 1) hwp).trans_eq (by ring)
  have hE : E₂ x ≤ cE * ((N x + 1) * (W x + 1) ^ D) := by
    have hD1 : W x + 1 ≤ (W x + 1) ^ D := Nat.le_self_pow (by dsimp only [D]; omega) _
    have h1N : (W x + 1) ^ D ≤ (N x + 1) * (W x + 1) ^ D :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have := hcE x; nlinarith
  set A := E₁ x + (N x + 1) * (W x + 1) ^ D
  have hprod' : (N₂ x + 1) * (W₂ x + 1) ^ d₂ ≤ (cW + 1) ^ d₂ * A :=
    hprod.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have hE' : E₂ x ≤ cE * A := hE.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have hsum : linearPolyBox (E₁ x) (N₁ x) (W₁ x) d₁ + linearPolyBox (E₂ x) (N₂ x) (W₂ x) d₂ ≤
      A + cE * A + (cW + 1) ^ d₂ * A := by
    dsimp only [linearPolyBox] at h1 ⊢; omega
  have hfac : A + cE * A + (cW + 1) ^ d₂ * A = ((cW + 1) ^ d₂ + cE + 1) * A := by ring
  rw [hfac] at hsum
  exact hsum.trans (Nat.mul_le_mul (by omega) (Nat.le_succ A))

/-- Lift a `ComputableInPolyTime` function directly into a `linearPolyBox` certificate when the
encoded input length is `O(W + 1)`. -/
theorem computableInO_of_polyTime_box {ι α : Type}
    {encIn : ι ↪ List Bool} {encOut : α ↪ List Bool}
    {E N W : ι → ℕ} {f : ι → α}
    (hf : ComputableInPolyTime f encIn encOut)
    (hE : (fun x => (encIn x).length) ≼ W) :
    ∃ d, ComputableInOWithOutput f encIn encOut
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨dp, hfp⟩ := hf.exists_computableInO_pow
  exact ⟨max dp 1, hfp.weaken
    (BigOLe.pow_linearPolyBox (hE.add (BigOLe.const 1 W)) (le_max_left _ _))
    (BigOLe.pow_linearPolyBox (hE.add (BigOLe.const 1 W)) (le_max_left _ _))⟩

/-- Lift `computableInO_allMasks` into a `linearPolyBox` `MultiTapeTM` certificate. -/
theorem computableInO_allMasks_box {ι : Type} {encIn : ι ↪ List Bool}
    {E N W : ι → ℕ} {dk : ℕ} {kFn : ι → ℕ}
    (hk : ComputableInOWithOutput kFn encIn encNat
      (fun x => linearPolyBox (E x) (N x) (W x) dk)
      (fun x => linearPolyBox (E x) (N x) (W x) dk))
    (h2k : (fun x => 2 ^ kFn x) ≼ N) (hk_le : kFn ≼ W) :
    ∃ d, ComputableInOWithOutput (fun x => allMasks (kFn x)) encIn (encList encBits)
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨dm, hm⟩ := computableInO_allMasks
  let D := max (max dk dm) 1
  have hstep : (fun x => linearPolyBox (E x) (N x) (W x) dk +
      2 ^ kFn x * (kFn x + 1) ^ dm) ≼ fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)).add
      (BigOLe.mul_pow_linearPolyBox h2k (hk_le.add (BigOLe.const 1 W)) (by omega))
  exact ⟨D, (hm.comp hk).weaken hstep hstep⟩

/-- Select the element paired with target index `idx x` from an indexed stream `xs x` (falling
back to `dflt`) in `linearPolyBox` time and space. -/
theorem computableInO_pickIndexed_box {ι α : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool}
    {N W : ι → ℕ} {d₁ d₂ : ℕ}
    {idx : ι → ℕ} {xs : ι → List (α × ℕ)} (dflt : α)
    (hidx : ComputableInOWithOutput idx encIn encNat
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d₁)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d₁))
    (hxs : ComputableInOWithOutput xs encIn (encList (encProd encA encNat))
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d₂)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d₂))
    (hidx_sz : (fun x => (encNat (idx x)).length) ≼ W)
    (hxs_len : (fun x => (xs x).length) ≼ N)
    (hxs_mem : ∃ c, ∀ x, ∀ p ∈ xs x, (encProd encA encNat p).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput
      (fun x => (xs x).foldl (fun acc p => if p.2 = idx x then p.1 else acc) dflt)
      encIn encA
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d) := by
  let encQ := encProd (encProd encNat encA) (encProd encA encNat)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × α) × (α × ℕ) => (q.1.1, if q.2.2 = q.1.1 then q.2.1 else q.1.2))
      encQ (encProd encNat encA) := by
    have hb : ComputableInPolyTime (fun q : (ℕ × α) × (α × ℕ) => q.1.1) encQ encNat := by polytime
    have hacc : ComputableInPolyTime (fun q : (ℕ × α) × (α × ℕ) => q.1.2) encQ encA := by polytime
    have hI : ComputableInPolyTime (fun q : (ℕ × α) × (α × ℕ) => q.2.1) encQ encA := by polytime
    have hi : ComputableInPolyTime (fun q : (ℕ × α) × (α × ℕ) => q.2.2) encQ encNat := by polytime
    exact hb.prod ((ComputableInPolyTime.ite (hi.beq hb) hI hacc).of_enc_eq fun q =>
      congrArg encA (by simp [beq_iff_eq]))
  have hinv (b : ℕ) (l : List (α × ℕ)) (acc : α) :
      l.foldl (fun s p => (s.1, if p.2 = s.1 then p.1 else s.2)) (b, acc) =
      (b, l.foldl (fun a p => if p.2 = b then p.1 else a) acc) := by
    induction l generalizing acc with
    | nil => rfl
    | cons _ _ ih => simp only [List.foldl_cons, ih]
  have hmem (b : ℕ) (l : List (α × ℕ)) (acc : α) :
      let r := l.foldl (fun a p => if p.2 = b then p.1 else a) acc
      r = acc ∨ ∃ p ∈ l, r = p.1 := by
    induction l generalizing acc with
    | nil => exact Or.inl rfl
    | cons x _ ih =>
      rcases ih (if x.2 = b then x.1 else acc) with h | ⟨p, hp, hr⟩
      · by_cases hx : x.2 = b
        · exact Or.inr ⟨x, List.mem_cons_self, by simpa [hx] using h⟩
        · exact Or.inl (by simpa [hx] using h)
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hr⟩
  obtain ⟨cI, hcI⟩ := hidx_sz
  obtain ⟨cM, hcM⟩ := hxs_mem
  let C := 2 * cI + cM + (encA dflt).length + 4
  have hbound (x : ι) (l : List (α × ℕ)) (hl : ∀ p ∈ l, p ∈ xs x) :
      (encProd encNat encA
        (l.foldl (fun s p => (s.1, if p.2 = s.1 then p.1 else s.2)) (idx x, dflt))).length ≤
        C * (W x + 1) := by
    rw [hinv]
    have hi := hcI x
    rcases hmem (idx x) l dflt with h0 | ⟨p, hp, hr⟩
    · rw [h0, length_encProd]
      dsimp only [C]
      nlinarith
    · rw [hr]
      have hm := hcM x p (hl p hp)
      rw [length_encProd] at hm ⊢
      dsimp only [C]
      nlinarith
  obtain ⟨_, hpick⟩ := computableInO_listFoldl_box
    (computableInO_prod_box hidx (computableInO_const_box (encIn := encIn) (encA := encA)
      (N := N) (W := W) 0 dflt))
    hxs hstep ⟨C, fun x => by simpa only [List.foldl_nil] using hbound x [] (fun _ h => nomatch h)⟩
    hxs_len ⟨cM, hcM⟩
    ⟨C, fun x j _ => hbound x ((xs x).take j) fun _ h => List.mem_of_mem_take h⟩
  obtain ⟨d, hfin⟩ := computableInO_comp_polyTime_box hpick (ComputableInPolyTime.snd encNat encA)
    ⟨C, fun x => hbound x (xs x) fun _ h => h⟩
  exact ⟨d, hfin.of_enc_eq fun x => congrArg encA (by rw [hinv])⟩

/-- Collapse a `linearPolyBox` envelope with polynomial-power width `(W x + 1) ^ k` and an additive
extra term `B₁ x` into `linearPolyBox (E x) (N₂ x) (W x) D + B₂ x`. -/
theorem linearPolyBox_pow_width_add_weaken {ι : Type} {E N₁ N₂ W B₁ B₂ : ι → ℕ} {d₁ d₂ k D : ℕ}
    (hN : ∀ x, N₁ x ≤ N₂ x) (hB : ∀ x, B₁ x ≤ B₂ x) (hd₁ : d₁ ≤ D) (hd₂ : k * d₂ ≤ D) :
    (fun x => linearPolyBox (linearPolyBox (E x) (N₁ x) (W x) d₁ + B₁ x) (N₂ x)
        ((W x + 1) ^ k) d₂) ≼
      fun x => linearPolyBox (E x) (N₂ x) (W x) D + B₂ x := by
  have h1 : (fun x => linearPolyBox (E x) (N₁ x) (W x) d₁ + B₁ x) ≼
      fun x => linearPolyBox (E x) (N₂ x) (W x) D + B₂ x :=
    ⟨1, fun x => by
      dsimp only
      have hm := linearPolyBox_mono (e₁ := E x) (w₁ := W x) le_rfl (hN x) le_rfl hd₁
      have hb := hB x
      omega⟩
  have h2 : (fun x => (N₂ x + 1) * ((W x + 1) ^ k + 1) ^ d₂) ≼
      fun x => linearPolyBox (E x) (N₂ x) (W x) D + B₂ x := by
    refine ⟨2 ^ d₂, fun x => ?_⟩
    have hw : (W x + 1) ^ k + 1 ≤ 2 * (W x + 1) ^ k := by
      have := Nat.one_le_pow k (W x + 1) (Nat.succ_pos _)
      omega
    have hwp : ((W x + 1) ^ k + 1) ^ d₂ ≤ 2 ^ d₂ * (W x + 1) ^ D :=
      ((Nat.pow_le_pow_left hw d₂).trans_eq (by rw [Nat.mul_pow, ← pow_mul])).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hd₂))
    have hm : (N₂ x + 1) * ((W x + 1) ^ k + 1) ^ d₂ ≤
        2 ^ d₂ * ((N₂ x + 1) * (W x + 1) ^ D) := (Nat.mul_le_mul_left _ hwp).trans_eq (by ring)
    have hle : (N₂ x + 1) * (W x + 1) ^ D ≤ linearPolyBox (E x) (N₂ x) (W x) D + B₂ x := by
      dsimp only [linearPolyBox]
      omega
    exact hm.trans (Nat.mul_le_mul_left _ (hle.trans (Nat.le_succ _)))
  exact h1.add h2

/-- Checked concrete witness for `sublistsOfLen` and `allBaseTuples`. -/
private example :
    (sublistsOfLen 2 [0, 1, 2]).length = 3 ∧
    allBaseTuples 2 2 = [[0, 0], [1, 0], [0, 1], [1, 1]] := by
  decide

end Turing.MultiTapeTM
