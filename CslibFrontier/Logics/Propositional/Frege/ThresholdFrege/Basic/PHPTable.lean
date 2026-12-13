/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Basic.DepthProof
import Mathlib.Tactic.Ring

/-!
# Hole-occupancy tables and suffix monotonicity for `PHP^{n+1}_n`

This module defines the hole-occupancy formulas `occ`, suffix lists `occRowFrom`, and pigeon
prefixes `pigeonPrefix` used in the depth-`3`, polynomial-size `TC0Frege` refutation of
`PHP^{n+1}_n`, and derives the local hole-transition clauses (`derive_row_local`) and the
suffix-monotonicity table (`derive_suffix_mono`).

## Main definitions

* `Cslib.Logic.PL.TC0Frege.occ`: hole-occupancy disjunction `⋁_{i < r} p_{i, j}`.
* `Cslib.Logic.PL.TC0Frege.occRowFrom`: suffix of hole-occupancy indicators for holes `t, …, n - 1`.
* `Cslib.Logic.PL.TC0Frege.pigeonPrefix`: prefix of pigeon `i`'s literals for holes `0, …, t - 1`.

## Main results

* `Cslib.Logic.PL.TC0Frege.derive_row_local`: derives `¬occ(r, j) ∨ ¬p_{r, j}`,
  `¬occ(r, j) ∨ occ(r + 1, j)`, and `¬p_{r, j} ∨ occ(r + 1, j)` for all `j : Fin n`.
* `Cslib.Logic.PL.TC0Frege.derive_suffix_mono`: derives
  `Th_k(occRowFrom r t) → Th_k(occRowFrom (r + 1) t)` for every `t ≤ n` and `k ≤ n`.
-/

public section

namespace Cslib.Logic.PL

namespace TC0Frege

section PHPTable

/-- Hole-occupancy list for hole `j` among pigeons `0, …, r - 1`: `[p_{r-1, j}, …, p_{0, j}]`. -/
private def occList (n : ℕ) : (r : ℕ) → r ≤ n + 1 → Fin n → List (TCFormula (Fin (n + 1) × Fin n))
  | 0, _, _ => []
  | r + 1, hr, j => .lit (⟨r, hr⟩, j) true :: occList n r (Nat.le_of_succ_le hr) j

/-- Hole-occupancy indicator `occ n r hr j = ⋁_{i < r} p_{i, j}`. -/
def occ (n r : ℕ) (hr : r ≤ n + 1) (j : Fin n) : TCFormula (Fin (n + 1) × Fin n) :=
  .or (occList n r hr j)

private theorem subSize_occ (n : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ n + 1) (j : Fin n), (occ n r hr j).subSize = 1 + r
  | 0, _, _ => by simp [occ, occList]
  | r + 1, hr, j => by
    have ih := subSize_occ n r (Nat.le_of_succ_le hr) j
    simp only [occ, occList, TCFormula.subSize_or, List.map_cons, List.sum_cons,
      TCFormula.subSize_lit] at ih ⊢
    omega

private theorem sum_map_subSize_occList (n r : ℕ) (hr : r ≤ n + 1) (j : Fin n) :
    ((occList n r hr j).map TCFormula.subSize).sum = r := by
  have h := subSize_occ n r hr j
  simp only [occ, TCFormula.subSize_or] at h
  omega

/-- Depth bound `(occ n r hr j).depth ≤ 1`. -/
theorem depth_occ_le (n : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ n + 1) (j : Fin n), (occ n r hr j).depth ≤ 1 := by
  intro r hr j
  refine TCFormula.depth_or_le fun f hf => ?_
  induction r with
  | zero => cases hf
  | succ r ih =>
    rcases List.mem_cons.mp hf with rfl | hf'
    · simp
    · exact ih (Nat.le_of_succ_le hr) hf'

private theorem mem_occList_iff {n : ℕ} :
    ∀ {r : ℕ} {hr : r ≤ n + 1} {j : Fin n} {f : TCFormula (Fin (n + 1) × Fin n)},
      f ∈ occList n r hr j ↔ ∃ (i : Fin (n + 1)), i.val < r ∧ f = .lit (i, j) true
  | 0, _, _, _ => by simp [occList]
  | r + 1, hr, j, f => by
    simp only [occList, List.mem_cons, mem_occList_iff]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨⟨r, hr⟩, Nat.lt_succ_self r, rfl⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact Or.inr ⟨i, hlt, rfl⟩
      · exact Or.inl (by
          congr 2
          exact Fin.ext heq)

/-- Suffix of hole-occupancy indicators for holes `t, t + 1, …, n - 1`. -/
def occRowFrom (n r : ℕ) (hr : r ≤ n + 1) (t : ℕ) :
    List (TCFormula (Fin (n + 1) × Fin n)) :=
  ((List.finRange n).drop t).map (occ n r hr)

/-- Empty suffix `occRowFrom n r hr n = []`. -/
theorem occRowFrom_eq_nil (n r : ℕ) (hr : r ≤ n + 1) :
    occRowFrom n r hr n = [] := by
  simp [occRowFrom]

/-- Cons expansion of `occRowFrom` at `t < n`. -/
theorem occRowFrom_cons {n r t : ℕ} (hr : r ≤ n + 1) (ht : t < n) :
    occRowFrom n r hr t = occ n r hr ⟨t, ht⟩ :: occRowFrom n r hr (t + 1) := by
  unfold occRowFrom
  have hdrop : (List.finRange n).drop t = ⟨t, ht⟩ :: (List.finRange n).drop (t + 1) := by
    have hget : (List.finRange n)[t]'(by simp [ht]) = ⟨t, ht⟩ := by simp
    rw [← hget, List.drop_eq_getElem_cons]
  rw [hdrop, List.map_cons]

/-- Depth bound `f.depth ≤ 1` for every formula `f ∈ occRowFrom n r hr t`. -/
theorem depth_mem_occRowFrom {n r t : ℕ} {hr : r ≤ n + 1}
    {f : TCFormula (Fin (n + 1) × Fin n)} (hf : f ∈ occRowFrom n r hr t) : f.depth ≤ 1 := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hf
  exact depth_occ_le n r hr j

private theorem subSize_or_occRowFrom_le (n r : ℕ) (hr : r ≤ n + 1) (t : ℕ) :
    (TCFormula.or (occRowFrom n r hr t)).subSize ≤ 1 + n * (n + 2) := by
  rw [TCFormula.subSize_or]
  have hsum : ((occRowFrom n r hr t).map TCFormula.subSize).sum ≤
      (occRowFrom n r hr t).length * (n + 2) := by
    simpa [List.length_map, smul_eq_mul] using
      List.sum_le_length_nsmul ((occRowFrom n r hr t).map TCFormula.subSize) (n + 2) fun s hs => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hf
        rw [subSize_occ]
        omega
  have hlen : (occRowFrom n r hr t).length ≤ n := by
    simp only [occRowFrom, List.length_map, List.length_drop, List.length_finRange]
    omega
  exact Nat.add_le_add_left (hsum.trans (Nat.mul_le_mul_right _ hlen)) 1

/-- Prefix of pigeon `i`'s positive literals for holes `0, …, t - 1`. -/
def pigeonPrefix (n : ℕ) (i : Fin (n + 1)) (t : ℕ) :
    List (TCFormula (Fin (n + 1) × Fin n)) :=
  ((List.finRange n).take t).map fun j => .lit (i, j) true

/-- Empty pigeon prefix `pigeonPrefix n i 0 = []`. -/
theorem pigeonPrefix_zero (n : ℕ) (i : Fin (n + 1)) :
    pigeonPrefix n i 0 = [] := by
  simp [pigeonPrefix]

/-- Full pigeon prefix `pigeonPrefix n i n`. -/
theorem pigeonPrefix_full (n : ℕ) (i : Fin (n + 1)) :
    pigeonPrefix n i n = (List.finRange n).map fun j => .lit (i, j) true := by
  simp [pigeonPrefix]

/-- Snoc expansion of `pigeonPrefix` at `t < n`. -/
theorem pigeonPrefix_succ {n t : ℕ} (i : Fin (n + 1)) (ht : t < n) :
    pigeonPrefix n i (t + 1) = pigeonPrefix n i t ++ [.lit (i, ⟨t, ht⟩) true] := by
  unfold pigeonPrefix
  have htake : (List.finRange n).take (t + 1) = (List.finRange n).take t ++ [⟨t, ht⟩] := by
    rw [List.take_add_one]
    simp [ht]
  rw [htake, List.map_append, List.map_cons, List.map_nil]

/-- Depth bound `f.depth ≤ 1` for every literal in `pigeonPrefix n i t`. -/
theorem depth_mem_pigeonPrefix {n t : ℕ} {i : Fin (n + 1)}
    {f : TCFormula (Fin (n + 1) × Fin n)} (hf : f ∈ pigeonPrefix n i t) : f.depth ≤ 1 := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hf
  simp

/-- Size bound `(TCFormula.or (pigeonPrefix n i t)).subSize ≤ n + 1`. -/
theorem subSize_or_pigeonPrefix_le (n : ℕ) (i : Fin (n + 1)) (t : ℕ) :
    (TCFormula.or (pigeonPrefix n i t)).subSize ≤ n + 1 := by
  rw [TCFormula.subSize_or, pigeonPrefix, List.map_map]
  have hconst : (TCFormula.subSize ∘ fun j : Fin n => TCFormula.lit (i, j) true) = fun _ => 1 :=
    funext fun _ => TCFormula.subSize_lit _ _
  rw [hconst, List.map_const', List.sum_replicate_nat, Nat.mul_one, List.length_take,
    List.length_finRange]
  omega

private theorem occRowFrom_subSize_quad (n : ℕ) : 1 + n * (n + 2) = (n + 1) ^ 2 := by
  ring

/-- Shared size bound on the per-step budget `B` used by suffix monotonicity and shifted rows. -/
theorem subSize_occ_step_le {n r t₀ : ℕ} (hr : r < n + 1) (ht₀ : t₀ < n)
    {ctx : List (TCFormula (Fin (n + 1) × Fin n))} (hctx : (TCFormula.or ctx).subSize ≤ n + 2) :
    (occ n r (Nat.le_of_lt hr) ⟨t₀, ht₀⟩).subSize + (occ n (r + 1) hr ⟨t₀, ht₀⟩).subSize +
      (TCFormula.or (occRowFrom n r (Nat.le_of_lt hr) (t₀ + 1))).subSize +
      (TCFormula.or (occRowFrom n (r + 1) hr (t₀ + 1))).subSize + (TCFormula.or ctx).subSize ≤
      3 * (n + 1) ^ 2 + 10 := by
  have := subSize_occ n r (Nat.le_of_lt hr) ⟨t₀, ht₀⟩
  have := subSize_occ n (r + 1) hr ⟨t₀, ht₀⟩
  have := subSize_or_occRowFrom_le n r (Nat.le_of_lt hr) (t₀ + 1)
  have := subSize_or_occRowFrom_le n (r + 1) hr (t₀ + 1)
  have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
  have hmul : n * (n + 2) = n * n + 2 * n := by ring
  have hnn : n ≤ n * n := Nat.le_mul_self n
  omega

/-- Size bound `(TCFormula.atLeast m (occRowFrom n r hr t)).subSize ≤ 3 * (n + 1) ^ 2 + 10`. -/
theorem subSize_atLeast_occRowFrom_le (n r : ℕ) (hr : r ≤ n + 1) (t m : ℕ) :
    (TCFormula.atLeast m (occRowFrom n r hr t)).subSize ≤ 3 * (n + 1) ^ 2 + 10 := by
  rw [subSize_atLeast_eq_or]
  have hsub := subSize_or_occRowFrom_le n r hr t
  have hquad := occRowFrom_subSize_quad n
  omega

/-- Size bound
`(TCFormula.or [.atLeast m (occRowFrom n r hr 0)]).subSize ≤ 3 * (n + 1) ^ 2 + 10`. -/
theorem subSize_or_single_atLeast_occRowFrom_le (n r : ℕ) (hr : r ≤ n + 1) (m : ℕ) :
    (TCFormula.or [.atLeast m (occRowFrom n r hr 0)]).subSize ≤ 3 * (n + 1) ^ 2 + 10 := by
  rw [subSize_or_cons, subSize_or_nil, subSize_atLeast_eq_or]
  have := subSize_or_occRowFrom_le n r hr 0
  have hquad := occRowFrom_subSize_quad n
  have hsq : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
  omega

/-- From hole clauses in `Γ`, derive `¬occ(r, j) ∨ ¬p_{r, j}` in depth `≤ 2` and size `O(r)`. -/
private theorem derive_not_occ_of_pLit {n r : ℕ} {Γ : List (TCFormula (Fin (n + 1) × Fin n))}
    (hhole : ∀ (i i' : Fin (n + 1)) (j : Fin n),
      i < i' → .or [.lit (i, j) false, .lit (i', j) false] ∈ Γ)
    (hr : r < n + 1) (j : Fin n) (st : DepthProof Γ 3) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (4 * n + 8) ∧
      .or [(occ n r (Nat.le_of_lt hr) j).neg, .lit (⟨r, hr⟩, j) false] ∈ st'.lines := by
  let P (L : List (TCFormula (Fin (n + 1) × Fin n))) (m : ℕ) : Prop :=
    ∀ i : Fin (n + 1), i.val = m → .or [.lit (i, j) false, .lit (⟨r, hr⟩, j) false] ∈ L
  obtain ⟨st1, e1, hholes⟩ := DepthProof.collect_lt P
    (fun hsub h i hi => hsub (h i hi)) 3 r st fun m hm s0 _ => by
      let i₀ : Fin (n + 1) := ⟨m, by omega⟩
      have hlt : i₀ < ⟨r, hr⟩ := by
        change m < r
        omega
      let cl : TCFormula (Fin (n + 1) × Fin n) := .or [.lit (i₀, j) false, .lit (⟨r, hr⟩, j) false]
      have hdcl : cl.depth ≤ 3 :=
        TCFormula.depth_or_le fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> simp
      have hszcl : cl.subSize = 3 := by simp [cl]
      obtain ⟨s1, e1, hm1⟩ := s0.step_push cl (s0.proof.hyp (hhole i₀ ⟨r, hr⟩ j hlt)) hdcl
      exact ⟨s1, e1.mono (le_of_eq hszcl), fun i hi => (Fin.ext hi : i = i₀) ▸ hm1⟩
  let concl := TCFormula.or [(occ n r (Nat.le_of_lt hr) j).neg, .lit (⟨r, hr⟩, j) false]
  have hconcl_eq : concl = .or (.and ((occList n r (Nat.le_of_lt hr) j).map TCFormula.neg) ::
      [.lit (⟨r, hr⟩, j) false]) := by simp only [concl, occ, TCFormula.neg_or]
  have hprem : ∀ g ∈ (occList n r (Nat.le_of_lt hr) j).map TCFormula.neg,
      TCFormula.or (g :: [.lit (⟨r, hr⟩, j) false]) ∈ st1.lines := by
    intro g hg
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
    obtain ⟨i, hi, rfl⟩ := mem_occList_iff.mp hx
    simpa only [TCFormula.neg_lit, Bool.not_true] using hholes i.val hi i rfl
  have hd_concl : concl.depth ≤ 3 := TCFormula.depth_or_le fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [TCFormula.depth_neg]
      exact (depth_occ_le n r _ j).trans (by omega)
    · simp
  have hp_concl : IsProof Γ (concl :: st1.lines) := by
    rw [hconcl_eq]
    exact st1.proof.andIntro hprem
  obtain ⟨st2, e2, hm2⟩ := st1.step_push concl hp_concl hd_concl
  have hsz : concl.subSize = r + 3 := by
    simp only [concl, TCFormula.subSize_or, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, TCFormula.subSize_neg, subSize_occ, TCFormula.subSize_lit]
    omega
  exact ⟨st2, (e1.trans e2).mono (by omega), hm2⟩

/-- Derive `¬occ(r, j) ∨ occ(r + 1, j)` in depth `≤ 3`. -/
private theorem derive_occ_imp_succ {n r : ℕ} {Γ : List (TCFormula (Fin (n + 1) × Fin n))}
    (hr : r < n + 1) (j : Fin n) (st : DepthProof Γ 3) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (12 * (n + 4)) ∧
      .or [(occ n r (Nat.le_of_lt hr) j).neg, occ n (r + 1) hr j] ∈ st'.lines := by
  let a := occ n r (Nat.le_of_lt hr) j
  let b := occ n (r + 1) hr j
  have hda : a.depth ≤ 1 := depth_occ_le n r (Nat.le_of_lt hr) j
  have hdb : b.depth ≤ 1 := depth_occ_le n (r + 1) hr j
  have hd_lit : ∀ (r' : ℕ) (hr' : r' ≤ n + 1), ∀ x ∈ occList n r' hr' j, x.depth ≤ 2 :=
    fun r' hr' x hx => by
      obtain ⟨_, -, rfl⟩ := mem_occList_iff.mp hx
      simp
  let f1 := TCFormula.or [a, a.neg]
  let f2 := TCFormula.or (occList n r (Nat.le_of_lt hr) j ++ [a.neg])
  let f3 := TCFormula.or (occList n (r + 1) hr j ++ [a.neg])
  have hd_na : a.neg.depth ≤ 2 := by
    rw [TCFormula.depth_neg]
    omega
  have hd2 : f2.depth ≤ 3 := TCFormula.depth_or_le fun x hx =>
    (List.mem_append.mp hx).elim (hd_lit r _ x) fun h => (List.mem_singleton.mp h) ▸ hd_na
  have hd3 : f3.depth ≤ 3 := TCFormula.depth_or_le fun x hx =>
    (List.mem_append.mp hx).elim (hd_lit (r + 1) _ x) fun h => (List.mem_singleton.mp h) ▸ hd_na
  obtain ⟨s1, e1, hm1⟩ := st.step_push f1 (st.proof.excludedMiddle a)
    (depth_or_pair_le_three a a.neg (by omega) hd_na)
  have hp2 : IsProof Γ (f2 :: s1.lines) :=
    s1.proof.orMerge (fs₁ := []) (fs₂ := occList n r (Nat.le_of_lt hr) j) (fs₃ := [a.neg]) hm1
  obtain ⟨s2, e2, hm2⟩ := s1.step_push f2 hp2 hd2
  obtain ⟨s3, e3, hm3⟩ := step_weaken s2 hm2 (fun x hx =>
    (List.mem_append.mp hx).elim
      (fun h => List.mem_append_left _ (List.mem_cons_of_mem _ h))
      (List.mem_append_right _)) hd3
  obtain ⟨s4, e4, hm4⟩ := step_unmerge_occ_succ s3 hm3 (by omega) (by
    have hb : b = TCFormula.or (.lit (⟨r, hr⟩, j) true :: occList n r (Nat.le_of_succ_le hr) j) :=
      rfl
    rw [← hb]
    exact hdb.trans (by omega))
  refine ⟨s4, (((e1.trans e2).trans e3).trans e4).mono ?_, ?_⟩
  · have hsa : a.subSize = 1 + r := subSize_occ n r (Nat.le_of_lt hr) j
    simp only [f1, f2, TCFormula.subSize_or, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, TCFormula.subSize_neg,
      TCFormula.subSize_lit, sum_map_subSize_occList, hsa]
    omega
  · simpa [a, occ, occList] using hm4

/-- Derive `¬p_{r, j} ∨ occ(r + 1, j)` in depth `≤ 3`. -/
private theorem derive_pLit_imp_occ_succ {n r : ℕ} {Γ : List (TCFormula (Fin (n + 1) × Fin n))}
    (hr : r < n + 1) (j : Fin n) (st : DepthProof Γ 3) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (6 * (n + 4)) ∧
      .or [.lit (⟨r, hr⟩, j) false, occ n (r + 1) hr j] ∈ st'.lines := by
  let p : TCFormula (Fin (n + 1) × Fin n) := .lit (⟨r, hr⟩, j) true
  let b := occ n (r + 1) hr j
  have hdb : b.depth ≤ 1 := depth_occ_le n (r + 1) hr j
  let f1 := TCFormula.or [p, p.neg]
  let f2 := TCFormula.or (occList n (r + 1) hr j ++ [p.neg])
  have hd2 : f2.depth ≤ 3 := TCFormula.depth_or_le fun x hx =>
    (List.mem_append.mp hx).elim
      (fun h => by
        obtain ⟨_, -, rfl⟩ := mem_occList_iff.mp h
        simp)
      (fun h => by
        rw [List.mem_singleton.mp h]
        simp [p])
  obtain ⟨s1, e1, hm1⟩ := st.step_push f1 (st.proof.excludedMiddle p)
    (depth_or_pair_le_three p p.neg (by simp [p]) (by simp [p]))
  obtain ⟨s2, e2, hm2⟩ := step_weaken s1 hm1 (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_right _ List.mem_cons_self) hd2
  obtain ⟨s3, e3, hm3⟩ := step_unmerge_occ_succ s2 hm2 (by simp [p]) (by
    have hb : b = TCFormula.or (occList n (r + 1) hr j) := rfl
    rw [← hb]
    exact hdb.trans (by omega))
  refine ⟨s3, ((e1.trans e2).trans e3).mono ?_, by simpa [p, occ] using hm3⟩
  simp only [f1, p, TCFormula.neg_lit, TCFormula.subSize_or, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    TCFormula.subSize_lit, sum_map_subSize_occList]
  omega

/-- Precompute all local hole-transition clauses for pigeon `r < n + 1`:
`¬occ(r, j) ∨ ¬p_{r, j}`, `¬occ(r, j) ∨ occ(r + 1, j)`, and `¬p_{r, j} ∨ occ(r + 1, j)`
for every `j : Fin n`. -/
theorem derive_row_local {n r : ℕ} {Γ : List (TCFormula (Fin (n + 1) × Fin n))}
    (hhole : ∀ (i i' : Fin (n + 1)) (j : Fin n),
      i < i' → .or [.lit (i, j) false, .lit (i', j) false] ∈ Γ)
    (hr : r < n + 1) (st : DepthProof Γ 3) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (n * (22 * n + 80)) ∧
      ∀ j : Fin n,
        .or [(occ n r (Nat.le_of_lt hr) j).neg, .lit (⟨r, hr⟩, j) false] ∈ st'.lines ∧
        .or [(occ n r (Nat.le_of_lt hr) j).neg, occ n (r + 1) hr j] ∈ st'.lines ∧
        .or [.lit (⟨r, hr⟩, j) false, occ n (r + 1) hr j] ∈ st'.lines := by
  let P (L : List (TCFormula (Fin (n + 1) × Fin n))) (m : ℕ) : Prop :=
    ∀ j : Fin n, j.val = m →
      .or [(occ n r (Nat.le_of_lt hr) j).neg, .lit (⟨r, hr⟩, j) false] ∈ L ∧
      .or [(occ n r (Nat.le_of_lt hr) j).neg, occ n (r + 1) hr j] ∈ L ∧
      .or [.lit (⟨r, hr⟩, j) false, occ n (r + 1) hr j] ∈ L
  obtain ⟨st', e, hall⟩ := DepthProof.collect_lt P
    (fun hsub h j hj =>
      let ⟨a1, a2, a3⟩ := h j hj
      ⟨hsub a1, hsub a2, hsub a3⟩)
    (22 * n + 80) n st fun m hm s0 _ => by
      let j₀ : Fin n := ⟨m, hm⟩
      obtain ⟨s1, e1, hm1⟩ := derive_not_occ_of_pLit hhole hr j₀ s0
      obtain ⟨s2, e2, hm2⟩ := derive_occ_imp_succ hr j₀ s1
      obtain ⟨s3, e3, hm3⟩ := derive_pLit_imp_occ_succ hr j₀ s2
      refine ⟨s3, ((e1.trans e2).trans e3).mono (by omega), fun j hj => ?_⟩
      have heq : j = j₀ := Fin.ext hj
      subst heq
      exact ⟨e3.mem (e2.mem hm1), e3.mem hm2, hm3⟩
  exact ⟨st', e, fun j => hall j.val j.isLt j rfl⟩

private theorem derive_empty_atLeast_refl (n K : ℕ)
    {Γ : List (TCFormula (Fin (n + 1) × Fin n))} (st : DepthProof Γ 3) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (K * 6) ∧
      ∀ k < K, .or [(TCFormula.atLeast k []).neg, .atLeast k []] ∈ st'.lines := by
  let P (L : List (TCFormula (Fin (n + 1) × Fin n))) (k : ℕ) : Prop :=
    .or [(TCFormula.atLeast k []).neg, .atLeast k []] ∈ L
  exact DepthProof.collect_lt P (fun hsub h => hsub h) 6 K st fun k _ sB _ => by
    have hdD : (TCFormula.or [(TCFormula.atLeast k []).neg, .atLeast k []] :
        TCFormula (Fin (n + 1) × Fin n)).depth ≤ 3 :=
      depth_or_pair_le_three _ _ (by simp) (by simp)
    cases k with
    | zero =>
      obtain ⟨sC, eC, hmC⟩ := step_atLeastZero sB (fs := []) (fun _ h => by cases h)
      obtain ⟨sD, eD, hmD⟩ := step_weaken sC hmC (fun x hx => by simp_all) hdD
      exact ⟨sD, (eC.trans eD).mono (by simp), hmD⟩
    | succ k' =>
      obtain ⟨sC, eC, hmC⟩ := step_atLeastNil sB k'
      obtain ⟨sD, eD, hmD⟩ := step_weaken sC hmC (fun x hx => by simp_all) hdD
      exact ⟨sD, (eC.trans eD).mono (by simp), hmD⟩

private theorem derive_suffix_mono_row {n r t₀ K : ℕ}
    {Γ : List (TCFormula (Fin (n + 1) × Fin n))} (hr : r < n + 1) (ht₀ : t₀ < n)
    (hK : K ≤ n + 1) (st : DepthProof Γ 3)
    (hab : .or [(occ n r (Nat.le_of_lt hr) ⟨t₀, ht₀⟩).neg, occ n (r + 1) hr ⟨t₀, ht₀⟩] ∈ st.lines)
    (hprev : ∀ k ≤ n,
      .or [(TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) (t₀ + 1))).neg,
           .atLeast k (occRowFrom n (r + 1) hr (t₀ + 1))] ∈ st.lines) :
    let B := 3 * (n + 1) ^ 2 + 10
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (K * (120 * B)) ∧
      ∀ k < K,
        .or [(TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) t₀)).neg,
             .atLeast k (occRowFrom n (r + 1) hr t₀)] ∈ st'.lines := by
  intro B
  let a := occ n r (Nat.le_of_lt hr) ⟨t₀, ht₀⟩
  let b := occ n (r + 1) hr ⟨t₀, ht₀⟩
  let as := occRowFrom n r (Nat.le_of_lt hr) (t₀ + 1)
  let bs := occRowFrom n (r + 1) hr (t₀ + 1)
  have ha_eq : occRowFrom n r (Nat.le_of_lt hr) t₀ = a :: as := occRowFrom_cons _ ht₀
  have hb_eq : occRowFrom n (r + 1) hr t₀ = b :: bs := occRowFrom_cons _ ht₀
  have hB_ge : a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
      (TCFormula.or ([] : List (TCFormula (Fin (n + 1) × Fin n)))).subSize ≤ B :=
    subSize_occ_step_le hr ht₀ (by simp)
  let P (L : List (TCFormula (Fin (n + 1) × Fin n))) (k : ℕ) : Prop :=
    .or [(TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) t₀)).neg,
         .atLeast k (occRowFrom n (r + 1) hr t₀)] ∈ L
  exact DepthProof.collect_lt P (fun hsub h => hsub h) (120 * B) K st fun k hk sB hsub => by
    cases k with
    | zero =>
      obtain ⟨sC, eC, hmC⟩ := step_atLeastZero sB (fs := b :: bs) fun _ hy =>
        depth_mem_occRowFrom (hb_eq.symm ▸ hy)
      have hd0' :
          (TCFormula.or [(TCFormula.atLeast 0 (a :: as)).neg, .atLeast 0 (b :: bs)]).depth ≤ 3 :=
        depth_or_pair_le_three _ _
          (by
            rw [TCFormula.depth_neg]
            exact TCFormula.depth_atLeast_le fun _ hy => depth_mem_occRowFrom (ha_eq.symm ▸ hy))
          (TCFormula.depth_atLeast_le fun _ hy => depth_mem_occRowFrom (hb_eq.symm ▸ hy))
      obtain ⟨sD, eD, hmD⟩ := step_weaken sC hmC (fun x hx => by simp_all) hd0'
      refine ⟨sD, (eC.trans eD).mono ?_, ?_⟩
      · simp only [subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg,
          subSize_atLeast_cons] at hB_ge ⊢
        omega
      · dsimp only [P]
        rw [ha_eq, hb_eq]
        exact hmD
    | succ k' =>
      obtain ⟨sC, eC, hmC⟩ := step_atLeast_cons_mono sB (ctx := []) (hsub hab)
        (hsub (hprev (k' + 1) (by omega))) (hsub (hprev k' (by omega)))
        (depth_occ_le _ _ _ _) (depth_occ_le _ _ _ _)
        (fun _ hx => depth_mem_occRowFrom hx) (fun _ hx => depth_mem_occRowFrom hx)
      refine ⟨sC, eC.mono (Nat.mul_le_mul_left 120 hB_ge), ?_⟩
      dsimp only [P]
      rw [ha_eq, hb_eq]
      exact hmC

/-- Suffix monotonicity table for pigeon `r`: derives
`.or [(TCFormula.atLeast k (occRowFrom n r _ t)).neg, .atLeast k (occRowFrom n (r + 1) _ t)]`
for every suffix `t ≤ n` and every `k ≤ n`. -/
theorem derive_suffix_mono {n r : ℕ} {Γ : List (TCFormula (Fin (n + 1) × Fin n))}
    (hr : r < n + 1) (st : DepthProof Γ 3)
    (himp : ∀ j : Fin n, .or [(occ n r (Nat.le_of_lt hr) j).neg, occ n (r + 1) hr j] ∈ st.lines) :
    let B := 3 * (n + 1) ^ 2 + 10
    ∃ st' : DepthProof Γ 3,
      st.Extends st' ((n + 1) * (n + 1) * (120 * B)) ∧
      ∀ t ≤ n, ∀ k ≤ n,
        .or [(TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) t)).neg,
             .atLeast k (occRowFrom n (r + 1) hr t)] ∈ st'.lines := by
  intro B
  let Row (L : List (TCFormula (Fin (n + 1) × Fin n))) (t : ℕ) : Prop :=
    ∀ k ≤ n,
      .or [(TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) t)).neg,
           .atLeast k (occRowFrom n (r + 1) hr t)] ∈ L
  have hbase : ∃ s0 : DepthProof Γ 3, st.Extends s0 ((n + 1) * (120 * B)) ∧ Row s0.lines n := by
    obtain ⟨s0, e0, h0⟩ := derive_empty_atLeast_refl n (n + 1) st
    have hB : 6 ≤ 120 * B := by
      dsimp only [B]
      omega
    refine ⟨s0, e0.mono (Nat.mul_le_mul_left (n + 1) hB), fun k hk => ?_⟩
    rw [occRowFrom_eq_nil, occRowFrom_eq_nil]
    exact h0 k (Nat.lt_succ_of_le hk)
  obtain ⟨st', e, hall⟩ := DepthProof.iterate_suffix Row
    (fun hsub h k hk => hsub (h k hk)) ((n + 1) * (120 * B)) n st hbase
    fun t₀ ht₀ s1 hsub hprev => by
      obtain ⟨s2, e2, h2⟩ := derive_suffix_mono_row hr ht₀ le_rfl s1
        (hsub (himp ⟨t₀, ht₀⟩)) hprev
      exact ⟨s2, e2, fun k hk => h2 k (Nat.lt_succ_of_le hk)⟩
  exact ⟨st', e.mono (le_of_eq (by ring)), hall⟩

end PHPTable

end TC0Frege

end Cslib.Logic.PL
