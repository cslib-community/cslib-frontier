/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.KtTournament.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Surplus-NOT edge rigidity and the 4-level separation at `(6, 5)`

This module establishes the 1-D ancestor-upset recurrence `eval1D`, the exact surplus-`NOT`
edge-rigidity law `tStar` and its inverse `mMax`, exact `Δ = 1` zero-edge-savings DAG rigidity for
all `t₀ ≥ 3`, unconditional `Δ = 2` zero-edge-savings rigidity at `t₀ = 4` (`Φ(C) ≤ 14` for all
circuits with `6` negation gates and `≤ 5` direct edges), the exact 4-level strict separation
`14 < 16 < 17 < 38` at `(t, E) = (6, 5)` with kernel-checked witnesses, and the maximum
direct in-degree trade-off bound.

## Main definitions

* `Cslib.Circuits.Boolean.KtTournament.step1D`, `Cslib.Circuits.Boolean.KtTournament.eval1D`:
  1-D coupled ancestor-upset recurrence `Sᵢ = Sᵢ₋₁ + min (2 ^ dᵢ) Sᵢ₋₁`.
* `Cslib.Circuits.Boolean.KtTournament.phi1DStar`: exact DP maximum of `eval1D` over valid degree
  sequences.
* `Cslib.Circuits.Boolean.KtTournament.tStar`: exact surplus-`NOT` threshold `T*(M)`.
* `Cslib.Circuits.Boolean.KtTournament.mMax`: exact inverse `M_max(Δ) = max {M | T*(M) ≤ Δ}`.
* `Cslib.Circuits.Boolean.KtTournament.TopoDAG.restrictPrefix`: restriction of a topological DAG
  to its first `k` vertices.
* `Cslib.Circuits.Boolean.KtTournament.witnessSixFive`: concrete `13`-input, `6`-NOT, `5`-edge
  circuit achieving `1 + trChain = 14`.
* `Cslib.Circuits.Boolean.KtTournament.grayCodeDAG`: concrete `6`-vertex, `5`-edge topological
  DAG with `phiCap = 16`.
* `Cslib.Circuits.Boolean.KtTournament.grayCodeSeq`: balanced 3-bit Gray-code sequence
  illustrating the joint-monotonicity violation `100 ≤ 101`.

## Main results

* `Cslib.Circuits.Boolean.KtTournament.TopoDAG.phiCap_le_phi1DStar`:
  `phiCap G ≤ phi1DStar t G.edgeCount`.
* `Cslib.Circuits.Boolean.KtTournament.phi1DStar_le_phiDegStar`: `phi1DStar t E ≤ phiDegStar t E`.
* `Cslib.Circuits.Boolean.KtTournament.step1D_swap_le`: adjacent inversion swap never decreases
  `eval1D`.
* `Cslib.Circuits.Boolean.KtTournament.tStar_strictMono`: `tStar` is strictly increasing on `ℕ`.
* `Cslib.Circuits.Boolean.KtTournament.tStar_le_of_circuit`: `|E_dir(C)| ≤ choose t₀ 2 - M` and
  `2 ^ t₀ ≤ 1 + trChain C X` force `t₀ ≤ C.notCount` and `tStar M ≤ C.notCount - t₀`.
* `Cslib.Circuits.Boolean.KtTournament.mMax_spec`: `tStar (mMax Δ) ≤ Δ ∧ Δ < tStar (mMax Δ + 1)`.
* `Cslib.Circuits.Boolean.KtTournament.exists_seq_eval1D_eq_pow`: `tStar M` is exactly attained
  in `eval1D`.
* `Cslib.Circuits.Boolean.KtTournament.phiCap_lt_pow_of_delta_one`: `Δ = 1` saves `0` direct
  edges in `phiCap` for every `t₀ ≥ 3`.
* `Cslib.Circuits.Boolean.KtTournament.edgeCount_ge_choose_of_delta_one`: `Δ = 1` saves `0`
  direct edges for every circuit with `t₀ ≥ 3`.
* `Cslib.Circuits.Boolean.KtTournament.one_add_trChain_le_fourteen_of_six_five`: unconditional
  `Φ(C) ≤ 14` for all circuits with `6` negation gates and `≤ 5` direct edges.
* `Cslib.Circuits.Boolean.KtTournament.edgeCount_ge_choose_of_t0_four_delta_two`: `Δ = 2` saves
  `0` direct edges at `t₀ = 4`.
* `Cslib.Circuits.Boolean.KtTournament.four_level_separation_six_five`: exact 4-level separation
  `14 < 16 < 17 < 38` at `(6, 5)` with kernel-checked witnesses.
* `Cslib.Circuits.Boolean.KtTournament.one_add_trChain_le_of_maxInDeg`: sharp maximum direct
  in-degree upper bound `(t - k + 1) * 2 ^ k`.
* `Cslib.Circuits.Boolean.KtTournament.circuit_tStar_le`: surplus-`NOT` edge-rigidity corollary
  stated directly on canonical `Cslib.Circuits.Circuit Boolean.signature`.

## References

* [R. Beals, T. Nishino, and K. Tanaka, *On the complexity of negation-limited Boolean
  networks*][BealsNishinoTanaka1998]
* [M. J. Fischer, *The complexity of negation-limited networks — a brief survey*][Fischer1975]
* [A. A. Markov, *On the inversion complexity of a system of functions* (J. ACM)][Markov1958]
-/

public section

namespace Cslib.Circuits.Boolean.KtTournament

open Finset

/-! ### 1-D ancestor-upset recurrence and exact DP -/

/-- One step of the 1-D coupled recurrence `S ↦ S + min (2 ^ d) S`. -/
@[expose] def step1D (s d : ℕ) : ℕ :=
  s + min (2 ^ d) s

/-- Fold `step1D` over a list of direct in-degrees starting from `s`. -/
@[expose] def eval1D : ℕ → List ℕ → ℕ
  | s, [] => s
  | s, d :: ds => eval1D (step1D s d) ds

@[simp]
theorem eval1D_nil (s : ℕ) : eval1D s [] = s := rfl

@[simp]
theorem eval1D_cons (s d : ℕ) (ds : List ℕ) : eval1D s (d :: ds) = eval1D (step1D s d) ds := rfl

theorem eval1D_append (s : ℕ) (ds₁ ds₂ : List ℕ) :
    eval1D s (ds₁ ++ ds₂) = eval1D (eval1D s ds₁) ds₂ := by
  induction ds₁ generalizing s with
  | nil => rfl
  | cons d ds ih => exact ih (step1D s d)

theorem step1D_mono_left {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (d : ℕ) : step1D s₁ d ≤ step1D s₂ d := by
  unfold step1D
  exact Nat.add_le_add h (min_le_min le_rfl h)

theorem step1D_mono_right (s : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : step1D s d₁ ≤ step1D s d₂ := by
  unfold step1D
  exact Nat.add_le_add_left (min_le_min (Nat.pow_le_pow_right (by omega) h) le_rfl) s

theorem eval1D_mono_left {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (ds : List ℕ) : eval1D s₁ ds ≤ eval1D s₂ ds := by
  induction ds generalizing s₁ s₂ with
  | nil => exact h
  | cons d ds ih => exact ih (step1D_mono_left h d)

theorem step1D_le_two_mul (s d : ℕ) : step1D s d ≤ 2 * s := by
  unfold step1D
  have := Nat.min_le_right (2 ^ d) s
  omega

theorem step1D_le_add_pow (s d : ℕ) : step1D s d ≤ s + 2 ^ d := by
  unfold step1D
  have := Nat.min_le_left (2 ^ d) s
  omega

theorem step1D_zero (s : ℕ) (hs : 1 ≤ s) : step1D s 0 = s + 1 := by
  unfold step1D
  rw [pow_zero, min_eq_left hs]

theorem eval1D_replicate_zero (s n : ℕ) (hs : 1 ≤ s) : eval1D s (List.replicate n 0) = s + n := by
  induction n generalizing s with
  | zero => simp only [List.replicate_zero, eval1D_nil, add_zero]
  | succ n ih =>
    simp only [List.replicate_succ, eval1D_cons, step1D_zero s hs]
    rw [ih (s + 1) (by omega)]
    omega

theorem eval1D_le_mul_two_pow (s : ℕ) (ds : List ℕ) : eval1D s ds ≤ s * 2 ^ ds.length := by
  induction ds generalizing s with
  | nil => simp only [eval1D_nil, List.length_nil, pow_zero, mul_one, le_rfl]
  | cons d ds ih =>
    simp only [eval1D_cons, List.length_cons, pow_succ]
    calc eval1D (step1D s d) ds
        ≤ step1D s d * 2 ^ ds.length := ih (step1D s d)
      _ ≤ (2 * s) * 2 ^ ds.length := Nat.mul_le_mul_right _ (step1D_le_two_mul s d)
      _ = s * (2 ^ ds.length * 2) := by ring

theorem eval1D_le_add_sum_pow (s : ℕ) (ds : List ℕ) :
    eval1D s ds ≤ s + (ds.map (fun d => 2 ^ d)).sum := by
  induction ds generalizing s with
  | nil => simp only [eval1D_nil, List.map_nil, List.sum_nil, add_zero, le_rfl]
  | cons d ds ih =>
    simp only [eval1D_cons, List.map_cons, List.sum_cons]
    have h1 := ih (step1D s d)
    have h2 := step1D_le_add_pow s d
    omega

theorem eval1D_le_add_len_mul_pow (s k : ℕ) (ds : List ℕ) (h : ∀ d ∈ ds, d ≤ k) :
    eval1D s ds ≤ s + ds.length * 2 ^ k := by
  induction ds generalizing s with
  | nil => simp only [eval1D_nil, List.length_nil, zero_mul, add_zero, le_rfl]
  | cons d ds ih =>
    simp only [eval1D_cons, List.length_cons]
    have hd : d ≤ k := h d (by simp only [List.mem_cons, true_or])
    have h1 := ih (step1D s d) (fun x hx => h x (by simp only [List.mem_cons, hx, or_true]))
    have h2 : step1D s d ≤ s + 2 ^ k :=
      le_trans (step1D_le_add_pow s d) (Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) hd) s)
    rw [Nat.add_mul, one_mul]
    omega

theorem TopoDAG.phiCap_le_eval1D_inDegs {t : ℕ} (G : TopoDAG t) :
    G.phiCap ≤ eval1D 1 ((List.finRange t).map G.inDeg) := by
  rw [← G.prefixSum_self]
  suffices h : ∀ k (hk : k ≤ t),
      G.prefixSum k ≤ eval1D 1
        ((List.finRange k).map fun m : Fin k => G.inDeg ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk⟩) from
    h t le_rfl
  intro k hk
  induction k with
  | zero => simp only [prefixSum_zero, List.finRange_zero, List.map_nil, eval1D_nil, le_rfl]
  | succ k ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, eval1D_append,
      List.map_map]
    dsimp only [Function.comp_def, Fin.val_castSucc, Fin.val_last, eval1D]
    have hprev := ih (Nat.le_of_succ_le hk)
    calc G.prefixSum (k + 1)
        ≤ step1D (G.prefixSum k) (G.inDeg ⟨k, hk⟩) := G.prefixSum_succ_le hk
      _ ≤ step1D _ (G.inDeg ⟨k, hk⟩) := step1D_mono_left hprev _

/-- One DP layer for `phi1DStar` at vertex index `i`. -/
private def phi1DDPStep (i : ℕ) (row : List ℕ) : List ℕ :=
  let maxE := row.length - 1 + i
  (List.range (maxE + 1)).map fun e =>
    ((List.range (i + 1)).map fun d =>
      if d ≤ e then
        match row[e - d]? with
        | some s => if 0 < s then step1D s d else 0
        | none => 0
      else 0).foldl max 0

/-- Full 1-D DP table after `t` vertices. -/
private def phi1DDP : ℕ → List ℕ
  | 0 => [1]
  | i + 1 => phi1DDPStep i (phi1DDP i)

/-- Exact 1-D extremal value `Φ_1D*(t, E)`. -/
def phi1DStar (t E : ℕ) : ℕ :=
  (phi1DDP t).getD E 0

private theorem foldl_max_ge_init (xs : List ℕ) (init : ℕ) : init ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left init x) (ih (max init x))

private theorem le_foldl_max_of_mem {xs : List ℕ} {init a : ℕ} (ha : a ∈ xs) :
    a ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact le_trans (le_max_right init a) (foldl_max_ge_init xs (max init a))
    · exact ih hmem

private theorem phi1DStar_step_ge {t e d : ℕ} (hd : d ≤ t) (hpos : 0 < phi1DStar t e) :
    step1D (phi1DStar t e) d ≤ phi1DStar (t + 1) (e + d) := by
  have he_lt : e < (phi1DDP t).length := by
    by_contra hge
    unfold phi1DStar at hpos
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge),
      Option.getD_none] at hpos
    omega
  have hed_lt : e + d < (phi1DDP t).length - 1 + t + 1 := by omega
  unfold phi1DStar
  rw [phi1DDP, phi1DDPStep]
  have hget : (phi1DDPStep t (phi1DDP t)).getD (e + d) 0 =
      ((List.range (t + 1)).map fun d' =>
        if d' ≤ e + d then
          match (phi1DDP t)[e + d - d']? with
          | some s => if 0 < s then step1D s d' else 0
          | none => 0
        else 0).foldl max 0 := by
    rw [phi1DDPStep, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hed_lt, Option.map_some, Option.getD_some]
  change (phi1DDPStep t (phi1DDP t)).getD (e + d) 0 ≥ _
  rw [hget]
  refine le_foldl_max_of_mem ?_
  refine List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), ?_⟩
  have hle : d ≤ e + d := Nat.le_add_left d e
  simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
  have hsome : (phi1DDP t)[e]? = some (phi1DStar t e) := by
    unfold phi1DStar
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he_lt, Option.getD_some]
  rw [hsome]
  simp only [hpos, ↓reduceIte]
  rfl

theorem eval1D_le_phi1DStar {t : ℕ} (d : Fin t → ℕ) (hd : ∀ i : Fin t, d i ≤ i.val) :
    eval1D 1 ((List.finRange t).map d) ≤ phi1DStar t (∑ i : Fin t, d i) := by
  induction t with
  | zero =>
    simp only [List.finRange_zero, List.map_nil, eval1D_nil, Finset.univ_eq_empty,
      Finset.sum_empty]
    decide
  | succ t ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, eval1D_append,
      List.map_map, Fin.sum_univ_castSucc]
    dsimp only [Function.comp_def, eval1D]
    let d' : Fin t → ℕ := fun i => d i.castSucc
    have hprev := ih d' (fun i => hd i.castSucc)
    have hpos_eval : ∀ (s : ℕ) (xs : List ℕ), 0 < s → 0 < eval1D s xs := by
      intro s xs hs
      induction xs generalizing s with
      | nil => exact hs
      | cons x xs ihx =>
          exact ihx (step1D s x)
            (by unfold step1D; exact Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _))
    have hpos : 0 < phi1DStar t (∑ i : Fin t, d' i) :=
      lt_of_lt_of_le (hpos_eval 1 _ Nat.zero_lt_one) hprev
    calc step1D (eval1D 1 ((List.finRange t).map d')) (d (Fin.last t))
        ≤ step1D (phi1DStar t (∑ i : Fin t, d' i)) (d (Fin.last t)) :=
          step1D_mono_left hprev _
      _ ≤ phi1DStar (t + 1) ((∑ i : Fin t, d' i) + d (Fin.last t)) :=
          phi1DStar_step_ge (hd (Fin.last t)) hpos

/-- Every topological DAG obeys `phiCap G ≤ phi1DStar t G.edgeCount`. -/
theorem TopoDAG.phiCap_le_phi1DStar {t : ℕ} (G : TopoDAG t) :
    G.phiCap ≤ phi1DStar t G.edgeCount := by
  rw [G.edgeCount_eq_sum_inDeg]
  exact le_trans G.phiCap_le_eval1D_inDegs (eval1D_le_phi1DStar G.inDeg G.inDeg_le)

private theorem phi1DStar_witness {t E : ℕ} (hpos : 0 < phi1DStar t E) :
    ∃ d : Fin t → ℕ, (∀ i : Fin t, d i ≤ i.val) ∧ (∑ i : Fin t, d i = E) ∧
      phi1DStar t E ≤ 1 + ∑ i : Fin t, 2 ^ d i := by
  induction t generalizing E with
  | zero =>
    have hE0 : E = 0 := by
      by_contra hne
      unfold phi1DStar phi1DDP at hpos
      cases E with
      | zero => exact hne rfl
      | succ k => simp only [List.getD_cons_succ, List.getD_nil, lt_self_iff_false] at hpos
    subst hE0
    exact ⟨fun i => i.elim0, fun i => i.elim0,
      by simp only [Finset.univ_eq_empty, Finset.sum_empty],
      by simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]; decide⟩
  | succ t ih =>
    have hlt : E < (phi1DDP (t + 1)).length := by
      by_contra hge
      unfold phi1DStar at hpos
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge),
        Option.getD_none] at hpos
      omega
    have hlt' : E < (phi1DDP t).length - 1 + t + 1 := by
      simpa only [phi1DDP, phi1DDPStep, List.length_map, List.length_range] using hlt
    have hval : phi1DStar (t + 1) E =
        ((List.range (t + 1)).map fun d' =>
          if d' ≤ E then
            match (phi1DDP t)[E - d']? with
            | some s => if 0 < s then step1D s d' else 0
            | none => 0
          else 0).foldl max 0 := by
      unfold phi1DStar
      rw [phi1DDP, phi1DDPStep, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hlt', Option.map_some, Option.getD_some]
    -- Find a `d' ≤ t` realizing `phi1DStar (t + 1) E`.
    have hex_d : ∃ d' ∈ List.range (t + 1),
        (if d' ≤ E then
          match (phi1DDP t)[E - d']? with
          | some s => if 0 < s then step1D s d' else 0
          | none => 0
        else 0) = phi1DStar (t + 1) E := by
      have hfold_mem : ∀ (xs : List ℕ) (init : ℕ),
          xs.foldl max init = init ∨ xs.foldl max init ∈ xs := by
        intro xs init
        induction xs generalizing init with
        | nil => exact Or.inl rfl
        | cons x xs ihx =>
          simp only [List.foldl_cons]
          rcases ihx (max init x) with h | h
          · rw [h]
            rcases le_total init x with hle | hle
            · rw [max_eq_right hle]; exact Or.inr (List.mem_cons_self ..)
            · rw [max_eq_left hle]; exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem x h)
      rcases hfold_mem _ 0 with h0 | hmem
      · rw [← hval] at h0; omega
      · rw [← hval] at hmem
        obtain ⟨d', hd'_mem, hd'_eq⟩ := List.mem_map.mp hmem
        exact ⟨d', hd'_mem, hd'_eq⟩
    obtain ⟨d', hd'_mem, hd'_eq⟩ := hex_d
    have hd'_le_t : d' ≤ t := Nat.lt_succ_iff.mp (List.mem_range.mp hd'_mem)
    have hd'_le_E : d' ≤ E := by
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hd'_eq
      omega
    simp only [hd'_le_E, ↓reduceIte] at hd'_eq
    cases hsome : (phi1DDP t)[E - d']? with
    | none => rw [hsome] at hd'_eq; dsimp only at hd'_eq; omega
    | some s =>
      rw [hsome] at hd'_eq
      dsimp only at hd'_eq
      have hs_pos : 0 < s := by
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hd'_eq
        omega
      simp only [hs_pos, ↓reduceIte] at hd'_eq
      have hprev_eq : phi1DStar t (E - d') = s := by
        unfold phi1DStar
        rw [List.getD_eq_getElem?_getD, hsome, Option.getD_some]
      obtain ⟨d0, hd0_bd, hd0_sum, hd0_pow⟩ := ih (by rw [hprev_eq]; exact hs_pos)
      let d1 : Fin (t + 1) → ℕ := Fin.snoc d0 d'
      refine ⟨d1, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [d1, Fin.snoc_last, Fin.val_last]; exact hd'_le_t
        · simp only [d1, Fin.snoc_castSucc, Fin.val_castSucc]; exact hd0_bd j
      · rw [Fin.sum_univ_castSucc]
        simp only [d1, Fin.snoc_castSucc, Fin.snoc_last, hd0_sum]
        omega
      · rw [Fin.sum_univ_castSucc]
        simp only [d1, Fin.snoc_castSucc, Fin.snoc_last]
        rw [← hd'_eq, ← hprev_eq]
        have := step1D_le_add_pow (phi1DStar t (E - d')) d'
        omega

/-- `phi1DStar t E ≤ phiDegStar t E` for all `t, E`. -/
theorem phi1DStar_le_phiDegStar (t E : ℕ) : phi1DStar t E ≤ phiDegStar t E := by
  by_cases hpos : 0 < phi1DStar t E
  · obtain ⟨d, hd_bd, hd_sum, hd_pow⟩ := phi1DStar_witness hpos
    calc phi1DStar t E
        ≤ 1 + ∑ i : Fin t, 2 ^ d i := hd_pow
      _ ≤ phiDegStar t (∑ i : Fin t, d i) := sum_two_pow_le_phiDegStar d hd_bd
      _ = phiDegStar t E := by rw [hd_sum]
  · have : phi1DStar t E = 0 := by omega
    rw [this]
    exact Nat.zero_le _

/-! ### Sorting swap lemma for `eval1D` -/

/-- **Sorting swap lemma.** Swapping an adjacent inversion `d₁ ≥ d₂` in `eval1D` never decreases the
resulting value. -/
theorem step1D_swap_le (s d₁ d₂ : ℕ) (h : d₂ ≤ d₁) :
    step1D (step1D s d₁) d₂ ≤ step1D (step1D s d₂) d₁ := by
  unfold step1D
  have hpow : 2 ^ d₂ ≤ 2 ^ d₁ := Nat.pow_le_pow_right (by omega) h
  by_cases h1 : 2 ^ d₁ ≤ s
  · have h2 : 2 ^ d₂ ≤ s := le_trans hpow h1
    have h1' : 2 ^ d₁ ≤ s + 2 ^ d₂ := le_trans h1 (Nat.le_add_right _ _)
    have h2' : 2 ^ d₂ ≤ s + 2 ^ d₁ := le_trans h2 (Nat.le_add_right _ _)
    rw [min_eq_left h1, min_eq_left h2', min_eq_left h2, min_eq_left h1']
    omega
  · by_cases h2 : 2 ^ d₂ ≤ s
    · have h2' : 2 ^ d₂ ≤ s + s := le_trans h2 (Nat.le_add_right _ _)
      rw [min_eq_right (Nat.le_of_not_le h1), min_eq_left h2', min_eq_left h2]
      rcases le_total (2 ^ d₁) (s + 2 ^ d₂) with hc | hc
      · rw [min_eq_left hc]; omega
      · rw [min_eq_right hc]; have : 1 ≤ 2 ^ d₂ := Nat.one_le_two_pow; linarith
    · rw [min_eq_right (Nat.le_of_not_le h1), min_eq_right (Nat.le_of_not_le h2)]
      exact Nat.add_le_add_left (min_le_min hpow le_rfl) (s + s)

private theorem eval1D_le_orderedInsert (s x : ℕ) (xs : List ℕ) :
    eval1D s (x :: xs) ≤ eval1D s (List.orderedInsert (· ≤ ·) x xs) := by
  induction xs generalizing s with
  | nil => rw [List.orderedInsert_nil]
  | cons y ys ih =>
    rw [List.orderedInsert_cons]
    split_ifs with hxy
    · exact le_rfl
    · calc eval1D s (x :: y :: ys)
          = eval1D (step1D (step1D s x) y) ys := rfl
        _ ≤ eval1D (step1D (step1D s y) x) ys :=
            eval1D_mono_left (step1D_swap_le s x y (by omega)) ys
        _ = eval1D (step1D s y) (x :: ys) := rfl
        _ ≤ eval1D (step1D s y) (List.orderedInsert (· ≤ ·) x ys) := ih (step1D s y)

private theorem eval1D_le_insertionSort (s : ℕ) (xs : List ℕ) :
    eval1D s xs ≤ eval1D s (xs.insertionSort (· ≤ ·)) := by
  induction xs generalizing s with
  | nil => rw [List.insertionSort_nil]
  | cons x xs ih =>
    rw [List.insertionSort_cons]
    calc eval1D s (x :: xs)
        = eval1D (step1D s x) xs := rfl
      _ ≤ eval1D (step1D s x) (xs.insertionSort (· ≤ ·)) := ih (step1D s x)
      _ = eval1D s (x :: xs.insertionSort (· ≤ ·)) := rfl
      _ ≤ eval1D s (List.orderedInsert (· ≤ ·) x (xs.insertionSort (· ≤ ·))) :=
            eval1D_le_orderedInsert s x (xs.insertionSort (· ≤ ·))

/-! ### Exact surplus-`NOT` threshold `tStar` and inverse `mMax` -/

/-- Exact 1-D surplus-`NOT` threshold `T*(M)`: `0` at `M = 0`, and for `M = choose k 2 - r`
(`k ≥ 2`, `0 ≤ r ≤ k - 2`), `2 ^ k - k - 1` if `r = 0` and `2 ^ k - 2 ^ r - k` if `1 ≤ r`. -/
@[expose] def tStar (M : ℕ) : ℕ :=
  if M = 0 then 0
  else
    let k := triCeil M
    let r := Nat.choose k 2 - M
    if r = 0 then 2 ^ k - k - 1 else 2 ^ k - 2 ^ r - k

@[simp]
theorem tStar_zero : tStar 0 = 0 := rfl

@[simp]
theorem tStar_one : tStar 1 = 1 := by
  have htri : triCeil 1 = 2 :=
    triCeil_eq_of_bounds (by decide) (by decide) fun p hp1 hp2 => by interval_cases p; decide
  simp only [tStar, one_ne_zero, ↓reduceIte, htri]
  decide

private theorem two_pow_ge_add_two {k : ℕ} (hk : 2 ≤ k) : k + 2 ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm; decide
    · have := ih (by omega); rw [pow_succ]; omega

private theorem two_mul_le_two_pow {k : ℕ} (hk : 4 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 3
    · subst hm; decide
    · have := ih (by omega); rw [pow_succ]; omega

private theorem choose_two_eq_pred {k : ℕ} (hk : 1 ≤ k) :
    Nat.choose k 2 = Nat.choose (k - 1) 2 + (k - 1) := by
  cases k with
  | zero => omega
  | succ s =>
    simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.choose_one_right]
    exact Nat.add_comm _ _

private theorem two_pow_eq_two_mul_pred {k : ℕ} (hk : 1 ≤ k) : 2 ^ k = 2 * 2 ^ (k - 1) := by
  cases k with
  | zero => omega
  | succ s =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

private theorem two_pow_eq_four_mul_sub_two {k : ℕ} (hk : 2 ≤ k) : 2 ^ k = 4 * 2 ^ (k - 2) := by
  rcases k with _ | _ | s
  · omega
  · omega
  · rw [show s + 1 + 1 - 2 = s by omega, pow_succ, pow_succ]
    ring

private theorem two_pow_eq_eight_mul_sub_three {k : ℕ} (hk : 3 ≤ k) : 2 ^ k = 8 * 2 ^ (k - 3) := by
  rcases k with _ | _ | _ | s
  · omega
  · omega
  · omega
  · rw [show s + 1 + 1 + 1 - 3 = s by omega, pow_succ, pow_succ, pow_succ]
    ring

private theorem le_two_pow_sub_one (s : ℕ) : s ≤ 2 ^ s - 1 := by
  induction s with
  | zero => decide
  | succ m ihm =>
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ]
    omega

private theorem sum_eq_zero_of_all_zero (l : List ℕ) (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.sum_cons, h x (List.mem_cons_self ..), zero_add]
    exact ih fun y hy => h y (List.mem_cons_of_mem x hy)

private theorem sum_pow_of_sum_eq_zero (xs : List ℕ) (h : xs.sum = 0) :
    (xs.map (fun d => 2 ^ d)).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.sum_cons] at h
    have hx0 : x = 0 := by omega
    subst hx0
    simp only [List.map_cons, List.sum_cons, pow_zero, List.length_cons, ih (by omega)]
    omega

theorem tStar_choose_two {k : ℕ} (hk : 2 ≤ k) : tStar (Nat.choose k 2) = 2 ^ k - k - 1 := by
  have hpos : 0 < Nat.choose k 2 := by
    have := Nat.choose_le_choose 2 hk
    have h2 : Nat.choose 2 2 = 1 := by decide
    omega
  have htri : triCeil (Nat.choose k 2) = k := by
    refine triCeil_eq_of_bounds (by omega) le_rfl fun p _ hp => ?_
    have hstep := choose_two_eq_pred (by omega : 1 ≤ k)
    have hmono := Nat.choose_le_choose 2 (show p ≤ k - 1 by omega)
    omega
  unfold tStar
  have hne : Nat.choose k 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte, htri, Nat.sub_self]

theorem tStar_choose_sub {k r : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hr2 : r ≤ k - 2) :
    tStar (Nat.choose k 2 - r) = 2 ^ k - 2 ^ r - k := by
  have hstep := choose_two_eq_pred (by omega : 1 ≤ k)
  have hpos : 0 < Nat.choose k 2 - r := by omega
  have htri : triCeil (Nat.choose k 2 - r) = k := by
    refine triCeil_eq_of_bounds (by omega) (Nat.sub_le _ _) fun p _ hp => ?_
    have hmono := Nat.choose_le_choose 2 (show p ≤ k - 1 by omega)
    omega
  unfold tStar
  have hne : Nat.choose k 2 - r ≠ 0 := by omega
  have hr_eq : Nat.choose k 2 - (Nat.choose k 2 - r) = r := by omega
  have hr_ne : r ≠ 0 := by omega
  simp only [hne, ↓reduceIte, htri, hr_eq, hr_ne]

/-- `tStar` is strictly increasing on `ℕ`. -/
theorem tStar_strictMono : StrictMono tStar := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  by_cases hm0 : m = 0
  · subst hm0; rw [tStar_zero, zero_add, tStar_one]; decide
  · set k := triCeil m
    rcases triCeil_spec m with ⟨hk1, hk2, hk3⟩
    change 1 ≤ k at hk1
    change m ≤ Nat.choose k 2 at hk2
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      have hk1' : k = 1 := by omega
      rw [hk1'] at hk2
      have hc : Nat.choose 1 2 = 0 := by decide
      omega
    have hstep_k := choose_two_eq_pred (by omega : 1 ≤ k)
    have hprev := hk3 (k - 1) (by omega) (by omega)
    set r := Nat.choose k 2 - m
    have hr_le : r ≤ k - 2 := by omega
    by_cases hr0 : r = 0
    · have hm_eq : m = Nat.choose k 2 := by omega
      rw [hm_eq, tStar_choose_two hk_ge2]
      have hstep_succ : Nat.choose (k + 1) 2 = Nat.choose k 2 + k := by
        simpa only [Nat.add_sub_cancel] using choose_two_eq_pred (k := k + 1) (by omega)
      have hm1_eq : Nat.choose k 2 + 1 = Nat.choose (k + 1) 2 - (k - 1) := by omega
      rw [hm1_eq, tStar_choose_sub (by omega) (by omega) (by omega)]
      have hp1 : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
        have h1 := two_pow_eq_two_mul_pred (k := k + 1) (by omega)
        have h2 := two_pow_eq_two_mul_pred (k := k) (by omega)
        simp only [Nat.add_sub_cancel] at h1
        omega
      have hp2 := two_pow_eq_two_mul_pred (k := k) (by omega)
      have hge := two_pow_ge_add_two hk_ge2
      have hp3 : 2 ≤ 2 ^ (k - 1) := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 1 ≤ k - 1 by omega)
        simpa only [pow_one] using this
      omega
    · have hm_eq : m = Nat.choose k 2 - r := by omega
      rw [hm_eq, tStar_choose_sub hk_ge2 (by omega) hr_le]
      by_cases hr1 : r = 1
      · rw [hr1]
        have hm1 : Nat.choose k 2 - 1 + 1 = Nat.choose k 2 := by omega
        rw [hm1, tStar_choose_two hk_ge2]
        have hge := two_pow_ge_add_two hk_ge2
        have h21 : (2 : ℕ) ^ 1 = 2 := by decide
        omega
      · have hm1 : Nat.choose k 2 - r + 1 = Nat.choose k 2 - (r - 1) := by omega
        rw [hm1, tStar_choose_sub hk_ge2 (by omega) (by omega)]
        have hp_r := two_pow_eq_two_mul_pred (k := r) (by omega)
        have hp_k : 4 * 2 ^ r ≤ 2 ^ k := by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show r + 2 ≤ k by omega)
          rw [pow_add] at this
          linarith
        have hpos_r : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
        have hk4 : 2 * k ≤ 2 ^ k := two_mul_le_two_pow (by omega)
        omega

/-- Helper inequality `∑ (2 ^ d - 1) + 1 ≤ 2 ^ (∑ d)`. -/
private theorem sum_two_pow_sub_one_le (xs : List ℕ) :
    (xs.map (fun d => 2 ^ d - 1)).sum + 1 ≤ 2 ^ xs.sum := by
  induction xs with
  | nil => decide
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, pow_add]
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ ds.sum := Nat.one_le_two_pow
    have hsub : 2 ^ d - 1 + 1 = 2 ^ d := Nat.sub_add_cancel h1
    nlinarith

private theorem sum_pow_le_add_pow_sum (xs : List ℕ) :
    (xs.map (fun d => 2 ^ d)).sum ≤ xs.length + 2 ^ xs.sum - 1 := by
  have hadd : (xs.map (fun d => 2 ^ d - 1)).sum + xs.length = (xs.map (fun d => 2 ^ d)).sum := by
    induction xs with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      rw [← ih]
      omega
  have h := sum_two_pow_sub_one_le xs
  omega

/-- Auxiliary sorted-list lemma for the surplus-`NOT` edge-rigidity law. -/
private theorem subcase_two_c {t₀ M : ℕ} (ht₀ : 2 ≤ t₀) (ds : List ℕ)
    (heval : 2 ^ t₀ ≤ eval1D 1 ds)
    (hM_bd : M ≤ Nat.choose t₀ 2) (hsum_le : ds.sum ≤ Nat.choose t₀ 2 - M)
    (hE_small : ds.sum ≤ t₀ - 2) :
    t₀ ≤ ds.length ∧ tStar M ≤ ds.length - t₀ ∧ (4 ≤ t₀ → 2 ≤ ds.length - t₀) := by
  have hlen_ge : t₀ ≤ ds.length := by
    have hmul := eval1D_le_mul_two_pow 1 ds
    rw [one_mul] at hmul
    by_contra hlt
    have hpow : 2 ^ ds.length < 2 ^ t₀ := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hM_le : M ≤ Nat.choose t₀ 2 - ds.sum := by omega
  have htstar_le : tStar M ≤ tStar (Nat.choose t₀ 2 - ds.sum) := tStar_strictMono.monotone hM_le
  have hpow_sum := le_trans heval (eval1D_le_add_sum_pow 1 ds)
  have hsum_bd := sum_pow_le_add_pow_sum ds
  have hposE : 1 ≤ 2 ^ ds.sum := Nat.one_le_two_pow
  by_cases hE0 : ds.sum = 0
  · have hall0 := sum_pow_of_sum_eq_zero ds hE0
    have ht_ge : 2 ^ t₀ ≤ 1 + ds.length := by omega
    rw [hE0, Nat.sub_zero, tStar_choose_two ht₀] at htstar_le
    refine ⟨hlen_ge, by omega, fun ht4 => ?_⟩
    have h2k := two_mul_le_two_pow ht4
    omega
  · have hE1 : 1 ≤ ds.sum := by omega
    rw [tStar_choose_sub ht₀ hE1 hE_small] at htstar_le
    have hΔ : 2 ^ t₀ - 2 ^ ds.sum - t₀ ≤ ds.length - t₀ := by omega
    refine ⟨hlen_ge, le_trans htstar_le hΔ, fun ht4 => ?_⟩
    have hpow4 : 4 * 2 ^ ds.sum ≤ 2 ^ t₀ := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show ds.sum + 2 ≤ t₀ by omega)
      rw [pow_add] at this
      linarith
    have h2 : 2 ≤ 2 ^ ds.sum := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hE1
      simpa only [pow_one] using this
    have h2k := two_mul_le_two_pow ht4
    omega

/-- **Sorted 1-D surplus-`NOT` edge-rigidity law.** -/
theorem tStar_le_of_eval1D_sorted {t₀ M : ℕ} (ht₀ : 1 ≤ t₀) (ds : List ℕ)
    (hsort : ds.Pairwise (· ≤ ·)) (heval : 2 ^ t₀ ≤ eval1D 1 ds)
    (hM_bd : M ≤ Nat.choose t₀ 2) (hsum_le : ds.sum ≤ Nat.choose t₀ 2 - M) :
    t₀ ≤ ds.length ∧ tStar M ≤ ds.length - t₀ := by
  induction t₀ generalizing ds M with
  | zero => omega
  | succ t₀' ih =>
    by_cases hbase : t₀' = 0
    · subst hbase
      have hM0 : M = 0 := by
        have hc : Nat.choose (0 + 1) 2 = 0 := by decide
        omega
      subst hM0
      have hlen : 1 ≤ ds.length := by
        cases ds with
        | nil => simp only [eval1D_nil] at heval; omega
        | cons _ _ => simp only [List.length_cons]; omega
      exact ⟨hlen, by simp only [tStar_zero, Nat.zero_le]⟩
    · set t₀ := t₀' + 1
      have ht₀_ge2 : 2 ≤ t₀ := by omega
      have hlen_pos : 0 < ds.length := by
        cases ds with
        | nil =>
          simp only [eval1D_nil] at heval
          have : 4 ≤ 2 ^ t₀ := by
            simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using
              Nat.pow_le_pow_right (by omega : 1 ≤ 2) ht₀_ge2
          omega
        | cons _ _ => simp only [List.length_cons]; omega
      have hne_nil : ds ≠ [] := List.ne_nil_of_length_pos hlen_pos
      set dt := ds.getLast hne_nil
      have hsplit_last : ds = ds.dropLast ++ [dt] := (List.dropLast_append_getLast hne_nil).symm
      have hstep_choose : Nat.choose t₀ 2 = Nat.choose t₀' 2 + t₀' := by
        have h := choose_two_eq_pred ht₀
        rwa [show t₀ - 1 = t₀' by omega] at h
      by_cases hcase1 : t₀' ≤ dt
      · let pref := ds.dropLast
        have hpref_sort : pref.Pairwise (· ≤ ·) :=
          hsort.sublist (List.dropLast_sublist ds)
        have hpref_eval : 2 ^ t₀' ≤ eval1D 1 pref := by
          rw [hsplit_last, eval1D_append] at heval
          dsimp only [eval1D] at heval
          change 2 ^ t₀ ≤ step1D (eval1D 1 pref) dt at heval
          have h2 := step1D_le_two_mul (eval1D 1 pref) dt
          rw [pow_succ] at heval
          omega
        have hpref_sum : pref.sum + dt = ds.sum := by
          conv_rhs => rw [hsplit_last]
          simp only [List.sum_append, List.sum_singleton, pref]
        have hM_bd' : M ≤ Nat.choose t₀' 2 := by omega
        have hsum_le' : pref.sum ≤ Nat.choose t₀' 2 - M := by omega
        obtain ⟨hl, hd⟩ := ih (by omega) pref hpref_sort hpref_eval hM_bd' hsum_le'
        have hlen_eq : ds.length = pref.length + 1 := by
          conv_lhs => rw [hsplit_last]
          simp only [List.length_append, List.length_singleton, pref]
        exact ⟨by omega, by omega⟩
      · have hdt_le : dt ≤ t₀' - 1 := by omega
        set s := t₀' - dt
        have hs1 : 1 ≤ s := by omega
        have hdt_eq : dt = t₀' - s := by omega
        have hall_le_dt : ∀ d ∈ ds, d ≤ dt := by
          intro d hd
          rw [hsplit_last] at hd
          rcases List.mem_append.mp hd with hmem | hmem
          · have hp := hsplit_last ▸ hsort
            exact (List.pairwise_append.mp hp).2.2 d hmem dt (List.mem_singleton_self dt)
          · rw [List.mem_singleton.mp hmem]
        set a := 2 ^ s
        have ha2 : 2 ≤ a := by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hs1
          simpa only [pow_one] using this
        have ha_mul : a * 2 ^ dt = 2 ^ t₀' := by
          dsimp only [a]
          rw [← pow_add]
          congr 1
          omega
        have ht_gt_a : a < ds.length := by
          by_contra hle
          have hbd := eval1D_le_add_len_mul_pow 1 dt ds hall_le_dt
          have hm : ds.length * 2 ^ dt ≤ a * 2 ^ dt :=
            Nat.mul_le_mul_right _ (Nat.le_of_not_lt hle)
          rw [ha_mul] at hm
          have hpow2 : 2 ≤ 2 ^ t₀' := by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 1 ≤ t₀' by omega)
            simpa only [pow_one] using this
          rw [pow_succ] at heval
          omega
        let p := ds.length - a
        let pref := ds.take p
        let suff := ds.drop p
        have hdecomp : ds = pref ++ suff := (List.take_append_drop p ds).symm
        have hsuff_len : suff.length = a := by
          simp only [suff, List.length_drop, p]; omega
        have hpref_len : pref.length = p := by
          simp only [pref, List.length_take, p]; omega
        have hsum_split : pref.sum + suff.sum = ds.sum := by
          conv_rhs => rw [hdecomp]
          simp only [List.sum_append]
        by_cases h2b : t₀' ≤ suff.sum
        · have hpref_sort : pref.Pairwise (· ≤ ·) := hsort.sublist (List.take_sublist p ds)
          have hpref_eval : 2 ^ t₀' ≤ eval1D 1 pref := by
            rw [hdecomp, eval1D_append] at heval
            have hsuff_le := eval1D_le_add_len_mul_pow (eval1D 1 pref) dt suff
              (fun d hd => hall_le_dt d (List.mem_of_mem_drop hd))
            rw [hsuff_len, ha_mul] at hsuff_le
            rw [pow_succ] at heval
            omega
          have hM_bd' : M ≤ Nat.choose t₀' 2 := by omega
          have hsum_le' : pref.sum ≤ Nat.choose t₀' 2 - M := by omega
          obtain ⟨hl, hd⟩ := ih (by omega) pref hpref_sort hpref_eval hM_bd' hsum_le'
          exact ⟨by omega, by omega⟩
        · have hsuff_small : suff.sum ≤ t₀' - 1 := by omega
          have hhead0 : ∀ d ∈ pref, d = 0 := by
            intro d hd
            have hmem_suff : suff.head (List.ne_nil_of_length_pos (by omega)) ∈ suff :=
              List.head_mem _
            have hle_head : d ≤ suff.head (List.ne_nil_of_length_pos (by omega)) := by
              have hp := hdecomp ▸ hsort
              exact (List.pairwise_append.mp hp).2.2 d hd _ hmem_suff
            suffices hh0 : suff.head (List.ne_nil_of_length_pos (by omega)) = 0 by omega
            by_contra hpos
            have hge1 : 1 ≤ suff.head (List.ne_nil_of_length_pos (by omega)) := by omega
            have hsuff_sort : suff.Pairwise (· ≤ ·) := hsort.sublist (List.drop_sublist p ds)
            have hall_ge1 : ∀ x ∈ suff, 1 ≤ x := by
              cases hs : suff with
              | nil => rw [hs] at hsuff_len; simp only [List.length_nil] at hsuff_len; omega
              | cons y ys =>
                intro x hx
                simp only [hs, List.head_cons] at hge1
                rw [hs] at hsuff_sort
                rcases List.mem_cons.mp hx with rfl | hmem
                · exact hge1
                · exact le_trans hge1 ((List.pairwise_cons.mp hsuff_sort).1 x hmem)
            have hlast_suff : dt = suff.getLast (List.ne_nil_of_length_pos (by omega)) := by
              have h1 : ds.getLast hne_nil =
                  (pref ++ suff).getLast (by rw [← hdecomp]; exact hne_nil) := by
                congr 1
              rw [List.getLast_append_of_ne_nil] at h1
              exact h1
            have hsd : suff = suff.dropLast ++ [dt] := by
              rw [hlast_suff]
              exact (List.dropLast_append_getLast _).symm
            have hdl_len : suff.dropLast.length = a - 1 := by
              simp only [List.length_dropLast, hsuff_len]
            have hdl_sum : a - 1 ≤ suff.dropLast.sum := by
              rw [← hdl_len]
              have : ∀ (l : List ℕ), (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
                intro l hl
                induction l with
                | nil => exact le_rfl
                | cons x xs ihl =>
                  simp only [List.length_cons, List.sum_cons]
                  have h1 := hl x (List.mem_cons_self ..)
                  have h2 := ihl (fun y hy => hl y (List.mem_cons_of_mem x hy))
                  omega
              exact this _ (fun x hx => hall_ge1 x (List.mem_of_mem_dropLast hx))
            have hs_sum : suff.sum = suff.dropLast.sum + dt := by
              conv_lhs => rw [hsd]
              simp only [List.sum_append, List.sum_singleton]
            have hpow_ge : s ≤ a - 1 := le_two_pow_sub_one s
            omega
          have hpref_sum0 : pref.sum = 0 := sum_eq_zero_of_all_zero pref hhead0
          have hE_small : ds.sum ≤ t₀ - 2 := by omega
          have hsc := subcase_two_c ht₀_ge2 ds heval hM_bd hsum_le hE_small
          exact ⟨hsc.1, hsc.2.1⟩

/-- Case-2 strict surplus lemma used in `Δ = 1` rigidity: when `t₀ ≥ 4` and every degree is
`≤ t₀ - 2`, reaching `2 ^ t₀` with at least one missing edge forces `Δ ≥ 2`. -/
theorem two_le_surplus_of_max_le {t₀ : ℕ} (ht₀ : 4 ≤ t₀) (ds : List ℕ)
    (hsort : ds.Pairwise (· ≤ ·)) (hmax : ∀ d ∈ ds, d ≤ t₀ - 2)
    (heval : 2 ^ t₀ ≤ eval1D 1 ds) (hsum_le : ds.sum ≤ Nat.choose t₀ 2 - 1) :
    2 ≤ ds.length - t₀ := by
  have ht₀_ge2 : 2 ≤ t₀ := by omega
  have hlen_pos : 0 < ds.length := by
    cases ds with
    | nil =>
      simp only [eval1D_nil] at heval
      have : 4 ≤ 2 ^ t₀ := by
        simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using
          Nat.pow_le_pow_right (by omega : 1 ≤ 2) ht₀_ge2
      omega
    | cons _ _ => simp only [List.length_cons]; omega
  have hne_nil : ds ≠ [] := List.ne_nil_of_length_pos hlen_pos
  set dt := ds.getLast hne_nil
  have hdt_le : dt ≤ t₀ - 2 := hmax dt (List.getLast_mem hne_nil)
  set t₀' := t₀ - 1
  set s := t₀' - dt
  have hs1 : 1 ≤ s := by omega
  have hall_le_dt : ∀ d ∈ ds, d ≤ dt := by
    intro d hd
    have hsplit : ds = ds.dropLast ++ [dt] := (List.dropLast_append_getLast hne_nil).symm
    rw [hsplit] at hd
    rcases List.mem_append.mp hd with hmem | hmem
    · exact (List.pairwise_append.mp (hsplit ▸ hsort)).2.2 d hmem dt (List.mem_singleton_self dt)
    · rw [List.mem_singleton.mp hmem]
  set a := 2 ^ s
  have ha2 : 2 ≤ a := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hs1
    simpa only [pow_one] using this
  have ha_mul : a * 2 ^ dt = 2 ^ t₀' := by
    dsimp only [a]; rw [← pow_add]; congr 1; omega
  have ht0_succ : t₀ = t₀' + 1 := by omega
  have ht_gt_a : a < ds.length := by
    by_contra hle
    have hbd := eval1D_le_add_len_mul_pow 1 dt ds hall_le_dt
    have hm : ds.length * 2 ^ dt ≤ a * 2 ^ dt :=
      Nat.mul_le_mul_right _ (Nat.le_of_not_lt hle)
    rw [ha_mul] at hm
    have hpow2 : 2 ≤ 2 ^ t₀' := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 1 ≤ t₀' by omega)
      simpa only [pow_one] using this
    rw [ht0_succ, pow_succ] at heval
    omega
  let p := ds.length - a
  let pref := ds.take p
  let suff := ds.drop p
  have hdecomp : ds = pref ++ suff := (List.take_append_drop p ds).symm
  have hsuff_len : suff.length = a := by simp only [suff, List.length_drop, p]; omega
  have hpref_len : pref.length = p := by simp only [pref, List.length_take, p]; omega
  have hsum_split : pref.sum + suff.sum = ds.sum := by
    conv_rhs => rw [hdecomp]; simp only [List.sum_append]
  have hstep_choose : Nat.choose t₀ 2 = Nat.choose t₀' 2 + t₀' :=
    choose_two_eq_pred (by omega : 1 ≤ t₀)
  by_cases h2b : t₀' ≤ suff.sum
  · have hpref_sort : pref.Pairwise (· ≤ ·) := hsort.sublist (List.take_sublist p ds)
    have hpref_eval : 2 ^ t₀' ≤ eval1D 1 pref := by
      rw [hdecomp, eval1D_append] at heval
      have hsuff_le := eval1D_le_add_len_mul_pow (eval1D 1 pref) dt suff
        (fun d hd => hall_le_dt d (List.mem_of_mem_drop hd))
      rw [hsuff_len, ha_mul] at hsuff_le
      rw [ht0_succ, pow_succ] at heval
      omega
    have h1_le : 1 ≤ Nat.choose t₀' 2 := by
      have := Nat.choose_le_choose 2 (show 2 ≤ t₀' by omega)
      have hc : Nat.choose 2 2 = 1 := by decide
      omega
    obtain ⟨hl, hd⟩ := tStar_le_of_eval1D_sorted (by omega) pref hpref_sort hpref_eval h1_le
      (by omega)
    rw [tStar_one] at hd
    omega
  · have hsuff_small : suff.sum ≤ t₀' - 1 := by omega
    have hhead0 : ∀ d ∈ pref, d = 0 := by
      intro d hd
      have hne_s : suff ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hle_head : d ≤ suff.head hne_s :=
        (List.pairwise_append.mp (hdecomp ▸ hsort)).2.2 d hd _ (List.head_mem hne_s)
      suffices hh0 : suff.head hne_s = 0 by omega
      by_contra hpos
      have hge1 : 1 ≤ suff.head hne_s := by omega
      have hsuff_sort : suff.Pairwise (· ≤ ·) := hsort.sublist (List.drop_sublist p ds)
      have hall_ge1 : ∀ x ∈ suff, 1 ≤ x := by
        cases hs : suff with
        | nil => rw [hs] at hsuff_len; simp only [List.length_nil] at hsuff_len; omega
        | cons y ys =>
          intro x hx
          simp only [hs, List.head_cons] at hge1
          rw [hs] at hsuff_sort
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact hge1
          · exact le_trans hge1 ((List.pairwise_cons.mp hsuff_sort).1 x hmem)
      have hlast_suff : dt = suff.getLast hne_s := by
        have h1 : ds.getLast hne_nil =
            (pref ++ suff).getLast (by rw [← hdecomp]; exact hne_nil) := by congr 1
        rw [List.getLast_append_of_ne_nil] at h1
        exact h1
      have hsd : suff = suff.dropLast ++ [dt] := by
        rw [hlast_suff]; exact (List.dropLast_append_getLast _).symm
      have hdl_len : suff.dropLast.length = a - 1 := by
        simp only [List.length_dropLast, hsuff_len]
      have hdl_sum : a - 1 ≤ suff.dropLast.sum := by
        rw [← hdl_len]
        have : ∀ (l : List ℕ), (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
          intro l hl
          induction l with
          | nil => exact le_rfl
          | cons x xs ihl =>
            simp only [List.length_cons, List.sum_cons]
            have h1 := hl x (List.mem_cons_self ..)
            have h2 := ihl (fun y hy => hl y (List.mem_cons_of_mem x hy))
            omega
        exact this _ (fun x hx => hall_ge1 x (List.mem_of_mem_dropLast hx))
      have hs_sum : suff.sum = suff.dropLast.sum + dt := by
        conv_lhs => rw [hsd]; simp only [List.sum_append, List.sum_singleton]
      have hpow_ge : s ≤ a - 1 := le_two_pow_sub_one s
      omega
    have hpref_sum0 : pref.sum = 0 := sum_eq_zero_of_all_zero pref hhead0
    have h1_le : 1 ≤ Nat.choose t₀ 2 := by
      have := Nat.choose_le_choose 2 (show 2 ≤ t₀ by omega)
      have hc : Nat.choose 2 2 = 1 := by decide
      omega
    exact (subcase_two_c ht₀_ge2 ds heval h1_le hsum_le (by omega)).2.2 ht₀

/-- Unsorted 1-D surplus-`NOT` edge-rigidity law via `List.insertionSort`. -/
theorem tStar_le_of_eval1D {t₀ M : ℕ} (ht₀ : 1 ≤ t₀) (ds : List ℕ)
    (heval : 2 ^ t₀ ≤ eval1D 1 ds) (hM_bd : M ≤ Nat.choose t₀ 2)
    (hsum_le : ds.sum ≤ Nat.choose t₀ 2 - M) :
    t₀ ≤ ds.length ∧ tStar M ≤ ds.length - t₀ := by
  have hperm := List.perm_insertionSort (· ≤ ·) ds
  have h := tStar_le_of_eval1D_sorted ht₀ (ds.insertionSort (· ≤ ·))
    (List.pairwise_insertionSort (· ≤ ·) ds)
    (le_trans heval (eval1D_le_insertionSort 1 ds)) hM_bd (by rw [hperm.sum_eq]; exact hsum_le)
  rwa [hperm.length_eq] at h

/-- **Circuit surplus-`NOT` edge-rigidity.** Any circuit `C` achieving
`1 + trChain C X ≥ 2 ^ t₀` with `|E_dir(C)| ≤ choose t₀ 2 - M` must have at least `t₀ + tStar M`
negation gates. -/
theorem tStar_le_of_circuit {n size m t₀ M : ℕ} (ht₀ : 1 ≤ t₀) (C : NotCircuit n size)
    (X : MonoChain n m) (hphi : 2 ^ t₀ ≤ 1 + C.trChain X) (hM_bd : M ≤ Nat.choose t₀ 2)
    (hE : C.directNotDAG.edgeCount ≤ Nat.choose t₀ 2 - M) :
    t₀ ≤ C.notCount ∧ tStar M ≤ C.notCount - t₀ := by
  let ds := (List.finRange C.notCount).map C.directNotDAG.inDeg
  have heval : 2 ^ t₀ ≤ eval1D 1 ds :=
    le_trans hphi (le_trans (C.one_add_trChain_le_phiCap X) C.directNotDAG.phiCap_le_eval1D_inDegs)
  have hsum : ds.sum = C.directNotDAG.edgeCount := rfl
  have hlen : ds.length = C.notCount := by simp only [ds, List.length_map, List.length_finRange]
  have h := tStar_le_of_eval1D ht₀ ds heval hM_bd (hsum ▸ hE)
  rwa [hlen] at h

/-- **Canonical-circuit surplus-`NOT` edge-rigidity.** Any canonical
`Cslib.Circuits.Circuit Boolean.signature n out` achieving
`1 + (NotCircuit.ofCircuit c).trChain X ≥ 2 ^ t₀` with
`|(NotCircuit.ofCircuit c).directNotDAG.edgeCount| ≤ choose t₀ 2 - M` has at least `t₀ + tStar M`
negation gates. -/
theorem circuit_tStar_le {n out m t₀ M : ℕ} (ht₀ : 1 ≤ t₀)
    (c : Circuit Boolean.signature n out) (X : MonoChain n m)
    (hphi : 2 ^ t₀ ≤ 1 + (NotCircuit.ofCircuit c).trChain X) (hM_bd : M ≤ Nat.choose t₀ 2)
    (hE : (NotCircuit.ofCircuit c).directNotDAG.edgeCount ≤ Nat.choose t₀ 2 - M) :
    t₀ ≤ c.notCount ∧ tStar M ≤ c.notCount - t₀ := by
  simpa only [NotCircuit.ofCircuit_notCount] using
    tStar_le_of_circuit ht₀ (NotCircuit.ofCircuit c) X hphi hM_bd hE

/-! ### Fast computable inverse `mMax` (`O(log log Δ)`) -/

/-- Upper-bound binary search helper for `mMax`. -/
private def mMaxBinSearch (delta lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
    if hi ≤ lo then lo
    else
      let mid := (lo + hi + 1) / 2
      if tStar mid ≤ delta then mMaxBinSearch delta mid hi fuel
      else mMaxBinSearch delta lo (mid - 1) fuel

/-- Exact inverse `M_max(Δ) = max {M | T*(M) ≤ Δ}`, running in `O(log log Δ)` steps. -/
def mMax (delta : ℕ) : ℕ :=
  if delta = 0 then 0
  else
    let k := Nat.log2 (delta + 2) + 2
    mMaxBinSearch delta 0 (Nat.choose k 2) (k * 2 + 4)

private theorem mMaxBinSearch_spec (delta lo hi fuel : ℕ) (hlo : tStar lo ≤ delta)
    (hhi : delta < tStar (hi + 1)) (hfuel : hi - lo < 2 ^ fuel) :
    let m := mMaxBinSearch delta lo hi fuel
    tStar m ≤ delta ∧ delta < tStar (m + 1) := by
  induction fuel generalizing lo hi with
  | zero =>
    have heq : hi ≤ lo := by omega
    simp only [mMaxBinSearch]
    refine ⟨hlo, ?_⟩
    exact lt_of_lt_of_le hhi (tStar_strictMono.monotone (by omega))
  | succ fuel ih =>
    simp only [mMaxBinSearch]
    split_ifs with hle hmid
    · exact ⟨hlo, lt_of_lt_of_le hhi (tStar_strictMono.monotone (by omega))⟩
    · refine ih ((lo + hi + 1) / 2) hi hmid hhi ?_
      rw [pow_succ] at hfuel; omega
    · refine ih lo ((lo + hi + 1) / 2 - 1) hlo ?_ ?_
      · have heq : (lo + hi + 1) / 2 - 1 + 1 = (lo + hi + 1) / 2 := by omega
        rw [heq]; omega
      · rw [pow_succ] at hfuel; omega

private theorem choose_two_lt_pow_double (k : ℕ) : Nat.choose k 2 < 2 ^ (k * 2 + 4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : Nat.choose (k + 1) 2 = Nat.choose k 2 + k := by
      simpa only [Nat.add_sub_cancel] using choose_two_eq_pred (k := k + 1) (by omega)
    have hpow : 2 ^ ((k + 1) * 2 + 4) = 4 * 2 ^ (k * 2 + 4) := by
      have heq : (k + 1) * 2 + 4 = (k * 2 + 4) + 2 := by ring
      rw [heq, pow_add]; ring
    have hk_le : k < 2 ^ (k * 2 + 4) := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : 2 ^ k ≤ 2 ^ (k * 2 + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega

/-- Exact characterization `tStar (mMax Δ) ≤ Δ < tStar (mMax Δ + 1)`. -/
theorem mMax_spec (delta : ℕ) : tStar (mMax delta) ≤ delta ∧ delta < tStar (mMax delta + 1) := by
  unfold mMax
  split_ifs with h0
  · subst h0; rw [tStar_zero, zero_add, tStar_one]; decide
  · set k := Nat.log2 (delta + 2) + 2
    have hlog : delta + 2 < 2 ^ (Nat.log2 (delta + 2) + 1) := Nat.lt_log2_self
    have hpow_k : 2 ^ k = 2 * 2 ^ (Nat.log2 (delta + 2) + 1) := by
      dsimp only [k]; rw [pow_succ]; ring
    have hge_k : Nat.log2 (delta + 2) + 1 < 2 ^ (Nat.log2 (delta + 2) + 1) := Nat.lt_two_pow_self
    have hhi_strict : delta < tStar (Nat.choose k 2) := by
      rw [tStar_choose_two (by omega)]
      omega
    have hhi : delta < tStar (Nat.choose k 2 + 1) :=
      lt_trans hhi_strict (tStar_strictMono (Nat.lt_succ_self _))
    exact mMaxBinSearch_spec delta 0 (Nat.choose k 2) (k * 2 + 4)
      (by simp only [tStar_zero, Nat.zero_le]) hhi (choose_two_lt_pow_double k)

/-- Uniqueness characterization of `mMax Δ`, convenient for fast symbolic certificates. -/
theorem mMax_eq_of_bounds {delta m : ℕ} (hle : tStar m ≤ delta) (hlt : delta < tStar (m + 1)) :
    mMax delta = m := by
  rcases mMax_spec delta with ⟨h1, h2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := tStar_strictMono.monotone (show mMax delta + 1 ≤ m by omega)
    omega
  · have := tStar_strictMono.monotone (show m + 1 ≤ mMax delta by omega)
    omega

/-- Edge lower bound form of surplus-`NOT` rigidity:
`|E_dir(C)| ≥ choose t₀ 2 - mMax (C.notCount - t₀)`. -/
theorem edgeCount_ge_of_circuit {n size m t₀ : ℕ} (ht₀ : 1 ≤ t₀) (C : NotCircuit n size)
    (X : MonoChain n m) (hphi : 2 ^ t₀ ≤ 1 + C.trChain X) :
    t₀ ≤ C.notCount ∧ Nat.choose t₀ 2 - mMax (C.notCount - t₀) ≤ C.directNotDAG.edgeCount := by
  have ht₀_le : t₀ ≤ C.notCount := by
    have hcap_le : C.directNotDAG.phiCap ≤ 2 ^ C.notCount := by
      calc C.directNotDAG.phiCap
          ≤ (completeDAG C.notCount).phiCap :=
            TopoDAG.phiCap_mono fun _ _ h => decide_eq_true (C.directNotDAG.edge_lt _ _ h)
        _ = 2 ^ C.notCount := TopoDAG.phiCap_completeDAG C.notCount
    have hpow := le_trans hphi (le_trans (C.one_add_trChain_le_phiCap X) hcap_le)
    by_contra hlt
    have := Nat.pow_lt_pow_right (by omega : 1 < 2) (Nat.lt_of_not_ge hlt)
    omega
  refine ⟨ht₀_le, ?_⟩
  by_contra hlt
  set Δ := C.notCount - t₀
  have hM_bd : mMax Δ + 1 ≤ Nat.choose t₀ 2 := by omega
  have hE : C.directNotDAG.edgeCount ≤ Nat.choose t₀ 2 - (mMax Δ + 1) := by omega
  have hts := (tStar_le_of_circuit ht₀ C X hphi hM_bd hE).2
  have hspec := (mMax_spec Δ).2
  omega

/-- Exact 1-D attainment of `tStar M` for every `t₀ ≥ 1` and `M ≤ Nat.choose t₀ 2`. -/
theorem exists_seq_eval1D_eq_pow {t₀ M : ℕ} (ht₀ : 1 ≤ t₀) (hM : M ≤ Nat.choose t₀ 2) :
    ∃ ds : List ℕ, ds.length = t₀ + tStar M ∧ ds.sum = Nat.choose t₀ 2 - M ∧
      eval1D 1 ds = 2 ^ t₀ := by
  have htail_eval : ∀ (k len : ℕ),
      eval1D (2 ^ k) ((List.range len).map (fun j => k + j)) = 2 ^ (k + len) := by
    intro k len
    induction len generalizing k with
    | zero => simp only [List.range_zero, List.map_nil, eval1D_nil, add_zero]
    | succ len ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, eval1D_cons]
      have hstep : step1D (2 ^ k) (k + 0) = 2 ^ (k + 1) := by
        unfold step1D; rw [add_zero, min_self, pow_succ]; ring
      rw [hstep]
      have hmap : ((List.range len).map ((fun j => k + j) ∘ Nat.succ)) =
          (List.range len).map (fun j => (k + 1) + j) :=
        List.map_congr_left fun j _ => by dsimp only [Function.comp_def]; omega
      rw [hmap, ih (k + 1)]
      congr 1; omega
  have htail_sum : ∀ (k len : ℕ),
      ((List.range len).map (fun j => k + j)).sum + Nat.choose k 2 = Nat.choose (k + len) 2 := by
    intro k len
    induction len with
    | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, zero_add, add_zero]
    | succ len ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
      have hch : Nat.choose (k + (len + 1)) 2 = Nat.choose (k + len) 2 + (k + len) := by
        have heq : k + (len + 1) = (k + len) + 1 := by omega
        rw [heq]
        simpa only [Nat.add_sub_cancel] using choose_two_eq_pred (k := k + len + 1) (by omega)
      omega
  by_cases hM0 : M = 0
  · subst hM0
    refine ⟨(List.range t₀).map (fun j => 0 + j), ?_, ?_, ?_⟩
    · simp only [List.length_map, List.length_range, tStar_zero, add_zero]
    · have hs := htail_sum 0 t₀
      rw [Nat.choose_zero_succ, add_zero, zero_add] at hs
      simpa only [Nat.sub_zero] using hs
    · have he := htail_eval 0 t₀
      simpa only [pow_zero, zero_add] using he
  · set k := triCeil M
    rcases triCeil_spec M with ⟨hk1, hk2, hk3⟩
    change 1 ≤ k at hk1
    change M ≤ Nat.choose k 2 at hk2
    have hkt : k ≤ t₀ := triCeil_le_of_le_choose ht₀ hM
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      have hk1' : k = 1 := by omega
      rw [hk1'] at hk2
      have hc : Nat.choose 1 2 = 0 := by decide
      omega
    have hstep_k := choose_two_eq_pred (by omega : 1 ≤ k)
    have hprev := hk3 (k - 1) (by omega) (by omega)
    set r := Nat.choose k 2 - M
    have hr_le : r ≤ k - 2 := by omega
    by_cases hr0 : r = 0
    · have hM_eq : M = Nat.choose k 2 := by omega
      let ds := List.replicate (2 ^ k - 1) 0 ++ (List.range (t₀ - k)).map (fun j => k + j)
      refine ⟨ds, ?_, ?_, ?_⟩
      · simp only [ds, List.length_append, List.length_replicate, List.length_map,
          List.length_range, hM_eq, tStar_choose_two hk_ge2]
        have := two_pow_ge_add_two hk_ge2
        omega
      · simp only [ds, List.sum_append, List.sum_replicate, smul_eq_mul, mul_zero, zero_add]
        have hs := htail_sum k (t₀ - k)
        have heq : k + (t₀ - k) = t₀ := by omega
        rw [heq] at hs
        omega
      · simp only [ds, eval1D_append, eval1D_replicate_zero 1 _ le_rfl]
        have hp : 1 + (2 ^ k - 1) = 2 ^ k := by
          have := two_pow_ge_add_two hk_ge2; omega
        rw [hp, htail_eval k (t₀ - k)]
        congr 1; omega
    · have hM_eq : M = Nat.choose k 2 - r := by omega
      have hpow_kr : 4 * 2 ^ r ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show r + 2 ≤ k by omega)
        rw [pow_add] at this; linarith
      let ds := List.replicate (2 ^ k - 2 ^ r - 1) 0 ++ [r] ++
        (List.range (t₀ - k)).map (fun j => k + j)
      refine ⟨ds, ?_, ?_, ?_⟩
      · simp only [ds, List.length_append, List.length_replicate, List.length_singleton,
          List.length_map, List.length_range, hM_eq, tStar_choose_sub hk_ge2 (by omega) hr_le]
        have hpr : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        have hkr_le : 2 ^ r + k ≤ 2 ^ k := by
          by_cases hk3 : k = 3
          · have hr1 : r = 1 := by omega
            rw [hk3, hr1]; decide
          · have := two_mul_le_two_pow (by omega : 4 ≤ k)
            omega
        omega
      · simp only [ds, List.sum_append, List.sum_replicate, smul_eq_mul, mul_zero, zero_add,
          List.sum_singleton]
        have hs := htail_sum k (t₀ - k)
        have heq : k + (t₀ - k) = t₀ := by omega
        rw [heq] at hs
        omega
      · simp only [ds, eval1D_append, eval1D_replicate_zero 1 _ le_rfl]
        have hpr : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        have hmid : eval1D (1 + (2 ^ k - 2 ^ r - 1)) [r] = 2 ^ k := by
          dsimp only [eval1D, step1D]
          have hle_s : 2 ^ r ≤ 1 + (2 ^ k - 2 ^ r - 1) := by omega
          rw [min_eq_left hle_s]
          omega
        rw [hmid, htail_eval k (t₀ - k)]
        congr 1; omega

/-! ### Prefix restriction and `Δ = 1` zero-edge-savings rigidity (`t₀ ≥ 3`) -/

/-- Restrict a topological DAG `G : TopoDAG t` to its first `k` vertices (`k ≤ t`). -/
@[expose] def TopoDAG.restrictPrefix {t : ℕ} (G : TopoDAG t) (k : ℕ) (hk : k ≤ t) : TopoDAG k where
  edge j i := G.edge ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩
  edge_lt _ _ h := G.edge_lt _ _ h

private theorem TopoDAG.inDeg_restrictPrefix {t k : ℕ} (G : TopoDAG t) (hk : k ≤ t) (i : Fin k) :
    (G.restrictPrefix k hk).inDeg i = G.inDeg ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ := rfl

private theorem TopoDAG.anc_restrictPrefix {t k : ℕ} (G : TopoDAG t) (hk : k ≤ t) (j i : Fin k) :
    (G.restrictPrefix k hk).anc j i =
      G.anc ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ := by
  suffices h : ∀ (m : ℕ) (i : Fin k), i.val = m →
      (G.restrictPrefix k hk).anc j i =
        G.anc ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ from
    h i.val i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hm
    subst hm
    apply Bool.eq_iff_iff.mpr
    rw [TopoDAG.anc_iff, TopoDAG.anc_iff]
    constructor
    · rintro (h | ⟨u, hlt, hu, hju⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨u.val, Nat.lt_of_lt_of_le u.isLt hk⟩, hlt, hu, by rwa [← ih u.val hlt u rfl]⟩
    · rintro (h | ⟨u, hlt, hu, hju⟩)
      · exact Or.inl h
      · have huk : u.val < k := Nat.lt_trans hlt i.isLt
        exact Or.inr ⟨⟨u.val, huk⟩, hlt, hu, by rw [ih u.val hlt ⟨u.val, huk⟩ rfl]; exact hju⟩

private theorem TopoDAG.capAt_restrictPrefix {t k : ℕ} (G : TopoDAG t) (hk : k ≤ t) (i : Fin k) :
    (G.restrictPrefix k hk).capAt i = G.capAt ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ := by
  suffices h : ∀ (m : ℕ) (i : Fin k), i.val = m →
      (G.restrictPrefix k hk).capAt i = G.capAt ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ from
    h i.val i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hm
    subst hm
    rw [TopoDAG.capAt_eq, TopoDAG.capAt_eq, G.inDeg_restrictPrefix hk i]
    congr 2
    refine Finset.sum_nbij (fun u : Fin k => (⟨u.val, Nat.lt_of_lt_of_le u.isLt hk⟩ : Fin t))
      ?_ ?_ ?_ ?_
    · intro u hu
      rw [TopoDAG.mem_ancFinset] at hu ⊢
      rwa [← G.anc_restrictPrefix hk u i]
    · intro a _ b _ hab
      exact Fin.ext (by simpa only [Fin.ext_iff] using hab)
    · intro u hu
      have hanc : G.anc u ⟨i.val,
          Nat.lt_of_lt_of_le i.isLt hk⟩ = true := TopoDAG.mem_ancFinset.mp hu
      have huk : u.val < k := Nat.lt_trans (TopoDAG.anc_lt hanc) i.isLt
      refine ⟨⟨u.val, huk⟩, ?_, Fin.ext rfl⟩
      rw [Finset.mem_coe, TopoDAG.mem_ancFinset, G.anc_restrictPrefix hk]
      exact hanc
    · intro u hu
      exact ih u.val (TopoDAG.anc_lt (TopoDAG.mem_ancFinset.mp hu)) u rfl

private theorem TopoDAG.phiCap_restrictPrefix {t k : ℕ} (G : TopoDAG t) (hk : k ≤ t) :
    (G.restrictPrefix k hk).phiCap = G.prefixSum k := by
  rw [TopoDAG.phiCap_eq_one_add_sum, TopoDAG.prefixSum_eq]
  congr 1
  refine Finset.sum_nbij (fun i : Fin k => (⟨i.val,
      Nat.lt_of_lt_of_le i.isLt hk⟩ : Fin t)) ?_ ?_ ?_ ?_
  · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, i.isLt, and_self]
  · intro a _ b _ hab; exact Fin.ext (by simpa only [Fin.ext_iff] using hab)
  · intro i hi
    have hik : i.val < k := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.val, hik⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
  · intro i _; exact G.capAt_restrictPrefix hk i

private theorem TopoDAG.edgeCount_restrictPrefix_succ {t k : ℕ} (G : TopoDAG t) (hk : k < t) :
    (G.restrictPrefix (k + 1) (Nat.succ_le_of_lt hk)).edgeCount =
      (G.restrictPrefix k (Nat.le_of_lt hk)).edgeCount + G.inDeg ⟨k, hk⟩ := by
  unfold TopoDAG.edgeCount
  rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton, List.map_map]
  rfl

private theorem TopoDAG.edgeCount_restrictPrefix_self {t : ℕ} (G : TopoDAG t) :
    (G.restrictPrefix t le_rfl).edgeCount = G.edgeCount := rfl

private theorem phiCap_lt_eight_of_four_two (G : TopoDAG 4) (hE : G.edgeCount ≤ 2) :
    G.phiCap < 8 := by
  rw [TopoDAG.phiCap_eq_one_add_sum]
  rw [TopoDAG.edgeCount_eq_sum_inDeg] at hE
  by_cases hex2 : ∃ i : Fin 4, G.inDeg i = 2
  · obtain ⟨i₀, hi₀⟩ := hex2
    have hother : ∀ j ∈ Finset.univ.erase i₀, G.inDeg j = 0 := by
      intro j hj
      have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      rw [← Finset.add_sum_erase _ (G.inDeg) (Finset.mem_univ i₀)] at hE
      have hle := Finset.single_le_sum (f := G.inDeg) (fun _ _ => Nat.zero_le _) hj
      omega
    have hcap_other : ∀ j ∈ Finset.univ.erase i₀, G.capAt j = 1 := by
      intro j hj
      have hle := G.capAt_le_two_pow_inDeg j
      have hge := G.capAt_pos j
      rw [hother j hj, pow_zero] at hle
      omega
    have hanc_eq : G.ancFinset i₀ = G.inNbrs i₀ := by
      ext u
      simp only [TopoDAG.mem_ancFinset, TopoDAG.mem_inNbrs]
      refine ⟨fun h => ?_, TopoDAG.anc_of_edge⟩
      rcases TopoDAG.anc_iff.mp h with hedge | ⟨m, hlt, _, hanc⟩
      · exact hedge
      · have hne : m ≠ i₀ := fun heq => by subst heq; exact lt_irrefl _ hlt
        have hm0 := hother m (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m⟩)
        rcases TopoDAG.anc_iff.mp hanc with h1 | ⟨_, _, h1, _⟩ <;>
          (have hpos : 0 < G.inDeg m := by
            rw [TopoDAG.inDeg_eq_card_inNbrs]
            exact Finset.card_pos.mpr ⟨_, TopoDAG.mem_inNbrs.mpr h1⟩
           omega)
    have hcap_i₀ : G.capAt i₀ ≤ 3 := by
      calc G.capAt i₀
          ≤ 1 + ∑ u ∈ G.ancFinset i₀, G.capAt u := G.capAt_le_one_add_sum_anc i₀
        _ = 1 + ∑ u ∈ G.inNbrs i₀, G.capAt u := by rw [hanc_eq]
        _ = 1 + ∑ _u ∈ G.inNbrs i₀, (1 : ℕ) := by
            congr 1
            refine Finset.sum_congr rfl fun u hu => hcap_other u ?_
            have hne : u ≠ i₀ := fun h => by
              subst h; exact lt_irrefl _ (G.edge_lt _ _ (TopoDAG.mem_inNbrs.mp hu))
            exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u⟩
        _ = 1 + G.inDeg i₀ := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, ← TopoDAG.inDeg_eq_card_inNbrs]
        _ = 3 := by omega
    rw [← Finset.add_sum_erase _ (G.capAt) (Finset.mem_univ i₀)]
    have hrest : ∑ j ∈ Finset.univ.erase i₀, G.capAt j = 3 := by
      have hc : ∑ j ∈ Finset.univ.erase i₀, G.capAt j =
          ∑ _j ∈ Finset.univ.erase i₀, (1 : ℕ) := Finset.sum_congr rfl hcap_other
      rw [hc, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  · push Not at hex2
    have hle1 : ∀ i : Fin 4, G.inDeg i ≤ 1 := by
      intro i
      have hi_le : G.inDeg i ≤ 2 :=
        le_trans (Finset.single_le_sum (f := G.inDeg) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)) hE
      have := hex2 i
      omega
    have hstep_le : ∀ i : Fin 4, G.capAt i ≤ 1 + G.inDeg i := by
      intro i
      have h1 := G.capAt_le_two_pow_inDeg i
      have h2 := hle1 i
      interval_cases (G.inDeg i) <;> simp_all only [pow_zero, pow_one, add_zero, le_rfl]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep_le i
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_fin] at hsum
    omega

private theorem TopoDAG.edgeCount_restrictPrefix_congr {t k₁ k₂ : ℕ} (G : TopoDAG t)
    (hk₁ : k₁ ≤ t) (hk₂ : k₂ ≤ t) (h : k₁ = k₂) :
    (G.restrictPrefix k₁ hk₁).edgeCount = (G.restrictPrefix k₂ hk₂).edgeCount := by
  subst h; rfl

private theorem TopoDAG.phiCap_restrictPrefix_congr {t k₁ k₂ : ℕ} (G : TopoDAG t)
    (hk₁ : k₁ ≤ t) (hk₂ : k₂ ≤ t) (h : k₁ = k₂) :
    (G.restrictPrefix k₁ hk₁).phiCap = (G.restrictPrefix k₂ hk₂).phiCap := by
  subst h; rfl

private theorem TopoDAG.cast_phiCap_edgeCount {t₁ t₂ : ℕ} (h : t₁ = t₂) (G : TopoDAG t₁) :
    (h ▸ G : TopoDAG t₂).phiCap = G.phiCap ∧
      (h ▸ G : TopoDAG t₂).edgeCount = G.edgeCount := by
  subst h; exact ⟨rfl, rfl⟩

/-- **`Δ = 1` zero-edge-savings DAG rigidity.** For every `t₀ ≥ 3` and every
topological DAG `G` on `t₀ + 1` vertices with strictly fewer than `Nat.choose t₀ 2` edges,
`phiCap G < 2 ^ t₀`. -/
theorem phiCap_lt_pow_of_delta_one {t₀ : ℕ} (ht₀ : 3 ≤ t₀) (G : TopoDAG (t₀ + 1))
    (hE : G.edgeCount < Nat.choose t₀ 2) : G.phiCap < 2 ^ t₀ := by
  induction t₀ using Nat.strong_induction_on with
  | _ t₀ ih =>
    by_cases ht3 : t₀ = 3
    · subst ht3
      have hc : Nat.choose 3 2 = 3 := by decide
      exact phiCap_lt_eight_of_four_two G (by omega)
    · have ht4 : 4 ≤ t₀ := by omega
      let last : Fin (t₀ + 1) := ⟨t₀, by omega⟩
      let prev : Fin (t₀ + 1) := ⟨t₀ - 1, by omega⟩
      have hstep_t₀ := choose_two_eq_pred (by omega : 1 ≤ t₀)
      have hE_split1 : G.edgeCount = (G.restrictPrefix t₀ (by omega)).edgeCount + G.inDeg last := by
        simpa only [TopoDAG.edgeCount_restrictPrefix_self] using
          G.edgeCount_restrictPrefix_succ (k := t₀) (by omega)
      by_cases hlast_hi : t₀ - 1 ≤ G.inDeg last
      · have hE' : (G.restrictPrefix ((t₀ - 1) + 1) (by omega)).edgeCount <
            Nat.choose (t₀ - 1) 2 := by
          rw [G.edgeCount_restrictPrefix_congr _ (by omega : t₀ ≤ t₀ + 1) (by omega)]
          omega
        have hih := ih (t₀ - 1) (by omega) (by omega)
          (G.restrictPrefix ((t₀ - 1) + 1) (by omega)) hE'
        have hpref_lt : G.prefixSum t₀ < 2 ^ (t₀ - 1) := by
          rw [← G.phiCap_restrictPrefix (by omega),
            G.phiCap_restrictPrefix_congr _ (by omega : (t₀ - 1) + 1 ≤ t₀ + 1) (by omega)]
          exact hih
        have htop := G.prefixSum_succ_le (k := t₀) (by omega)
        rw [G.prefixSum_self] at htop
        have hmin : min (2 ^ G.inDeg ⟨t₀, by omega⟩) (G.prefixSum t₀) ≤ G.prefixSum t₀ :=
          Nat.min_le_right _ _
        have hpow := two_pow_eq_two_mul_pred (by omega : 1 ≤ t₀)
        omega
      · have hlast_le : G.inDeg last ≤ t₀ - 2 := by omega
        by_cases hprev_le : G.inDeg prev ≤ t₀ - 2
        · by_contra hge
          push Not at hge
          let ds := (List.finRange (t₀ + 1)).map G.inDeg
          have hperm := List.perm_insertionSort (· ≤ ·) ds
          have hall : ∀ d ∈ ds.insertionSort (· ≤ ·), d ≤ t₀ - 2 := by
            intro d hd
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hd)
            by_cases hi1 : i.val = t₀
            · have : i = last := Fin.ext hi1; rw [this]; exact hlast_le
            · by_cases hi2 : i.val = t₀ - 1
              · have : i = prev := Fin.ext hi2; rw [this]; exact hprev_le
              · exact le_trans (G.inDeg_le i) (by omega)
          have h2 := two_le_surplus_of_max_le ht4 (ds.insertionSort (· ≤ ·))
            (List.pairwise_insertionSort (· ≤ ·) ds) hall
            (le_trans hge (le_trans G.phiCap_le_eval1D_inDegs (eval1D_le_insertionSort 1 ds)))
            (by rw [hperm.sum_eq]; exact Nat.le_sub_one_of_lt hE)
          rw [hperm.length_eq] at h2
          have hlen : ds.length = t₀ + 1 := by simp only [ds, List.length_map, List.length_finRange]
          omega
        · have hprev_eq : G.inDeg prev = t₀ - 1 := by
            have := G.inDeg_le prev
            change G.inDeg prev ≤ t₀ - 1 at this
            omega
          by_cases hlast0 : G.inDeg last = 0
          · have hE' : (G.restrictPrefix t₀ (by omega)).edgeCount < Nat.choose t₀ 2 := by omega
            have hne_comp : G.restrictPrefix t₀ (by omega) ≠ completeDAG t₀ := by
              intro h; rw [h, TopoDAG.edgeCount_completeDAG] at hE'; omega
            have hcap' : (G.restrictPrefix t₀ (by omega)).phiCap ≤ 3 * 2 ^ (t₀ - 2) := by
              by_contra hgt
              exact hne_comp (TopoDAG.eq_completeDAG_of_phiCap_gt (by omega) _ (by omega))
            rw [G.phiCap_restrictPrefix] at hcap'
            have htop := G.prefixSum_succ_le (k := t₀) (by omega)
            rw [G.prefixSum_self] at htop
            have hmin : min (2 ^ G.inDeg ⟨t₀, by omega⟩) (G.prefixSum t₀) ≤ 1 := by
              change min (2 ^ G.inDeg last) (G.prefixSum t₀) ≤ 1
              rw [hlast0, pow_zero]; exact Nat.min_le_left _ _
            have hpow := two_pow_eq_four_mul_sub_two (by omega : 2 ≤ t₀)
            have hpos : 2 ≤ 2 ^ (t₀ - 2) := by
              have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 1 ≤ t₀ - 2 by omega)
              simpa only [pow_one] using this
            omega
          · have hE_split2 : (G.restrictPrefix t₀ (by omega)).edgeCount =
                (G.restrictPrefix (t₀ - 1) (by omega)).edgeCount + G.inDeg prev := by
              rw [G.edgeCount_restrictPrefix_congr _ (by omega : (t₀ - 1) + 1 ≤ t₀ + 1) (by omega)]
              exact G.edgeCount_restrictPrefix_succ (k := t₀ - 1) (by omega)
            have hS_prev : G.prefixSum t₀ ≤ 2 * G.prefixSum (t₀ - 1) := by
              have heq : (t₀ - 1) + 1 = t₀ := by omega
              have h := G.prefixSum_succ_le (k := t₀ - 1) (by omega)
              rw [heq] at h
              have := Nat.min_le_right (2 ^ G.inDeg ⟨t₀ - 1, by omega⟩) (G.prefixSum (t₀ - 1))
              omega
            have hS_last : G.phiCap ≤ G.prefixSum t₀ + 2 ^ G.inDeg last := by
              have h := G.prefixSum_succ_le (k := t₀) (by omega)
              rw [G.prefixSum_self] at h
              have := Nat.min_le_left (2 ^ G.inDeg ⟨t₀, by omega⟩) (G.prefixSum t₀)
              change G.phiCap ≤ G.prefixSum t₀ + min (2 ^ G.inDeg last) (G.prefixSum t₀) at h
              change min (2 ^ G.inDeg last) (G.prefixSum t₀) ≤ 2 ^ G.inDeg last at this
              omega
            by_cases hlast_mid : G.inDeg last ≤ t₀ - 3
            · have hE'' : (G.restrictPrefix (t₀ - 1) (by omega)).edgeCount <
                  Nat.choose (t₀ - 1) 2 := by omega
              have hne_comp : G.restrictPrefix (t₀ - 1) (by omega) ≠ completeDAG (t₀ - 1) := by
                intro h; rw [h, TopoDAG.edgeCount_completeDAG] at hE''; omega
              have hcap'' : (G.restrictPrefix (t₀ - 1) (by omega)).phiCap ≤ 3 * 2 ^ (t₀ - 3) := by
                by_contra hgt
                have hgt' : 3 * 2 ^ (t₀ - 1 - 2) <
                    (G.restrictPrefix (t₀ - 1) (by omega)).phiCap := by
                  rw [show t₀ - 1 - 2 = t₀ - 3 by omega]; omega
                exact hne_comp (TopoDAG.eq_completeDAG_of_phiCap_gt (by omega) _ hgt')
              rw [G.phiCap_restrictPrefix] at hcap''
              have hpow_l : 2 ^ G.inDeg last ≤ 2 ^ (t₀ - 3) :=
                Nat.pow_le_pow_right (by omega) hlast_mid
              have hpow := two_pow_eq_eight_mul_sub_three (by omega : 3 ≤ t₀)
              have hpos : 1 ≤ 2 ^ (t₀ - 3) := Nat.one_le_two_pow
              omega
            · have hlast_eq : G.inDeg last = t₀ - 2 := by omega
              have hstep_prev : Nat.choose (t₀ - 1) 2 = Nat.choose (t₀ - 2) 2 + (t₀ - 2) := by
                simpa only [show t₀ - 1 - 1 = t₀ - 2 by omega] using
                  choose_two_eq_pred (k := t₀ - 1) (by omega)
              have hE'' : (G.restrictPrefix (t₀ - 1) (by omega)).edgeCount <
                  Nat.choose (t₀ - 2) 2 := by omega
              by_cases ht4_eq : t₀ = 4
              · subst ht4_eq
                have hc : Nat.choose (4 - 2) 2 = 1 := by decide
                have hE0 : (G.restrictPrefix (4 - 1) (by omega)).edgeCount = 0 := by omega
                have hcap'' : (G.restrictPrefix (4 - 1) (by omega)).phiCap ≤ 4 := by
                  calc (G.restrictPrefix (4 - 1) (by omega)).phiCap
                      ≤ (G.restrictPrefix (4 - 1) (by omega)).phiDeg := TopoDAG.phiCap_le_phiDeg _
                    _ ≤ phiDegStar 3 (G.restrictPrefix (4 - 1) (by omega)).edgeCount :=
                          TopoDAG.phiDeg_le_phiDegStar _
                    _ = 4 := by
                          rw [hE0]
                          have htri : triCeil 3 = 3 :=
                            triCeil_eq_of_bounds (by decide) (by decide) fun p hp1 hp2 => by
                              interval_cases p <;> decide
                          simp only [phiDegStar, show Nat.choose 3 2 - 0 = 3 by decide, htri]
                          decide
                rw [G.phiCap_restrictPrefix] at hcap''
                rw [hlast_eq] at hS_last
                omega
              · have ht5 : 5 ≤ t₀ := by omega
                have hE''_c : (G.restrictPrefix ((t₀ - 2) + 1) (by omega)).edgeCount <
                    Nat.choose (t₀ - 2) 2 := by
                  rw [G.edgeCount_restrictPrefix_congr _ (by omega : t₀ - 1 ≤ t₀ + 1) (by omega)]
                  exact hE''
                have hih := ih (t₀ - 2) (by omega) (by omega)
                  (G.restrictPrefix ((t₀ - 2) + 1) (by omega)) hE''_c
                have hpref_lt : G.prefixSum (t₀ - 1) < 2 ^ (t₀ - 2) := by
                  rw [← G.phiCap_restrictPrefix (by omega),
                    G.phiCap_restrictPrefix_congr _ (by omega : (t₀ - 2) + 1 ≤ t₀ + 1) (by omega)]
                  exact hih
                have hpow := two_pow_eq_four_mul_sub_two (by omega : 2 ≤ t₀)
                rw [hlast_eq] at hS_last
                omega

/-- Circuit corollary of `Δ = 1` rigidity: for all `t₀ ≥ 3`, `Δ = 1` saves `0` direct edges. -/
theorem edgeCount_ge_choose_of_delta_one {n size m t₀ : ℕ} (ht₀ : 3 ≤ t₀)
    (C : NotCircuit n size) (hnot : C.notCount = t₀ + 1) (X : MonoChain n m)
    (hphi : 2 ^ t₀ ≤ 1 + C.trChain X) : Nat.choose t₀ 2 ≤ C.directNotDAG.edgeCount := by
  by_contra hlt
  have h1 := C.one_add_trChain_le_phiCap X
  rcases TopoDAG.cast_phiCap_edgeCount hnot C.directNotDAG with ⟨hcap_eq, hedge_eq⟩
  have h2 := phiCap_lt_pow_of_delta_one ht₀ (hnot ▸ C.directNotDAG) (by omega)
  omega

/-! ### `(6, 5)` joint-monotonicity ceiling & 4-level separation: `14 < 16 < 17 < 38` -/

/-- Every `6`-vertex topological DAG with `≤ 5` edges either has `phiCap ≤ 14` directly or has a
unique vertex `v` of in-degree `3` with the remaining five vertices having in-degree sum `2` and
`capAt` sum `≤ 7`. -/
private theorem phiCap_le_fourteen_or_deg_three (G : TopoDAG 6) (hE : G.edgeCount ≤ 5) :
    G.phiCap ≤ 14 ∨
      ∃ v : Fin 6, G.inDeg v = 3 ∧
        (∑ u ∈ Finset.univ.erase v, G.inDeg u = 2) ∧
        (∀ w ∈ Finset.univ.erase v, G.inDeg w = 2 → v ∉ G.ancFinset w) ∧
        (∑ u ∈ Finset.univ.erase v, G.capAt u ≤ 7) := by
  rw [TopoDAG.edgeCount_eq_sum_inDeg] at hE
  by_cases hex4 : ∃ v : Fin 6, 4 ≤ G.inDeg v
  · left
    obtain ⟨v, hv4⟩ := hex4
    rw [← Finset.add_sum_erase _ (G.inDeg) (Finset.mem_univ v)] at hE
    have hsum1 : ∑ u ∈ Finset.univ.erase v, G.inDeg u ≤ 1 := by omega
    have hstep : ∀ u ∈ Finset.univ.erase v, G.capAt u ≤ 1 + G.inDeg u := by
      intro u hu
      have h1 := G.capAt_le_two_pow_inDeg u
      have h2 := le_trans (Finset.single_le_sum (f := G.inDeg) (fun _ _ => Nat.zero_le _) hu) hsum1
      interval_cases (G.inDeg u) <;> simp_all only [pow_zero, pow_one, add_zero, le_rfl]
    have hrest : ∑ u ∈ Finset.univ.erase v, G.capAt u ≤ 6 := by
      have := Finset.sum_le_sum hstep
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at this
      omega
    have hanc_sub : G.ancFinset v ⊆ Finset.univ.erase v := by
      intro u hu
      refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ u⟩
      subst h; exact lt_irrefl _ (TopoDAG.anc_lt (TopoDAG.mem_ancFinset.mp hu))
    have hv_cap : G.capAt v ≤ 7 :=
      le_trans (G.capAt_le_one_add_sum_anc v)
        (Nat.add_le_add_left (le_trans (Finset.sum_le_sum_of_subset hanc_sub) hrest) 1)
    rw [TopoDAG.phiCap_eq_one_add_sum, ← Finset.add_sum_erase _ (G.capAt) (Finset.mem_univ v)]
    omega
  · push Not at hex4
    by_cases hex3 : ∃ v : Fin 6, G.inDeg v = 3
    · obtain ⟨v, hv3⟩ := hex3
      rw [← Finset.add_sum_erase _ (G.inDeg) (Finset.mem_univ v)] at hE
      have hsum2 : ∑ u ∈ Finset.univ.erase v, G.inDeg u ≤ 2 := by omega
      by_cases hsum_eq2 : ∑ u ∈ Finset.univ.erase v, G.inDeg u = 2
      · by_cases hvw : ∃ w ∈ Finset.univ.erase v, G.inDeg w = 2 ∧ v ∈ G.ancFinset w
        · left
          obtain ⟨w, hw_mem, hw2, hv_anc⟩ := hvw
          have hother : ∀ u ∈ (Finset.univ.erase v).erase w, G.inDeg u = 0 := by
            intro u hu
            rw [← Finset.add_sum_erase _ (G.inDeg) hw_mem] at hsum_eq2
            have := Finset.single_le_sum (f := G.inDeg) (fun _ _ => Nat.zero_le _) hu
            omega
          have hcap_other : ∀ u ∈ (Finset.univ.erase v).erase w, G.capAt u = 1 := by
            intro u hu
            have h1 := G.capAt_le_two_pow_inDeg u
            have h2 := G.capAt_pos u
            rw [hother u hu, pow_zero] at h1
            omega
          have hanc_v_sub : G.ancFinset v ⊆ (Finset.univ.erase v).erase w := by
            intro u hu
            have huv : u.val < v.val := TopoDAG.anc_lt (TopoDAG.mem_ancFinset.mp hu)
            have hvw_lt : v.val < w.val := TopoDAG.anc_lt (TopoDAG.mem_ancFinset.mp hv_anc)
            refine Finset.mem_erase.mpr ⟨fun h => ?_,
              Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ u⟩⟩
            · subst h; omega
            · subst h; omega
          have hrest4 : ∑ u ∈ (Finset.univ.erase v).erase w, G.capAt u = 4 := by
            have hc : ∑ u ∈ (Finset.univ.erase v).erase w, G.capAt u =
                ∑ _u ∈ (Finset.univ.erase v).erase w, (1 : ℕ) := Finset.sum_congr rfl hcap_other
            rw [hc, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.card_erase_of_mem hw_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_fin]
          have hcap_v : G.capAt v ≤ 5 :=
            le_trans (G.capAt_le_one_add_sum_anc v)
              (Nat.add_le_add_left (le_trans (Finset.sum_le_sum_of_subset hanc_v_sub)
                (le_of_eq hrest4)) 1)
          have hcap_w : G.capAt w ≤ 4 := by
            have := G.capAt_le_two_pow_inDeg w; rw [hw2] at this; exact this
          rw [TopoDAG.phiCap_eq_one_add_sum,
            ← Finset.add_sum_erase _ (G.capAt) (Finset.mem_univ v),
            ← Finset.add_sum_erase _ (G.capAt) hw_mem]
          omega
        · right
          push Not at hvw
          refine ⟨v, hv3, hsum_eq2, hvw, ?_⟩
          by_cases hex2 : ∃ w ∈ Finset.univ.erase v, G.inDeg w = 2
          · obtain ⟨w, hw_mem, hw2⟩ := hex2
            have hv_not : v ∉ G.ancFinset w := hvw w hw_mem hw2
            have hother : ∀ u ∈ (Finset.univ.erase v).erase w, G.inDeg u = 0 := by
              intro u hu
              rw [← Finset.add_sum_erase _ (G.inDeg) hw_mem] at hsum_eq2
              have := Finset.single_le_sum (f := G.inDeg) (fun _ _ => Nat.zero_le _) hu
              omega
            have hcap_other : ∀ u ∈ (Finset.univ.erase v).erase w, G.capAt u = 1 := by
              intro u hu
              have h1 := G.capAt_le_two_pow_inDeg u
              have h2 := G.capAt_pos u
              rw [hother u hu, pow_zero] at h1
              omega
            have hanc_eq : G.ancFinset w = G.inNbrs w := by
              ext u
              simp only [TopoDAG.mem_ancFinset, TopoDAG.mem_inNbrs]
              refine ⟨fun h => ?_, TopoDAG.anc_of_edge⟩
              rcases TopoDAG.anc_iff.mp h with hedge | ⟨m, hlt, hm_edge, hanc⟩
              · exact hedge
              · have hmv : m ≠ v := fun heq => hv_not (TopoDAG.mem_ancFinset.mpr
                  (heq ▸ TopoDAG.anc_of_edge hm_edge))
                have hmw : m ≠ w := fun heq => by subst heq; exact lt_irrefl _ hlt
                have hm0 := hother m (Finset.mem_erase.mpr
                  ⟨hmw, Finset.mem_erase.mpr ⟨hmv, Finset.mem_univ m⟩⟩)
                rcases TopoDAG.anc_iff.mp hanc with h1 | ⟨_, _, h1, _⟩ <;>
                  (have hpos : 0 < G.inDeg m := by
                    rw [TopoDAG.inDeg_eq_card_inNbrs]
                    exact Finset.card_pos.mpr ⟨_, TopoDAG.mem_inNbrs.mpr h1⟩
                   omega)
            have hcap_w : G.capAt w ≤ 3 := by
              calc G.capAt w
                  ≤ 1 + ∑ u ∈ G.ancFinset w, G.capAt u := G.capAt_le_one_add_sum_anc w
                _ = 1 + ∑ u ∈ G.inNbrs w, G.capAt u := by rw [hanc_eq]
                _ = 1 + ∑ _u ∈ G.inNbrs w, (1 : ℕ) := by
                    congr 1
                    refine Finset.sum_congr rfl fun u hu => hcap_other u ?_
                    have huv : u ≠ v := fun heq => hv_not (TopoDAG.mem_ancFinset.mpr
                      (heq ▸ TopoDAG.anc_of_edge (TopoDAG.mem_inNbrs.mp hu)))
                    have huw : u ≠ w := fun heq => by
                      subst heq; exact lt_irrefl _ (G.edge_lt _ _ (TopoDAG.mem_inNbrs.mp hu))
                    exact Finset.mem_erase.mpr ⟨huw, Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩⟩
                _ = 1 + G.inDeg w := by
                    rw [Finset.sum_const, smul_eq_mul, mul_one, ← TopoDAG.inDeg_eq_card_inNbrs]
                _ = 3 := by omega
            rw [← Finset.add_sum_erase _ (G.capAt) hw_mem]
            have hrest : ∑ u ∈ (Finset.univ.erase v).erase w, G.capAt u = 4 := by
              have hc : ∑ u ∈ (Finset.univ.erase v).erase w, G.capAt u =
                  ∑ _u ∈ (Finset.univ.erase v).erase w, (1 : ℕ) := Finset.sum_congr rfl hcap_other
              rw [hc, Finset.sum_const, smul_eq_mul, mul_one,
                Finset.card_erase_of_mem hw_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_fin]
            omega
          · push Not at hex2
            have hstep : ∀ u ∈ Finset.univ.erase v, G.capAt u ≤ 1 + G.inDeg u := by
              intro u hu
              have h1 := G.capAt_le_two_pow_inDeg u
              have h2 := le_trans (Finset.single_le_sum (f := G.inDeg)
                (fun _ _ => Nat.zero_le _) hu) hsum2
              have hne := hex2 u hu
              have hle1 : G.inDeg u ≤ 1 := by omega
              interval_cases (G.inDeg u) <;> simp_all only [pow_zero, pow_one, add_zero, le_rfl]
            have htot := Finset.sum_le_sum hstep
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at htot
            omega
      · left
        have hsum1 : ∑ u ∈ Finset.univ.erase v, G.inDeg u ≤ 1 := by omega
        have hstep : ∀ u ∈ Finset.univ.erase v, G.capAt u ≤ 1 + G.inDeg u := by
          intro u hu
          have h1 := G.capAt_le_two_pow_inDeg u
          have h2 := le_trans (Finset.single_le_sum (f := G.inDeg)
            (fun _ _ => Nat.zero_le _) hu) hsum1
          interval_cases (G.inDeg u) <;> simp_all only [pow_zero, pow_one, add_zero, le_rfl]
        have hrest : ∑ u ∈ Finset.univ.erase v, G.capAt u ≤ 6 := by
          have := Finset.sum_le_sum hstep
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at this
          omega
        have hanc_sub : G.ancFinset v ⊆ Finset.univ.erase v := by
          intro u hu
          refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ u⟩
          subst h; exact lt_irrefl _ (TopoDAG.anc_lt (TopoDAG.mem_ancFinset.mp hu))
        have hv_cap : G.capAt v ≤ 7 :=
          le_trans (G.capAt_le_one_add_sum_anc v)
            (Nat.add_le_add_left (le_trans (Finset.sum_le_sum_of_subset hanc_sub) hrest) 1)
        rw [TopoDAG.phiCap_eq_one_add_sum,
          ← Finset.add_sum_erase _ (G.capAt) (Finset.mem_univ v)]
        omega
    · left
      push Not at hex3
      have hstep : ∀ i : Fin 6, 2 * G.capAt i ≤ 2 + 3 * G.inDeg i := by
        intro i
        have h1 := G.capAt_le_two_pow_inDeg i
        have h2 : G.inDeg i ≤ 2 := by have := hex4 i; have := hex3 i; omega
        interval_cases (G.inDeg i) <;> omega
      have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.card_fin, ← Finset.mul_sum] at htot
      rw [TopoDAG.phiCap_eq_one_add_sum]
      omega

/-- Exact upper bound `phiCap G ≤ 16` for every `6`-vertex topological DAG with `≤ 5` edges. -/
theorem phiCap_le_sixteen_of_six_five (G : TopoDAG 6) (hE : G.edgeCount ≤ 5) : G.phiCap ≤ 16 := by
  rcases phiCap_le_fourteen_or_deg_three G hE with h14 | ⟨v, hv3, _, _, hrest⟩
  · omega
  · rw [TopoDAG.phiCap_eq_one_add_sum,
      ← Finset.add_sum_erase _ (G.capAt) (Finset.mem_univ v)]
    have hv_cap : G.capAt v ≤ 8 := by
      have := G.capAt_le_two_pow_inDeg v; rw [hv3] at this; exact this
    omega

/-- Key 3-case pigeonhole lemma: if `v` has direct predecessors `{b, c, w}` where `c` has unique
direct predecessor `b`, `w` has `inDeg = 0`, and `|dropSteps X c| ≥ 3`, then
`|minFlipSteps X v| ≤ 6`. -/
private theorem card_minFlipSteps_le_six_of_chain {n size m : ℕ} (C : NotCircuit n size)
    (X : MonoChain n m) {v b c w : Fin C.notCount}
    (hNv : C.directNotDAG.inNbrs v = {b, c, w})
    (hNc : C.directNotDAG.inNbrs c = {b})
    (hNw : C.directNotDAG.inDeg w = 0)
    (hc3 : 3 ≤ (C.dropSteps X c).card) : (C.minFlipSteps X v).card ≤ 6 := by
  classical
  let emb : Fin (C.dropSteps X c).card ↪o Fin m := (C.dropSteps X c).orderEmbOfFin rfl
  let t₁ : Fin m := emb ⟨0, by omega⟩
  let t₂ : Fin m := emb ⟨1, by omega⟩
  let t₃ : Fin m := emb ⟨2, by omega⟩
  have ht₁_mem : t₁ ∈ C.dropSteps X c := Finset.orderEmbOfFin_mem _ rfl _
  have ht₂_mem : t₂ ∈ C.dropSteps X c := Finset.orderEmbOfFin_mem _ rfl _
  have ht₃_mem : t₃ ∈ C.dropSteps X c := Finset.orderEmbOfFin_mem _ rfl _
  have ht₁_lt_t₂ : t₁.val < t₂.val := emb.strictMono (by simp only [Fin.lt_def]; omega)
  have ht₂_lt_t₃ : t₂.val < t₃.val := emb.strictMono (by simp only [Fin.lt_def]; omega)
  -- Between `t₂` and `t₃`, `c` rises `0 → 1` at some `s₂`, forcing `b(s₂.succ) = false` and
  -- `c(s₂.succ) = true`.
  have hd₂ : C.evalNot (X.pts t₂.succ) c = false := (NotCircuit.mem_dropSteps.mp ht₂_mem).2
  have hd₃ : C.evalNot (X.pts t₃.castSucc) c = true := (NotCircuit.mem_dropSteps.mp ht₃_mem).1
  have hex_s₂ : ∃ s₂ : Fin m, t₂.val < s₂.val ∧ s₂.val < t₃.val ∧
      C.evalNot (X.pts s₂.succ) b = false ∧ C.evalNot (X.pts s₂.succ) c = true := by
    obtain ⟨s₂, hs₂_gt, hs₂_lt, hsf, hst⟩ := C.exists_rise_between X c ht₂_lt_t₃ hd₂ hd₃
    have hbf : C.evalNot (X.pts s₂.succ) b = false := by
      cases hb : C.evalNot (X.pts s₂.succ) b with
      | false => rfl
      | true =>
        have hanti := C.evalNot_anti_of_inNbrs (X.mono s₂) (i := c) fun u hu => by
          have hum : u ∈ ({b} : Finset (Fin C.notCount)) := hNc ▸ TopoDAG.mem_inNbrs.mpr hu
          rw [Finset.mem_singleton.mp hum, hb]
          exact Bool.le_true _
        rw [hst, hsf] at hanti
        exact absurd (hanti rfl) Bool.noConfusion
    exact ⟨s₂, hs₂_gt, hs₂_lt, hbf, hst⟩
  obtain ⟨s₂, hs₂_gt, _, hbs₂, hcs₂⟩ := hex_s₂
  have hno_ff : ∀ r : Fin m, r.val ≤ s₂.val →
      ¬(C.evalNot (X.pts r.castSucc) b = false ∧ C.evalNot (X.pts r.castSucc) c = false) := by
    intro r hr ⟨hbr, hcr⟩
    have hanti := C.evalNot_anti_of_inNbrs
      (X.mono_le (a := r.castSucc) (b := s₂.succ)
        (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
      (i := c) fun u hu => by
        have hum : u ∈ ({b} : Finset (Fin C.notCount)) := hNc ▸ TopoDAG.mem_inNbrs.mpr hu
        rw [Finset.mem_singleton.mp hum, hbr, hbs₂]
    rw [hcs₂, hcr] at hanti
    exact absurd (hanti rfl) Bool.noConfusion
  have hct₁ : C.evalNot (X.pts t₁.succ) c = false := (NotCircuit.mem_dropSteps.mp ht₁_mem).2
  have hno_tt : ∀ r : Fin m, t₁.val < r.val →
      ¬(C.evalNot (X.pts r.castSucc) b = true ∧ C.evalNot (X.pts r.castSucc) c = true) := by
    intro r hr ⟨hbr, hcr⟩
    have hanti := C.evalNot_anti_of_inNbrs
      (X.mono_le (a := t₁.succ) (b := r.castSucc)
        (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
      (i := c) fun u hu => by
        have hum : u ∈ ({b} : Finset (Fin C.notCount)) := hNc ▸ TopoDAG.mem_inNbrs.mpr hu
        rw [Finset.mem_singleton.mp hum, hbr]
        exact Bool.le_true _
    rw [hcr, hct₁] at hanti
    exact absurd (hanti rfl) Bool.noConfusion
  -- Anti-monotonicity of isolated `w`.
  have hw_anti : ∀ a₁ a₂ : Fin (m + 1), a₁.val ≤ a₂.val →
      C.evalNot (X.pts a₂) w ≤ C.evalNot (X.pts a₁) w := by
    intro a₁ a₂ hle
    refine C.evalNot_anti_of_inNbrs (X.mono_le hle) fun u hu => ?_
    rw [TopoDAG.inDeg_eq_card_inNbrs, Finset.card_eq_zero] at hNw
    have : u ∈ (∅ : Finset (Fin C.notCount)) := hNw ▸ TopoDAG.mem_inNbrs.mpr hu
    exact absurd this (Finset.notMem_empty u)
  let S := C.minFlipSteps X v
  let St := S.filter (fun r => C.evalNot (X.pts r.castSucc) w = true)
  let Sf := S.filter (fun r => C.evalNot (X.pts r.castSucc) w = false)
  have hcard_split : (C.minFlipSteps X v).card = St.card + Sf.card := by
    have heq : Sf = S.filter (fun r => ¬(C.evalNot (X.pts r.castSucc) w = true)) := by
      ext r; simp only [Sf, Finset.mem_filter, Bool.not_eq_true]
    have hsum := Finset.sum_filter_add_sum_filter_not S
      (fun r => C.evalNot (X.pts r.castSucc) w = true) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    rw [heq]
    exact hsum.symm
  have hlt_tf : ∀ r₁ ∈ St, ∀ r₂ ∈ Sf, r₁.val < r₂.val := by
    intro r₁ hr₁ r₂ hr₂
    have hw1 := (Finset.mem_filter.mp hr₁).2
    have hw2 := (Finset.mem_filter.mp hr₂).2
    by_contra hge
    have hle := hw_anti r₂.castSucc r₁.castSucc (by simp only [Fin.val_castSucc]; omega)
    rw [hw1, hw2] at hle
    exact absurd (hle rfl) Bool.noConfusion
  let bc : Fin m → Bool × Bool := fun r =>
    (C.evalNot (X.pts r.castSucc) b, C.evalNot (X.pts r.castSucc) c)
  have hinj_fiber : ∀ (val : Bool),
      Set.InjOn bc (S.filter (fun r => C.evalNot (X.pts r.castSucc) w = val) : Set (Fin m)) := by
    intro val r₁ hr₁ r₂ hr₂ heq
    have hS₁ := (Finset.mem_filter.mp hr₁).1
    have hw₁ := (Finset.mem_filter.mp hr₁).2
    have hS₂ := (Finset.mem_filter.mp hr₂).1
    have hw₂ := (Finset.mem_filter.mp hr₂).2
    have hb_eq : C.evalNot (X.pts r₁.castSucc) b = C.evalNot (X.pts r₂.castSucc) b :=
      congrArg Prod.fst heq
    have hc_eq : C.evalNot (X.pts r₁.castSucc) c = C.evalNot (X.pts r₂.castSucc) c :=
      congrArg Prod.snd heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
    · exact C.not_inNbrs_le_of_minFlipSteps_lt X v hS₁ hS₂ hlt fun u hu => by
        have hum : u ∈ ({b, c, w} : Finset (Fin C.notCount)) := hNv ▸ TopoDAG.mem_inNbrs.mpr hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hum
        rcases hum with rfl | rfl | rfl
        · rw [hb_eq]
        · rw [hc_eq]
        · rw [hw₁, hw₂]
    · exact C.not_inNbrs_le_of_minFlipSteps_lt X v hS₂ hS₁ hgt fun u hu => by
        have hum : u ∈ ({b, c, w} : Finset (Fin C.notCount)) := hNv ▸ TopoDAG.mem_inNbrs.mpr hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hum
        rcases hum with rfl | rfl | rfl
        · rw [hb_eq]
        · rw [hc_eq]
        · rw [hw₁, hw₂]
  have hSt_le4 : St.card ≤ 4 := by
    calc St.card = (St.image bc).card := (Finset.card_image_of_injOn (hinj_fiber true)).symm
      _ ≤ Fintype.card (Bool × Bool) := Finset.card_le_univ _
      _ = 4 := by decide
  have hSf_le4 : Sf.card ≤ 4 := by
    calc Sf.card = (Sf.image bc).card := (Finset.card_image_of_injOn (hinj_fiber false)).symm
      _ ≤ Fintype.card (Bool × Bool) := Finset.card_le_univ _
      _ = 4 := by decide
  by_cases hff : (false, false) ∈ St.image bc
  · obtain ⟨r₀, hr₀, hbc₀⟩ := Finset.mem_image.mp hff
    have hbr₀ : C.evalNot (X.pts r₀.castSucc) b = false := congrArg Prod.fst hbc₀
    have hcr₀ : C.evalNot (X.pts r₀.castSucc) c = false := congrArg Prod.snd hbc₀
    have hsub : Sf.image bc ⊆ {(false, false), (true, false)} := by
      intro p hp
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
      have hlt := hlt_tf r₀ hr₀ r hr
      have hanti := C.evalNot_anti_of_inNbrs
        (X.mono_le (a := r₀.castSucc) (b := r.castSucc) (by simp only [Fin.val_castSucc]; omega))
        (i := c) fun u hu => by
          have hum : u ∈ ({b} : Finset (Fin C.notCount)) := hNc ▸ TopoDAG.mem_inNbrs.mpr hu
          rw [Finset.mem_singleton.mp hum, hbr₀]
          exact Bool.false_le _
      rw [hcr₀] at hanti
      have hcr : C.evalNot (X.pts r.castSucc) c = false := by
        cases hc : C.evalNot (X.pts r.castSucc) c with
        | false => rfl
        | true => rw [hc] at hanti; exact absurd (hanti rfl) Bool.noConfusion
      simp only [bc, hcr, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true]
      cases C.evalNot (X.pts r.castSucc) b <;> simp only [or_true, true_or]
    have hSf_le2 : Sf.card ≤ 2 := by
      calc Sf.card = (Sf.image bc).card := (Finset.card_image_of_injOn (hinj_fiber false)).symm
        _ ≤ ({(false, false), (true, false)} : Finset (Bool × Bool)).card :=
            Finset.card_le_card hsub
        _ = 2 := by decide
    omega
  · by_cases htt : (true, true) ∈ Sf.image bc
    · obtain ⟨r₀, hr₀, hbc₀⟩ := Finset.mem_image.mp htt
      have hbr₀ : C.evalNot (X.pts r₀.castSucc) b = true := congrArg Prod.fst hbc₀
      have hcr₀ : C.evalNot (X.pts r₀.castSucc) c = true := congrArg Prod.snd hbc₀
      have hsub : St.image bc ⊆ {(true, true), (false, true)} := by
        intro p hp
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
        have hlt := hlt_tf r hr r₀ hr₀
        have hanti := C.evalNot_anti_of_inNbrs
          (X.mono_le (a := r.castSucc) (b := r₀.castSucc) (by simp only [Fin.val_castSucc]; omega))
          (i := c) fun u hu => by
            have hum : u ∈ ({b} : Finset (Fin C.notCount)) := hNc ▸ TopoDAG.mem_inNbrs.mpr hu
            rw [Finset.mem_singleton.mp hum, hbr₀]
            exact Bool.le_true _
        rw [hcr₀] at hanti
        have hcr : C.evalNot (X.pts r.castSucc) c = true := by
          cases hc : C.evalNot (X.pts r.castSucc) c with
          | true => rfl
          | false => rw [hc] at hanti; exact absurd (hanti rfl) Bool.noConfusion
        simp only [bc, hcr, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true]
        cases C.evalNot (X.pts r.castSucc) b <;> simp only [or_true, true_or]
      have hSt_le2 : St.card ≤ 2 := by
        calc St.card = (St.image bc).card := (Finset.card_image_of_injOn (hinj_fiber true)).symm
          _ ≤ ({(true, true), (false, true)} : Finset (Bool × Bool)).card :=
              Finset.card_le_card hsub
          _ = 2 := by decide
      omega
    · have hSt_le3 : St.card ≤ 3 := by
        calc St.card = (St.image bc).card := (Finset.card_image_of_injOn (hinj_fiber true)).symm
          _ ≤ (Finset.univ.erase (false, false) : Finset (Bool × Bool)).card :=
              Finset.card_le_card (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hff⟩)
          _ = 3 := by decide
      have hSf_le3 : Sf.card ≤ 3 := by
        calc Sf.card = (Sf.image bc).card := (Finset.card_image_of_injOn (hinj_fiber false)).symm
          _ ≤ (Finset.univ.erase (true, true) : Finset (Bool × Bool)).card :=
              Finset.card_le_card (Finset.subset_erase.mpr ⟨Finset.subset_univ _, htt⟩)
          _ = 3 := by decide
      omega

private theorem phiCap_le_fourteen_or_deg_three_of_eq {t : ℕ} (ht : t = 6) (G : TopoDAG t)
    (hE : G.edgeCount ≤ 5) :
    G.phiCap ≤ 14 ∨
      ∃ v : Fin t, G.inDeg v = 3 ∧
        (∑ u ∈ Finset.univ.erase v, G.inDeg u = 2) ∧
        (∑ u ∈ Finset.univ.erase v, G.capAt u ≤ 7) := by
  subst ht
  rcases phiCap_le_fourteen_or_deg_three G hE with h14 | ⟨v, hv3, hsum2, _, hrest⟩
  · exact Or.inl h14
  · exact Or.inr ⟨v, hv3, hsum2, hrest⟩

/-- **Unconditional `(6, 5)` joint-monotonicity ceiling.** Every circuit `C` (on
any number of inputs and of arbitrary size) with `6` negation gates and at most `5` direct edges
satisfies `1 + trChain C X ≤ 14` on every monotone chain `X`. -/
theorem one_add_trChain_le_fourteen_of_six_five {n size m : ℕ} (C : NotCircuit n size)
    (hnot : C.notCount = 6) (hE : C.directNotDAG.edgeCount ≤ 5) (X : MonoChain n m) :
    1 + C.trChain X ≤ 14 := by
  rcases phiCap_le_fourteen_or_deg_three_of_eq hnot C.directNotDAG hE with
    h14 | ⟨v, hv3, hsum2, hrest_cap⟩
  · exact le_trans (C.one_add_trChain_le_phiCap X) h14
  · have hrest_flip : ∑ u ∈ Finset.univ.erase v, (C.minFlipSteps X u).card ≤ 7 :=
      le_trans (Finset.sum_le_sum fun u _ => C.card_minFlipSteps_le_capAt X u) hrest_cap
    suffices hv_flip : (C.minFlipSteps X v).card ≤ 6 by
      have htr := C.trChain_le_sum_minFlipSteps X
      rw [← Finset.add_sum_erase _ (fun i => (C.minFlipSteps X i).card) (Finset.mem_univ v)]
        at htr
      omega
    by_cases hdrop5 : ∑ u ∈ C.directNotDAG.inNbrs v, (C.dropSteps X u).card ≤ 5
    · exact le_trans (C.card_minFlipSteps_le_dropSteps X v)
        (le_trans (C.card_dropSteps_le_inNbrs X v) (by omega))
    · have hdrop6 : 6 ≤ ∑ u ∈ C.directNotDAG.inNbrs v, (C.dropSteps X u).card := by omega
      have hdrop0 : ∀ u : Fin C.notCount, C.directNotDAG.inDeg u = 0 →
          (C.dropSteps X u).card ≤ 1 := by
        intro u hu0
        have h := C.card_dropSteps_le_inNbrs X u
        rw [TopoDAG.inDeg_eq_card_inNbrs, Finset.card_eq_zero] at hu0
        rw [hu0, Finset.sum_empty] at h
        exact h
      have hNv_sub : C.directNotDAG.inNbrs v ⊆ Finset.univ.erase v := by
        intro u hu
        refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ u⟩
        subst h; exact lt_irrefl _ (C.directNotDAG.edge_lt _ _ (TopoDAG.mem_inNbrs.mp hu))
      have hNv_card : (C.directNotDAG.inNbrs v).card = 3 := by
        rw [← TopoDAG.inDeg_eq_card_inNbrs, hv3]
      -- Rule out `∃ w ∈ erase v, inDeg w = 2`: `dropSteps` over `inNbrs v` is `≤ 3 + 1 + 1 = 5`.
      have hno2 : ∀ u ∈ Finset.univ.erase v, C.directNotDAG.inDeg u ≤ 1 := by
        intro u hu
        have hle2 := le_trans (Finset.single_le_sum (f := C.directNotDAG.inDeg)
          (fun _ _ => Nat.zero_le _) hu) (le_of_eq hsum2)
        by_contra hgt
        have hu2 : C.directNotDAG.inDeg u = 2 := by omega
        have hother0 : ∀ z ∈ (Finset.univ.erase v).erase u, C.directNotDAG.inDeg z = 0 := by
          intro z hz
          rw [← Finset.add_sum_erase _ (C.directNotDAG.inDeg) hu] at hsum2
          have := Finset.single_le_sum (f := C.directNotDAG.inDeg) (fun _ _ => Nat.zero_le _) hz
          omega
        by_cases hu_mem : u ∈ C.directNotDAG.inNbrs v
        · have huv_lt : u.val < v.val := C.directNotDAG.edge_lt _ _ (TopoDAG.mem_inNbrs.mp hu_mem)
          have hNu_sub : C.directNotDAG.inNbrs u ⊆ (Finset.univ.erase v).erase u := by
            intro z hz
            have hzu := C.directNotDAG.edge_lt _ _ (TopoDAG.mem_inNbrs.mp hz)
            exact Finset.mem_erase.mpr ⟨fun h => by subst h; omega,
              Finset.mem_erase.mpr ⟨fun h => by subst h; omega, Finset.mem_univ z⟩⟩
          have hdu3 : (C.dropSteps X u).card ≤ 3 := by
            calc (C.dropSteps X u).card
                ≤ 1 + ∑ z ∈ C.directNotDAG.inNbrs u, (C.dropSteps X z).card :=
                  C.card_dropSteps_le_inNbrs X u
              _ ≤ 1 + ∑ _z ∈ C.directNotDAG.inNbrs u, (1 : ℕ) :=
                  Nat.add_le_add_left
                    (Finset.sum_le_sum fun z hz => hdrop0 z (hother0 z (hNu_sub hz))) 1
              _ = 1 + C.directNotDAG.inDeg u := by
                  rw [Finset.sum_const, smul_eq_mul, mul_one, ← TopoDAG.inDeg_eq_card_inNbrs]
              _ = 3 := by omega
          rw [← Finset.add_sum_erase _ (fun z => (C.dropSteps X z).card) hu_mem] at hdrop6
          have hrem : ∑ z ∈ (C.directNotDAG.inNbrs v).erase u, (C.dropSteps X z).card ≤ 2 := by
            calc ∑ z ∈ (C.directNotDAG.inNbrs v).erase u, (C.dropSteps X z).card
                ≤ ∑ _z ∈ (C.directNotDAG.inNbrs v).erase u, (1 : ℕ) :=
                  Finset.sum_le_sum fun z hz => hdrop0 z (hother0 z
                    (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,
                      hNv_sub (Finset.mem_erase.mp hz).2⟩))
              _ = 2 := by
                  rw [Finset.sum_const, smul_eq_mul, mul_one,
                    Finset.card_erase_of_mem hu_mem, hNv_card]
          omega
        · have hrem : ∑ z ∈ C.directNotDAG.inNbrs v, (C.dropSteps X z).card ≤ 3 := by
            calc ∑ z ∈ C.directNotDAG.inNbrs v, (C.dropSteps X z).card
                ≤ ∑ _z ∈ C.directNotDAG.inNbrs v, (1 : ℕ) :=
                  Finset.sum_le_sum fun z hz => hdrop0 z (hother0 z
                    (Finset.mem_erase.mpr ⟨fun h => hu_mem (h ▸ hz), hNv_sub hz⟩))
              _ = 3 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hNv_card]
          omega
      -- Every vertex in `erase v` has `inDeg ≤ 1`, and their sum is `2`, so exactly two have
      -- `inDeg = 1`. To get `∑_{u ∈ inNbrs v} dropSteps(u) ≥ 6`, some `c ∈ inNbrs v` must have
      -- `dropSteps(c) ≥ 3`, whose unique predecessor `b` has `inDeg b = 1` and `b ∈ inNbrs v`.
      have hdrop_le2_of_pred0 : ∀ u ∈ Finset.univ.erase v,
          (∀ p ∈ C.directNotDAG.inNbrs u, C.directNotDAG.inDeg p = 0) →
          (C.dropSteps X u).card ≤ 2 := by
        intro u hu hp0
        have hu1 := hno2 u hu
        calc (C.dropSteps X u).card
            ≤ 1 + ∑ p ∈ C.directNotDAG.inNbrs u, (C.dropSteps X p).card :=
              C.card_dropSteps_le_inNbrs X u
          _ ≤ 1 + ∑ _p ∈ C.directNotDAG.inNbrs u, (1 : ℕ) :=
              Nat.add_le_add_left (Finset.sum_le_sum fun p hp => hdrop0 p (hp0 p hp)) 1
          _ = 1 + C.directNotDAG.inDeg u := by
              rw [Finset.sum_const, smul_eq_mul, mul_one, ← TopoDAG.inDeg_eq_card_inNbrs]
          _ ≤ 2 := by omega
      have hex_c : ∃ c ∈ C.directNotDAG.inNbrs v, 3 ≤ (C.dropSteps X c).card := by
        by_contra hall
        push Not at hall
        have hle2 : ∑ u ∈ C.directNotDAG.inNbrs v, (C.dropSteps X u).card ≤ 5 := by
          have hex_zero : ∃ w ∈ C.directNotDAG.inNbrs v, C.directNotDAG.inDeg w = 0 := by
            by_contra hall1
            push Not at hall1
            have hge3 : 3 ≤ ∑ u ∈ C.directNotDAG.inNbrs v, C.directNotDAG.inDeg u := by
              calc 3 = ∑ _u ∈ C.directNotDAG.inNbrs v, (1 : ℕ) := by
                    rw [Finset.sum_const, smul_eq_mul, mul_one, hNv_card]
                _ ≤ ∑ u ∈ C.directNotDAG.inNbrs v, C.directNotDAG.inDeg u :=
                    Finset.sum_le_sum fun u hu => by have := hall1 u hu; omega
            have := Finset.sum_le_sum_of_subset (f := C.directNotDAG.inDeg) hNv_sub
            omega
          obtain ⟨w, hw_mem, hw0⟩ := hex_zero
          rw [← Finset.add_sum_erase _ (fun u => (C.dropSteps X u).card) hw_mem]
          have h1 := hdrop0 w hw0
          have h2 : ∑ u ∈ (C.directNotDAG.inNbrs v).erase w, (C.dropSteps X u).card ≤ 4 := by
            calc ∑ u ∈ (C.directNotDAG.inNbrs v).erase w, (C.dropSteps X u).card
                ≤ ∑ _u ∈ (C.directNotDAG.inNbrs v).erase w, (2 : ℕ) :=
                  Finset.sum_le_sum fun u hu => by
                    have := hall u (Finset.mem_erase.mp hu).2; omega
              _ = 4 := by
                  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hw_mem, hNv_card]
          omega
        omega
      obtain ⟨c, hc_mem, hc3⟩ := hex_c
      have hc1 : C.directNotDAG.inDeg c = 1 := by
        have h1 := hno2 c (hNv_sub hc_mem)
        by_contra hne
        have := hdrop0 c (by omega)
        omega
      have hNc_card : (C.directNotDAG.inNbrs c).card = 1 := by
        rw [← TopoDAG.inDeg_eq_card_inNbrs, hc1]
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hNc_card
      have hbc_lt : b.val < c.val :=
        C.directNotDAG.edge_lt _ _ (TopoDAG.mem_inNbrs.mp (hb_eq ▸ Finset.mem_singleton_self b))
      have hcv_lt : c.val < v.val := C.directNotDAG.edge_lt _ _ (TopoDAG.mem_inNbrs.mp hc_mem)
      have hb_erase : b ∈ Finset.univ.erase v :=
        Finset.mem_erase.mpr ⟨fun h => by subst h; omega, Finset.mem_univ b⟩
      have hb1 : C.directNotDAG.inDeg b = 1 := by
        have h1 := hno2 b hb_erase
        by_contra hne
        have hb0 : C.directNotDAG.inDeg b = 0 := by omega
        have := hdrop_le2_of_pred0 c (hNv_sub hc_mem) fun p hp => by
          rw [hb_eq, Finset.mem_singleton] at hp; rw [hp]; exact hb0
        omega
      have hother0 : ∀ u ∈ (Finset.univ.erase v).erase c, u ≠ b → C.directNotDAG.inDeg u = 0 := by
        intro u hu hub
        have hb_mem2 : b ∈ (Finset.univ.erase v).erase c :=
          Finset.mem_erase.mpr ⟨fun h => by subst h; omega, hb_erase⟩
        rw [← Finset.add_sum_erase _ (C.directNotDAG.inDeg) (hNv_sub hc_mem),
          ← Finset.add_sum_erase _ (C.directNotDAG.inDeg) hb_mem2] at hsum2
        have := Finset.single_le_sum (f := C.directNotDAG.inDeg) (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hub, hu⟩)
        omega
      have hdb_le2 : (C.dropSteps X b).card ≤ 2 := by
        refine hdrop_le2_of_pred0 b hb_erase fun p hp => ?_
        have hpb := C.directNotDAG.edge_lt _ _ (TopoDAG.mem_inNbrs.mp hp)
        exact hother0 p (Finset.mem_erase.mpr ⟨fun h => by subst h; omega,
          Finset.mem_erase.mpr ⟨fun h => by subst h; omega, Finset.mem_univ p⟩⟩)
          (fun h => by subst h; omega)
      have hdc_le3 : (C.dropSteps X c).card ≤ 3 := by
        have h := C.card_dropSteps_le_inNbrs X c
        rw [hb_eq, Finset.sum_singleton] at h
        omega
      have hb_mem_Nv : b ∈ C.directNotDAG.inNbrs v := by
        by_contra hnot_b
        rw [← Finset.add_sum_erase _ (fun u => (C.dropSteps X u).card) hc_mem] at hdrop6
        have hrem : ∑ u ∈ (C.directNotDAG.inNbrs v).erase c, (C.dropSteps X u).card ≤ 2 := by
          calc ∑ u ∈ (C.directNotDAG.inNbrs v).erase c, (C.dropSteps X u).card
              ≤ ∑ _u ∈ (C.directNotDAG.inNbrs v).erase c, (1 : ℕ) :=
                Finset.sum_le_sum fun u hu => hdrop0 u (hother0 u
                  (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1,
                    hNv_sub (Finset.mem_erase.mp hu).2⟩)
                  (fun h => hnot_b (h ▸ (Finset.mem_erase.mp hu).2)))
            _ = 2 := by
                rw [Finset.sum_const, smul_eq_mul, mul_one,
                  Finset.card_erase_of_mem hc_mem, hNv_card]
        omega
      have hrem_card : (((C.directNotDAG.inNbrs v).erase c).erase b).card = 1 := by
        have hbc_ne : b ≠ c := fun h => by subst h; omega
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc_ne, hb_mem_Nv⟩),
          Finset.card_erase_of_mem hc_mem, hNv_card]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem_card
      have hw_mem_er : w ∈ ((C.directNotDAG.inNbrs v).erase c).erase b :=
        hw_eq ▸ Finset.mem_singleton_self w
      have hwb : w ≠ b := (Finset.mem_erase.mp hw_mem_er).1
      have hwc : w ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem_er).2).1
      have hw_Nv : w ∈ C.directNotDAG.inNbrs v :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem_er).2).2
      have hw0 : C.directNotDAG.inDeg w = 0 :=
        hother0 w (Finset.mem_erase.mpr ⟨hwc, hNv_sub hw_Nv⟩) hwb
      have hNv_eq : C.directNotDAG.inNbrs v = {b, c, w} := by
        ext u
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hu
          by_cases hub : u = b
          · exact Or.inl hub
          · by_cases huc : u = c
            · exact Or.inr (Or.inl huc)
            · have : u ∈ ({w} : Finset (Fin C.notCount)) :=
                hw_eq ▸ Finset.mem_erase.mpr ⟨hub, Finset.mem_erase.mpr ⟨huc, hu⟩⟩
              exact Or.inr (Or.inr (Finset.mem_singleton.mp this))
        · rintro (rfl | rfl | rfl)
          · exact hb_mem_Nv
          · exact hc_mem
          · exact hw_Nv
      exact card_minFlipSteps_le_six_of_chain C X hNv_eq hb_eq hw0 hc3

/-- Corollary: `Δ = 2` saves `0` direct edges at `t₀ = 4` (`2 ^ 4 = 16`). -/
theorem edgeCount_ge_choose_of_t0_four_delta_two {n size m : ℕ} (C : NotCircuit n size)
    (hnot : C.notCount = 6) (X : MonoChain n m) (hphi : 16 ≤ 1 + C.trChain X) :
    Nat.choose 4 2 ≤ C.directNotDAG.edgeCount := by
  by_contra hlt
  have hc : Nat.choose 4 2 = 6 := by decide
  have := one_add_trChain_le_fourteen_of_six_five C hnot (by omega) X
  omega

/-! ### Explicit kernel-checked witnesses for `14 < 16 < 17 < 38` at `(6, 5)` -/

/-- Explicit `13`-input, `6`-NOT, `5`-edge bottom-heavy circuit (`K_3` + `2`-LSB + `2` isolated
`NOT`s) achieving `1 + trChain = 14` on `canonicalChain 13`. -/
@[expose] def witnessSixFive : NotCircuit 13 40 where
  gates k :=
    match k.val, k.isLt with
    | 0, _ => .input ⟨0, by decide⟩
    | 1, _ => .input ⟨1, by decide⟩
    | 2, _ => .input ⟨2, by decide⟩
    | 3, _ => .input ⟨3, by decide⟩
    | 4, _ => .input ⟨4, by decide⟩
    | 5, _ => .input ⟨5, by decide⟩
    | 6, _ => .input ⟨6, by decide⟩
    | 7, _ => .input ⟨7, by decide⟩
    | 8, _ => .input ⟨8, by decide⟩
    | 9, _ => .input ⟨9, by decide⟩
    | 10, _ => .input ⟨10, by decide⟩
    | 11, _ => .input ⟨11, by decide⟩
    | 12, _ => .input ⟨12, by decide⟩
    | 13, _ => .not ⟨7, by decide⟩
    | 14, _ => .and ⟨3, by decide⟩ ⟨13, by decide⟩
    | 15, _ => .or ⟨14, by decide⟩ ⟨9, by decide⟩
    | 16, _ => .not ⟨15, by decide⟩
    | 17, _ => .and ⟨1, by decide⟩ ⟨13, by decide⟩
    | 18, _ => .and ⟨17, by decide⟩ ⟨16, by decide⟩
    | 19, _ => .and ⟨5, by decide⟩ ⟨13, by decide⟩
    | 20, _ => .and ⟨8, by decide⟩ ⟨16, by decide⟩
    | 21, _ => .or ⟨18, by decide⟩ ⟨19, by decide⟩
    | 22, _ => .or ⟨21, by decide⟩ ⟨20, by decide⟩
    | 23, _ => .or ⟨22, by decide⟩ ⟨10, by decide⟩
    | 24, _ => .not ⟨23, by decide⟩
    | 25, _ => .and ⟨0, by decide⟩ ⟨16, by decide⟩
    | 26, _ => .and ⟨25, by decide⟩ ⟨24, by decide⟩
    | 27, _ => .and ⟨2, by decide⟩ ⟨16, by decide⟩
    | 28, _ => .and ⟨4, by decide⟩ ⟨24, by decide⟩
    | 29, _ => .or ⟨26, by decide⟩ ⟨27, by decide⟩
    | 30, _ => .or ⟨29, by decide⟩ ⟨28, by decide⟩
    | 31, _ => .or ⟨30, by decide⟩ ⟨6, by decide⟩
    | 32, _ => .not ⟨31, by decide⟩
    | 33, _ => .not ⟨11, by decide⟩
    | 34, _ => .not ⟨12, by decide⟩
    | 35, _ => .or ⟨13, by decide⟩ ⟨16, by decide⟩
    | 36, _ => .or ⟨35, by decide⟩ ⟨24, by decide⟩
    | 37, _ => .or ⟨36, by decide⟩ ⟨32, by decide⟩
    | 38, _ => .or ⟨37, by decide⟩ ⟨33, by decide⟩
    | 39, _ => .or ⟨38, by decide⟩ ⟨34, by decide⟩
    | _ + 40, hk => absurd hk (by omega)
  outputs := [⟨39, by decide⟩]

/-- Local linear-time wire evaluator used only to kernel-check `witnessSixFive` without exposing
`NotCircuit.evalWire`'s internal fuel helper. -/
private def evalTable {n size : ℕ} (C : NotCircuit n size) (x : Fin n → Bool) :
    (m : ℕ) → m ≤ size → List Bool
  | 0, _ => []
  | m + 1, hm =>
    let prev := evalTable C x m (Nat.le_of_succ_le hm)
    let v : Bool :=
      match C.gates ⟨m, hm⟩ with
      | .input i => x i
      | .const b => b
      | .and a b => prev.getD a.val false && prev.getD b.val false
      | .or a b => prev.getD a.val false || prev.getD b.val false
      | .not a => !prev.getD a.val false
    prev ++ [v]

private theorem list_append_singleton_getD_lt {prev : List Bool} {v : Bool} {k : ℕ}
    (hk : k < prev.length) : (prev ++ [v]).getD k false = prev.getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem list_append_singleton_getD_eq {prev : List Bool} {v : Bool} {k : ℕ}
    (hk : prev.length = k) : (prev ++ [v]).getD k false = v := by
  subst hk
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private theorem evalTable_spec {n size : ℕ} (C : NotCircuit n size) (x : Fin n → Bool) :
    ∀ (m : ℕ) (hm : m ≤ size),
      (evalTable C x m hm).length = m ∧
      ∀ (w : Fin m), (evalTable C x m hm).getD w.val false =
        C.evalWire x ⟨w.val, Nat.lt_of_lt_of_le w.isLt hm⟩
  | 0, _ => ⟨rfl, fun w => Fin.elim0 w⟩
  | m + 1, hm => by
    obtain ⟨hlen, hget⟩ := evalTable_spec C x m (Nat.le_of_succ_le hm)
    refine ⟨by simp only [evalTable, List.length_append, List.length_singleton, hlen], fun w => ?_⟩
    by_cases hw : w.val < m
    · have hlt : w.val < (evalTable C x m (Nat.le_of_succ_le hm)).length := by omega
      simpa only [evalTable, list_append_singleton_getD_lt hlt] using hget ⟨w.val, hw⟩
    · have hwm : w.val = m := by omega
      have hfin : (⟨w.val, Nat.lt_of_lt_of_le w.isLt hm⟩ : Fin size) = ⟨m, hm⟩ := Fin.ext hwm
      rw [hfin, hwm, evalTable, list_append_singleton_getD_eq hlen, NotCircuit.evalWire_eq_match]
      cases C.gates ⟨m, hm⟩ with
      | input _ | const _ => rfl
      | and a b | or a b => dsimp only; rw [hget a, hget b]
      | not a => dsimp only; rw [hget a]

/-- Local linear-time monotone-reachability evaluator for `witnessSixFive_edgeCount`. -/
private def reachTable {n size : ℕ} (C : NotCircuit n size) (p : Fin C.notCount) :
    (m : ℕ) → m ≤ size → List Bool
  | 0, _ => []
  | m + 1, hm =>
    let prev := reachTable C p m (Nat.le_of_succ_le hm)
    let v : Bool :=
      match C.gates ⟨m, hm⟩ with
      | .input _ | .const _ => false
      | .and a b | .or a b => prev.getD a.val false || prev.getD b.val false
      | .not _ => decide (C.notGate p = ⟨m, hm⟩)
    prev ++ [v]

private theorem reachTable_spec {n size : ℕ} (C : NotCircuit n size) (p : Fin C.notCount) :
    ∀ (m : ℕ) (hm : m ≤ size),
      (reachTable C p m hm).length = m ∧
      ∀ (w : Fin m), (reachTable C p m hm).getD w.val false =
        C.reachMonBool ⟨w.val, Nat.lt_of_lt_of_le w.isLt hm⟩ p
  | 0, _ => ⟨rfl, fun w => Fin.elim0 w⟩
  | m + 1, hm => by
    obtain ⟨hlen, hget⟩ := reachTable_spec C p m (Nat.le_of_succ_le hm)
    refine ⟨by simp only [reachTable, List.length_append, List.length_singleton, hlen], fun w => ?_⟩
    by_cases hw : w.val < m
    · have hlt : w.val < (reachTable C p m (Nat.le_of_succ_le hm)).length := by omega
      simpa only [reachTable, list_append_singleton_getD_lt hlt] using hget ⟨w.val, hw⟩
    · have hwm : w.val = m := by omega
      have hfin : (⟨w.val, Nat.lt_of_lt_of_le w.isLt hm⟩ : Fin size) = ⟨m, hm⟩ := Fin.ext hwm
      rw [hfin, hwm, reachTable, list_append_singleton_getD_eq hlen,
        NotCircuit.reachMonBool_eq_match]
      cases C.gates ⟨m, hm⟩ with
      | input _ | const _ | not _ => rfl
      | and a b | or a b => dsimp only; rw [hget a, hget b]

private def directEdgeFast {n size : ℕ} (C : NotCircuit n size) (j i : Fin C.notCount) : Bool :=
  match C.gates (C.notGate i) with
  | .not a => (reachTable C j size le_rfl).getD a.val false
  | _ => false

private theorem directEdgeFast_eq {n size : ℕ} (C : NotCircuit n size) (j i : Fin C.notCount) :
    directEdgeFast C j i = C.directNotDAG.edge j i := by
  unfold directEdgeFast NotCircuit.directNotDAG
  dsimp only
  cases C.gates (C.notGate i) with
  | input _ | const _ | and _ _ | or _ _ => rfl
  | not a =>
    exact (reachTable_spec C j size le_rfl).2 ⟨a.val, Nat.lt_trans a.isLt (C.notGate i).isLt⟩

/-- Computable step transition count along `canonicalChain n` for fast kernel checking. -/
private def trCanonicalList {n size : ℕ} (C : NotCircuit n size) : ℕ :=
  ((List.finRange n).map fun r : Fin n =>
    let t0 := evalTable C ((canonicalChain n).pts r.castSucc) size le_rfl
    let t1 := evalTable C ((canonicalChain n).pts r.succ) size le_rfl
    if (List.finRange C.notCount).any (fun p =>
      t0.getD (C.notGate p).val false != t1.getD (C.notGate p).val false) then 1 else 0).sum

private theorem trCanonicalList_eq_trChain {n size : ℕ} (C : NotCircuit n size) :
    trCanonicalList C = C.trChain (canonicalChain n).toMonoChain := by
  unfold trCanonicalList
  have hrew : ∀ (r : Fin n) (p : Fin C.notCount),
      ((evalTable C ((canonicalChain n).pts r.castSucc) size le_rfl).getD (C.notGate p).val false !=
        (evalTable C ((canonicalChain n).pts r.succ) size le_rfl).getD (C.notGate p).val false) =
      (C.evalNot ((canonicalChain n).pts r.castSucc) p !=
        C.evalNot ((canonicalChain n).pts r.succ) p) := fun r p => by
    rw [(evalTable_spec C _ size le_rfl).2 (C.notGate p),
      (evalTable_spec C _ size le_rfl).2 (C.notGate p)]
    rfl
  simp only [hrew]
  rw [NotCircuit.trChain_eq]
  have hconv : ∀ (k : ℕ) (hk : k ≤ n),
      ((List.finRange k).map fun r : Fin k =>
        if (List.finRange C.notCount).any (fun p =>
          let rn : Fin n := ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩
          C.evalNot ((canonicalChain n).pts rn.castSucc) p !=
            C.evalNot ((canonicalChain n).pts rn.succ) p)
        then 1 else 0).sum =
      (Finset.univ.filter (fun r : Fin n =>
        r.val < k ∧ C.nu ((canonicalChain n).pts r.castSucc) ≠
          C.nu ((canonicalChain n).pts r.succ))).card := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.finRange_zero, List.map_nil, List.sum_nil, Nat.not_lt_zero, false_and,
        Finset.filter_false, Finset.card_empty]
    | succ k ih =>
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, List.map_map]
      dsimp only [Function.comp_def, Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk)]
      let rk : Fin n := ⟨k, hk⟩
      have hiff : (List.finRange C.notCount).any (fun p =>
          C.evalNot ((canonicalChain n).pts rk.castSucc) p !=
            C.evalNot ((canonicalChain n).pts rk.succ) p) = true ↔
          C.nu ((canonicalChain n).pts rk.castSucc) ≠ C.nu ((canonicalChain n).pts rk.succ) := by
        simp only [List.any_eq_true, List.mem_finRange, true_and, bne_iff_ne]
        constructor
        · rintro ⟨p, hp⟩ heq; exact hp (congrFun heq p)
        · intro hne
          by_contra hall
          push Not at hall
          exact hne (funext hall)
      by_cases hflip : C.nu ((canonicalChain n).pts rk.castSucc) ≠
          C.nu ((canonicalChain n).pts rk.succ)
      · have htrue := hiff.mpr hflip
        simp only [rk] at htrue
        simp only [htrue, ↓reduceIte]
        have hsp : Finset.univ.filter (fun r : Fin n =>
            r.val < k + 1 ∧ C.nu ((canonicalChain n).pts r.castSucc) ≠
              C.nu ((canonicalChain n).pts r.succ)) =
            insert rk (Finset.univ.filter (fun r : Fin n =>
              r.val < k ∧ C.nu ((canonicalChain n).pts r.castSucc) ≠
                C.nu ((canonicalChain n).pts r.succ))) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
            rk]
          constructor
          · rintro ⟨hlt, hne⟩
            by_cases heq : r.val = k
            · exact Or.inl heq
            · exact Or.inr ⟨by omega, hne⟩
          · rintro (heq | ⟨hlt, hne⟩)
            · refine ⟨by omega, ?_⟩
              have : r = rk := Fin.ext heq; rwa [this]
            · exact ⟨by omega, hne⟩
        rw [hsp, Finset.card_insert_of_notMem]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false, false_and,
          not_false_eq_true, rk]
      · have hfalse : (List.finRange C.notCount).any (fun p =>
            C.evalNot ((canonicalChain n).pts rk.castSucc) p !=
              C.evalNot ((canonicalChain n).pts rk.succ) p) = false :=
          Bool.eq_false_iff.mpr fun h => hflip (hiff.mp h)
        simp only [rk] at hfalse
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, add_zero]
        congr 1
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hne⟩; exact ⟨by omega, hne⟩
        · rintro ⟨hlt, hne⟩
          refine ⟨?_, hne⟩
          by_contra hge
          have : r = rk := Fin.ext (by simp only [rk]; omega)
          exact hflip (this ▸ hne)
  have h := hconv n le_rfl
  simpa only [Fin.is_lt, true_and] using h

theorem witnessSixFive_notCount : witnessSixFive.notCount = 6 := by decide
theorem witnessSixFive_edgeCount : witnessSixFive.directNotDAG.edgeCount = 5 := by
  unfold TopoDAG.edgeCount TopoDAG.inDeg
  simp only [← directEdgeFast_eq]
  decide

theorem witnessSixFive_phi :
    1 + witnessSixFive.trChain (canonicalChain 13).toMonoChain = 14 := by
  rw [← trCanonicalList_eq_trChain]
  decide

/-- `C_1 ⊔ C_2 ⊔ C_2` below `v_5`: `6`-vertex, `5`-edge topological DAG with `phiCap = 16`. -/
@[expose] def grayCodeDAG : TopoDAG 6 :=
  ofEdgeList 6 [(1, 2), (3, 4), (0, 5), (2, 5), (4, 5)]

theorem grayCodeDAG_edgeCount : grayCodeDAG.edgeCount = 5 := by decide

theorem grayCodeDAG_phiCap : grayCodeDAG.phiCap = 16 := by
  have hanc0 : grayCodeDAG.ancFinset 0 = ∅ := by
    ext j; simp only [TopoDAG.mem_ancFinset, Finset.notMem_empty, iff_false]
    intro h; have := TopoDAG.anc_lt h; omega
  have hanc1 : grayCodeDAG.ancFinset 1 = ∅ := by
    ext j; simp only [TopoDAG.mem_ancFinset, Finset.notMem_empty, iff_false]
    intro h; rcases TopoDAG.anc_iff.mp h with he | ⟨m, _, he, _⟩
    · fin_cases j <;> exact absurd he (by decide)
    · fin_cases m <;> exact absurd he (by decide)
  have hanc2 : grayCodeDAG.ancFinset 2 = {1} := by
    ext j; simp only [TopoDAG.mem_ancFinset, Finset.mem_singleton]
    constructor
    · intro h; rcases TopoDAG.anc_iff.mp h with he | ⟨m, _, he, hjm⟩
      · fin_cases j <;> first | rfl | exact absurd he (by decide)
      · fin_cases m <;> try exact absurd he (by decide)
        have hmem : j ∈ grayCodeDAG.ancFinset 1 := TopoDAG.mem_ancFinset.mpr hjm
        rw [hanc1] at hmem; exact absurd hmem (Finset.notMem_empty _)
    · rintro rfl; exact TopoDAG.anc_of_edge (by decide)
  have hanc3 : grayCodeDAG.ancFinset 3 = ∅ := by
    ext j; simp only [TopoDAG.mem_ancFinset, Finset.notMem_empty, iff_false]
    intro h; rcases TopoDAG.anc_iff.mp h with he | ⟨m, _, he, _⟩
    · fin_cases j <;> exact absurd he (by decide)
    · fin_cases m <;> exact absurd he (by decide)
  have hanc4 : grayCodeDAG.ancFinset 4 = {3} := by
    ext j; simp only [TopoDAG.mem_ancFinset, Finset.mem_singleton]
    constructor
    · intro h; rcases TopoDAG.anc_iff.mp h with he | ⟨m, _, he, hjm⟩
      · fin_cases j <;> first | rfl | exact absurd he (by decide)
      · fin_cases m <;> try exact absurd he (by decide)
        have hmem : j ∈ grayCodeDAG.ancFinset 3 := TopoDAG.mem_ancFinset.mpr hjm
        rw [hanc3] at hmem; exact absurd hmem (Finset.notMem_empty _)
    · rintro rfl; exact TopoDAG.anc_of_edge (by decide)
  have hanc5 : grayCodeDAG.ancFinset 5 = Finset.univ.erase 5 := by
    ext j; simp only [TopoDAG.mem_ancFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro h heq; subst heq; exact lt_irrefl _ (TopoDAG.anc_lt h)
    · intro hne
      fin_cases j
      · exact TopoDAG.anc_of_edge (by decide)
      · exact TopoDAG.anc_trans (TopoDAG.anc_of_edge (j := 1) (i := 2) (by decide))
          (TopoDAG.anc_of_edge (by decide))
      · exact TopoDAG.anc_of_edge (by decide)
      · exact TopoDAG.anc_trans (TopoDAG.anc_of_edge (j := 3) (i := 4) (by decide))
          (TopoDAG.anc_of_edge (by decide))
      · exact TopoDAG.anc_of_edge (by decide)
      · exact absurd rfl hne
  have hc0 : grayCodeDAG.capAt 0 = 1 := by rw [TopoDAG.capAt_eq, hanc0]; decide
  have hc1 : grayCodeDAG.capAt 1 = 1 := by rw [TopoDAG.capAt_eq, hanc1]; decide
  have hc2 : grayCodeDAG.capAt 2 = 2 := by
    rw [TopoDAG.capAt_eq, hanc2, Finset.sum_singleton, hc1]; decide
  have hc3 : grayCodeDAG.capAt 3 = 1 := by rw [TopoDAG.capAt_eq, hanc3]; decide
  have hc4 : grayCodeDAG.capAt 4 = 2 := by
    rw [TopoDAG.capAt_eq, hanc4, Finset.sum_singleton, hc3]; decide
  have hc5 : grayCodeDAG.capAt 5 = 8 := by
    rw [TopoDAG.capAt_eq, hanc5]
    have hsum : ∑ j ∈ Finset.univ.erase (5 : Fin 6), grayCodeDAG.capAt j = 7 := by
      have htot := Finset.add_sum_erase Finset.univ (fun j : Fin 6 => grayCodeDAG.capAt j)
        (Finset.mem_univ (5 : Fin 6))
      rw [Fin.sum_univ_six, hc0, hc1, hc2, hc3, hc4] at htot
      omega
    rw [hsum]; decide
  rw [TopoDAG.phiCap_eq_one_add_sum, Fin.sum_univ_six, hc0, hc1, hc2, hc3, hc4, hc5]
  rfl

/-- Balanced 3-bit Gray-code sequence showing why `grayCodeDAG` fails joint `(x, b)` monotonicity:
`grayCodeSeq 2 = (true, false, false) ≤ (true, false, true) = grayCodeSeq 3`. -/
@[expose] def grayCodeSeq : Fin 8 → Fin 3 → Bool
  | ⟨0, _⟩, j => match j.val with | 0 => true | 1 => true | _ => true
  | ⟨1, _⟩, j => match j.val with | 0 => true | 1 => true | _ => false
  | ⟨2, _⟩, j => match j.val with | 0 => true | 1 => false | _ => false
  | ⟨3, _⟩, j => match j.val with | 0 => true | 1 => false | _ => true
  | ⟨4, _⟩, j => match j.val with | 0 => false | 1 => false | _ => true
  | ⟨5, _⟩, j => match j.val with | 0 => false | 1 => true | _ => true
  | ⟨6, _⟩, j => match j.val with | 0 => false | 1 => true | _ => false
  | ⟨7, _⟩, j => match j.val with | 0 => false | 1 => false | _ => false

theorem grayCodeSeq_monotone_violation :
    (∀ j : Fin 3, grayCodeSeq ⟨2, by decide⟩ j ≤ grayCodeSeq ⟨3, by decide⟩ j) ∧
    (∀ j : Fin 3, grayCodeSeq ⟨4, by decide⟩ j ≤ grayCodeSeq ⟨5, by decide⟩ j) := by
  decide

theorem phi1DStar_six_five : phi1DStar 6 5 = 17 := by decide
theorem eval1D_witness_six_five : eval1D 1 [0, 0, 0, 2, 3, 0] = 17 := by decide
theorem phiDegStar_six_five : phiDegStar 6 5 = 38 := by
  have htri : triCeil 10 = 5 :=
    triCeil_eq_of_bounds (by decide) (by decide) fun p hp1 hp2 => by interval_cases p <;> decide
  simp only [phiDegStar, show Nat.choose 6 2 - 5 = 10 by decide, htri]
  decide

/-- **Exact 4-level strict separation at `(t, E) = (6, 5)`: `14 < 16 < 17 < 38`.** -/
theorem four_level_separation_six_five :
    (1 + witnessSixFive.trChain (canonicalChain 13).toMonoChain = 14) ∧
    (grayCodeDAG.phiCap = 16) ∧
    (phi1DStar 6 5 = 17) ∧
    (phiDegStar 6 5 = 38) ∧
    (14 < 16 ∧ 16 < 17 ∧ 17 < 38) :=
  ⟨witnessSixFive_phi, grayCodeDAG_phiCap, phi1DStar_six_five, phiDegStar_six_five, by decide⟩

/-! ### Maximum direct in-degree trade-off bound -/

private theorem sum_two_pow_fin_lt {t : ℕ} (k : ℕ) (hk : k ≤ t) :
    1 + ∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < k), 2 ^ i.val = 2 ^ k := by
  induction k with
  | zero =>
    simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero, pow_zero]
  | succ s ih =>
    have hsp : Finset.univ.filter (fun i : Fin t => i.val < s + 1) =
        insert ⟨s, hk⟩ (Finset.univ.filter (fun i : Fin t => i.val < s)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨s, hk⟩ : Fin t) ∉ Finset.univ.filter (fun i : Fin t => i.val < s) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false, not_false_eq_true]
    rw [hsp, Finset.sum_insert hnotmem]
    have := ih (Nat.le_of_succ_le hk)
    dsimp only
    rw [pow_succ]
    omega

theorem card_fin_lt {t : ℕ} (k : ℕ) (hk : k ≤ t) :
    (Finset.univ.filter (fun i : Fin t => i.val < k)).card = k := by
  induction k with
  | zero => simp only [Nat.not_lt_zero, Finset.filter_false, Finset.card_empty]
  | succ s ih =>
    have hsp : Finset.univ.filter (fun i : Fin t => i.val < s + 1) =
        insert ⟨s, hk⟩ (Finset.univ.filter (fun i : Fin t => i.val < s)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨s, hk⟩ : Fin t) ∉ Finset.univ.filter (fun i : Fin t => i.val < s) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false, not_false_eq_true]
    rw [hsp, Finset.card_insert_of_notMem hnotmem, ih (Nat.le_of_succ_le hk)]

/-- If every negation gate of `C` has direct in-degree at most `k` (`k ≤ C.notCount`), then
`1 + trChain C X ≤ (C.notCount - k + 1) * 2 ^ k`. -/
theorem one_add_trChain_le_of_maxInDeg {n size m k : ℕ} (C : NotCircuit n size)
    (hk : k ≤ C.notCount) (hdeg : ∀ i : Fin C.notCount, C.directNotDAG.inDeg i ≤ k)
    (X : MonoChain n m) :
    1 + C.trChain X ≤ (C.notCount - k + 1) * 2 ^ k := by
  have hle : 1 + C.trChain X ≤ C.directNotDAG.phiDeg :=
    le_trans (C.one_add_trChain_le_phiCap X) C.directNotDAG.phiCap_le_phiDeg
  rw [TopoDAG.phiDeg_eq_one_add_sum] at hle
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin C.notCount => i.val < k) (fun i => 2 ^ C.directNotDAG.inDeg i)).symm
  have hhead : 1 + ∑ i ∈ Finset.univ.filter (fun i : Fin C.notCount => i.val < k),
      2 ^ C.directNotDAG.inDeg i ≤ 2 ^ k := by
    calc 1 + ∑ i ∈ Finset.univ.filter (fun i : Fin C.notCount => i.val < k),
            2 ^ C.directNotDAG.inDeg i
        ≤ 1 + ∑ i ∈ Finset.univ.filter (fun i : Fin C.notCount => i.val < k), 2 ^ i.val :=
          Nat.add_le_add_left (Finset.sum_le_sum fun i _ =>
            Nat.pow_le_pow_right (by omega) (C.directNotDAG.inDeg_le i)) 1
      _ = 2 ^ k := sum_two_pow_fin_lt k hk
  have hcard_lt : (Finset.univ.filter (fun i : Fin C.notCount => i.val < k)).card = k :=
    card_fin_lt k hk
  have hcard_ge : (Finset.univ.filter (fun i : Fin C.notCount => ¬(i.val < k))).card =
      C.notCount - k := by
    have hadd := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin C.notCount)) (fun i : Fin C.notCount => i.val < k) (fun _ =>
          (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_fin, hcard_lt] at hadd
    omega
  have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin C.notCount => ¬(i.val < k)),
      2 ^ C.directNotDAG.inDeg i ≤ (C.notCount - k) * 2 ^ k := by
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin C.notCount => ¬(i.val < k)),
            2 ^ C.directNotDAG.inDeg i
        ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin C.notCount => ¬(i.val < k)), 2 ^ k :=
          Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right (by omega) (hdeg i)
      _ = (C.notCount - k) * 2 ^ k := by rw [Finset.sum_const, smul_eq_mul, hcard_ge]
  rw [Nat.add_mul, one_mul]
  omega

end Cslib.Circuits.Boolean.KtTournament
