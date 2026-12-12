/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.Discharge
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Internal outer `refine(ε)` loop invariant and phase bounds

Defines the outer relabel-to-front loop invariant (`RefineInv`), lexicographic termination measure
(`refineRank`), global scan-and-relabel work potential (`totalWork`), remaining relabel budget
(`remRel`), and proves `refine_step_inv`, `initRefineState_inv`, `refinePhase_inv`, and
`refinePhase_core_bounds` shared by `Solver` and the Word-RAM refinement proofs.

## Implementation notes

* Re-exports `Internal.Discharge` publicly because `RefineInv`, `RefineStepPost`, and
  `refineInv_to_dischargeInit` expose `DischargeResult`, `DischargeInv`, `discharge`, and `uWork`.
* `totalWork_sub_eq_uWork_sub` factors the accounting identity relating global `totalWork` drops to
  the active vertex's `uWork u` drop out of `refine_step_inv`.
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

/-! ### Outer `RefineInv`, work potentials, and `refineLoop` specification -/

section RefineInvariants

/-- Outer relabel-to-front loop invariant for one `refine(ε)` phase. -/
structure RefineInv {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (f₀ : M.Flow)
    (π₀ : Fin n → ℤ) (st : RefineState M) : Prop where
  /-- Current pseudoflow and potentials are `ε`-optimal. -/
  epsOpt : st.flow.IsEpsOptimal st.pi (ε : ℤ)
  /-- `st.ord` is a topological order of the admissible graph. -/
  ordOk : AdmissibleOrdered st.flow st.pi st.ord
  /-- Scan position lies in `[0, n]`. -/
  posLe : st.pos ≤ n
  /-- Every vertex strictly before `st.pos` in `st.ord` is inactive. -/
  prefixInact : ∀ i < st.pos, ∀ x, st.ord[i]? = some x → st.flow.excess x ≤ 0
  /-- Every vertex cursor lies in `[0, 2 * n]`. -/
  curLe : ∀ x, st.cur x ≤ 2 * n
  /-- No residual arc before `st.cur x` is admissible. -/
  curInv : ∀ x j (_hj : j < st.cur x) (hj2 : j < 2 * n),
    ¬ st.flow.IsAdmissible st.pi (slotArc x j hj2)
  /-- Vertices with negative excess retain `π₀`. -/
  deficitEq : ∀ w, st.flow.excess w < 0 → st.pi w = π₀ w
  /-- Potential drop equals `relCount v * ε`. -/
  piTrack : ∀ v, st.pi v = π₀ v - (st.relCount v : ℤ) * (ε : ℤ)
  /-- Per-vertex relabel count is at most `3 * (n - 1)`. -/
  relBound : ∀ v, st.relCount v ≤ 3 * (n - 1)
  /-- Nonsaturating push bound `(∑ v, relCount v) * (n - 1) + st.pos`. -/
  nspBound : st.nonsatPushes ≤ (∑ v : Fin n, st.relCount v) * (n - 1) + st.pos

/-- Lexicographic outer termination measure for `refineLoop`. -/
@[expose] def refineRank {n : ℕ} {M : CostNetwork (Fin n) ℤ} (st : RefineState M) : ℕ :=
  (3 * n * (n - 1) - ∑ v : Fin n, st.relCount v) * n + (n - st.pos)

/-- Total remaining per-vertex scan-and-relabel work across all vertices in `st`. -/
@[expose] def totalWork {n : ℕ} {M : CostNetwork (Fin n) ℤ} (st : RefineState M) : ℕ :=
  ∑ v : Fin n, ((3 * (n - 1) - st.relCount v) * (2 * n + 1) + (2 * n - st.cur v))

/-- Remaining global relabel budget in `st`. -/
@[expose] def remRel {n : ℕ} {M : CostNetwork (Fin n) ℤ} (st : RefineState M) : ℕ :=
  3 * n * (n - 1) - ∑ v : Fin n, st.relCount v

private theorem sum_relCount_le {n : ℕ} {rel : Fin n → ℕ} (hb : ∀ v, rel v ≤ 3 * (n - 1)) :
    (∑ v : Fin n, rel v) ≤ 3 * n * (n - 1) := by
  calc (∑ v : Fin n, rel v)
      ≤ ∑ _ : Fin n, 3 * (n - 1) := Finset.sum_le_sum fun v _ => hb v
    _ = n * (3 * (n - 1)) := by simp
    _ = 3 * n * (n - 1) := by ring

private theorem sum_fin_add_of_eq_other {n : ℕ} {f₀ f₁ : Fin n → ℕ} {u : Fin n}
    (hother : ∀ v, v ≠ u → f₁ v = f₀ v) :
    (∑ v : Fin n, f₁ v) + f₀ u = (∑ v : Fin n, f₀ v) + f₁ u := by
  rw [← Finset.add_sum_erase Finset.univ f₁ (Finset.mem_univ u),
    ← Finset.add_sum_erase Finset.univ f₀ (Finset.mem_univ u),
    Finset.sum_congr rfl fun v hv => hother v (Finset.mem_erase.mp hv).1]
  ring

private theorem sum_relCount_ge_of_inc {n : ℕ} {rel₀ rel₁ : Fin n → ℕ} {u : Fin n}
    (hother : ∀ v, v ≠ u → rel₁ v = rel₀ v) (hinc : rel₀ u + 1 ≤ rel₁ u) :
    (∑ v : Fin n, rel₀ v) + 1 ≤ ∑ v : Fin n, rel₁ v := by
  have h := sum_fin_add_of_eq_other hother
  omega

private theorem totalWork_sub_eq_uWork_sub {n : ℕ} {M : CostNetwork (Fin n) ℤ}
    {st : RefineState M} {res : DischargeResult M} {u : Fin n}
    (hrel_other : ∀ v, v ≠ u → res.relCount v = st.relCount v)
    (hcur_other : ∀ v, v ≠ u → res.cur v = st.cur v)
    (huw_le : uWork u res ≤ uWork u (initDischarge st)) (ord' : List (Fin n)) (pos' : ℕ) :
    totalWork ⟨res.flow, res.pi, res.cur, ord', pos', res.relCount, res.nonsatPushes⟩ ≤
        totalWork st ∧
      totalWork st -
          totalWork ⟨res.flow, res.pi, res.cur, ord', pos', res.relCount, res.nonsatPushes⟩ =
        uWork u (initDischarge st) - uWork u res := by
  have hsum := sum_fin_add_of_eq_other (u := u)
    (f₀ := fun v => (3 * (n - 1) - st.relCount v) * (2 * n + 1) + (2 * n - st.cur v))
    (f₁ := fun v => (3 * (n - 1) - res.relCount v) * (2 * n + 1) + (2 * n - res.cur v))
    fun v hvu => by simp only [hrel_other v hvu, hcur_other v hvu]
  unfold totalWork at hsum ⊢
  unfold uWork at huw_le ⊢
  dsimp only [initDischarge] at huw_le ⊢
  omega

theorem refineLoop_of_not_lt {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (st : RefineState M)
    (h : ¬ st.pos < n) : ∀ fuel, refineLoop M ε fuel st = st
  | 0 => rfl
  | fuel + 1 => by simp [refineLoop, h]

theorem refineLoop_succ_eq {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (fuel : ℕ)
    (st : RefineState M) :
    refineLoop M ε (fuel + 1) st = refineLoop M ε fuel (refineLoop M ε 1 st) := by
  conv_lhs => unfold refineLoop
  conv_rhs =>
    rhs
    unfold refineLoop
  by_cases hpos : st.pos < n
  · simp only [hpos, ↓reduceIte]
    cases hget : st.ord[st.pos]? with
    | none =>
      dsimp only [refineLoop]
      induction fuel with
      | zero => rfl
      | succ k _ => simp [refineLoop, hpos, hget]
    | some u => rfl
  · simp only [hpos, ↓reduceIte]
    exact (refineLoop_of_not_lt M ε st hpos fuel).symm

theorem refineInv_to_dischargeInit {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ}
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} {st : RefineState M}
    (hinv : RefineInv M ε f₀ π₀ st) (u : Fin n) :
    DischargeInv M ε f₀ π₀ st.ord st.pos u st.relCount st.nonsatPushes (initDischarge st) ∧
      dischargeRank u (initDischarge st) ≤ (3 * n + 1) * (2 * n + 1) + 2 := by
  refine ⟨{ epsOpt := hinv.epsOpt
            ordOk := by simpa [initDischarge] using hinv.ordOk
            prefixInact := fun _ => hinv.prefixInact
            curLe := hinv.curLe
            curInv := hinv.curInv
            deficitEq := hinv.deficitEq
            piTrack := hinv.piTrack
            relBound := hinv.relBound
            relOther := fun _ _ => rfl
            relMono := le_rfl
            relIf := fun h => by simp at h
            relNot := fun _ => rfl
            nspBound := by simp }, ?_⟩
  unfold dischargeRank uWork
  have h1 : 3 * (n - 1) - st.relCount u ≤ 3 * n := by omega
  have h2 : (3 * (n - 1) - st.relCount u) * (2 * n + 1) ≤ 3 * n * (2 * n + 1) :=
    Nat.mul_le_mul_right _ h1
  have h3 : 2 * n - st.cur u ≤ 2 * n := Nat.sub_le _ _
  split_ifs <;> nlinarith

theorem refineLoop_one_eq {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ}
    {st : RefineState M} {u : Fin n} (hpos : st.pos < n) (hget : st.ord[st.pos]? = some u) :
    refineLoop M ε 1 st =
      refineNext st (discharge M ε u ((3 * n + 1) * (2 * n + 1) + 2) (initDischarge st)) := by
  simp only [refineLoop, refineNext, hpos, ↓reduceIte, hget]

/-- Bundled postcondition for one outer step `st' = refineLoop M ε 1 st` discharging vertex `u`. -/
structure RefineStepPost {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (f₀ : M.Flow)
    (π₀ : Fin n → ℤ) (st : RefineState M) (u : Fin n) (st' : RefineState M) : Prop where
  /-- `RefineInv` is preserved. -/
  inv : RefineInv M ε f₀ π₀ st'
  /-- `refineRank` strictly decreases. -/
  rank_lt : refineRank st' < refineRank st
  /-- `totalWork` is nonincreasing. -/
  totalWork_le : totalWork st' ≤ totalWork st
  /-- The drop in `totalWork` matches the drop in `uWork u` during `discharge`. -/
  totalWork_diff :
    totalWork st - totalWork st' =
      uWork u (initDischarge st) -
        uWork u (discharge M ε u ((3 * n + 1) * (2 * n + 1) + 2) (initDischarge st))
  /-- `remRel` drops by at least `1` on a relabel and is preserved otherwise. -/
  remRel_step :
    if (discharge M ε u ((3 * n + 1) * (2 * n + 1) + 2) (initDischarge st)).didRelabel then
      remRel st' + 1 ≤ remRel st
    else remRel st' = remRel st

theorem refine_step_inv {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ)))
    (st : RefineState M) (hinv : RefineInv M ε f₀ π₀ st) (hpos : st.pos < n)
    {u : Fin n} (hget : st.ord[st.pos]? = some u) :
    RefineStepPost M ε f₀ π₀ st u (refineLoop M ε 1 st) := by
  obtain ⟨hr₀_inv, hr₀_rank⟩ := refineInv_to_dischargeInit hinv u
  obtain ⟨hdis_inv, hex_u_le⟩ :=
    discharge_spec hε hopt₀ hget ((3 * n + 1) * (2 * n + 1) + 2) (initDischarge st)
      hr₀_inv hr₀_rank
  obtain ⟨huw_le, hcur_other⟩ :=
    discharge_cur_other_and_uWork hε hopt₀ hget ((3 * n + 1) * (2 * n + 1) + 2)
      (initDischarge st) hr₀_inv
  set res := discharge M ε u ((3 * n + 1) * (2 * n + 1) + 2) (initDischarge st) with hres
  have hnsp_res : res.nonsatPushes ≤ st.nonsatPushes + 1 := by
    simpa only [hex_u_le, ↓reduceIte] using hdis_inv.nspBound
  have htw_eq := totalWork_sub_eq_uWork_sub hdis_inv.relOther hcur_other huw_le
  have mkInv : ∀ (ord' : List (Fin n)) (pos' : ℕ),
      AdmissibleOrdered res.flow res.pi ord' → pos' ≤ n →
      (∀ i < pos', ∀ x : Fin n, ord'[i]? = some x → res.flow.excess x ≤ 0) →
      res.nonsatPushes ≤ (∑ v : Fin n, res.relCount v) * (n - 1) + pos' →
      RefineInv M ε f₀ π₀ ⟨res.flow, res.pi, res.cur, ord', pos', res.relCount, res.nonsatPushes⟩ :=
    fun _ _ hord hple hpre hnsp =>
      { epsOpt := hdis_inv.epsOpt, ordOk := hord, posLe := hple, prefixInact := hpre
        curLe := hdis_inv.curLe, curInv := hdis_inv.curInv, deficitEq := hdis_inv.deficitEq
        piTrack := hdis_inv.piTrack, relBound := hdis_inv.relBound, nspBound := hnsp }
  rw [refineLoop_one_eq hpos hget, refineNext]
  cases hdid : res.didRelabel
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hord_res : AdmissibleOrdered res.flow res.pi st.ord := by
      simpa only [hdid, Bool.false_eq_true, ↓reduceIte] using hdis_inv.ordOk
    have hsum_eq : (∑ v : Fin n, res.relCount v) = ∑ v : Fin n, st.relCount v :=
      Finset.sum_congr rfl fun v _ =>
        if hvu : v = u then hvu ▸ hdis_inv.relNot hdid else hdis_inv.relOther v hvu
    have hinv' := mkInv st.ord (st.pos + 1) hord_res (by omega)
      (fun i hi x hgx => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
        · exact hdis_inv.prefixInact hdid i hi' x hgx
        · rw [hget, Option.some.injEq] at hgx
          exact hgx ▸ hex_u_le)
      (by
        rw [hsum_eq]
        exact Nat.le_trans hnsp_res (Nat.add_le_add_right hinv.nspBound 1))
    obtain ⟨htw1, htw2⟩ := htw_eq st.ord (st.pos + 1)
    refine ⟨hinv', ?_, htw1, htw2,
      by simp only [remRel, ← hres, hdid, Bool.false_eq_true, ↓reduceIte, hsum_eq]⟩
    simp only [refineRank, ← hres, hsum_eq]
    omega
  · simp only [↓reduceIte]
    have hord_res : AdmissibleOrdered res.flow res.pi (moveToFront st.ord st.pos) := by
      simpa only [hdid, ↓reduceIte] using hdis_inv.ordOk
    have hsum_inc : (∑ v : Fin n, st.relCount v) + 1 ≤ ∑ v : Fin n, res.relCount v :=
      sum_relCount_ge_of_inc hdis_inv.relOther (hdis_inv.relIf hdid)
    have hsum_le : (∑ v : Fin n, res.relCount v) ≤ 3 * n * (n - 1) :=
      sum_relCount_le hdis_inv.relBound
    have hinv' := mkInv (moveToFront st.ord st.pos) 1 hord_res (by omega)
      (fun i hi x hgx => by
        obtain rfl : i = 0 := by omega
        rw [moveToFront_eq_cons hget] at hgx
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hgx
        exact hgx ▸ hex_u_le)
      (by stride_omega [hinv.nspBound])
    obtain ⟨htw1, htw2⟩ := htw_eq (moveToFront st.ord st.pos) 1
    refine ⟨hinv', ?_, htw1, htw2, ?_⟩
    · unfold refineRank
      rw [← hres]
      stride_omega
    · simp only [remRel, ← hres, hdid, ↓reduceIte]
      omega

private theorem refineLoop_spec {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) :
    ∀ (fuel : ℕ) (st : RefineState M),
      RefineInv M ε f₀ π₀ st → refineRank st ≤ fuel →
      RefineInv M ε f₀ π₀ (refineLoop M ε fuel st) ∧ (refineLoop M ε fuel st).pos = n
  | 0, st, hinv, hrank => by
    unfold refineRank at hrank
    have hle := hinv.posLe
    have hsub : n - st.pos ≤ 0 := Nat.le_of_add_left_le hrank
    simp only [refineLoop]
    exact ⟨hinv, by omega⟩
  | fuel + 1, st, hinv, hrank => by
    rw [refineLoop_succ_eq]
    by_cases hpos : st.pos < n
    · have hlen := admissibleOrdered_length_eq hinv.ordOk
      have hget : st.ord[st.pos]? = some (st.ord[st.pos]'(hlen.symm ▸ hpos)) :=
        List.getElem?_eq_getElem _
      obtain ⟨hinv₁, hrank₁, _, _, _⟩ := refine_step_inv hε hopt₀ st hinv hpos hget
      exact refineLoop_spec hε hopt₀ fuel _ hinv₁ (by omega)
    · rw [refineLoop_of_not_lt M ε st hpos 1, refineLoop_of_not_lt M ε st hpos fuel]
      have hle := hinv.posLe
      exact ⟨hinv, by omega⟩

theorem initRefineState_inv {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ}
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} :
    RefineInv M ε f₀ π₀ (initRefineState M (ofFlow f₀) π₀) ∧
      refineRank (initRefineState M (ofFlow f₀) π₀) ≤ 3 * n * n * n + n + 1 := by
  have h0opt := saturateNeg_zero_optimal M (ofFlow f₀) π₀
  refine ⟨{ epsOpt := fun a ha => by
              have h := h0opt a ha
              dsimp only [initRefineState]
              omega
            ordOk := ⟨List.nodup_finRange n, List.mem_finRange, fun a ⟨hcap, hlt⟩ => by
              have h := h0opt a hcap
              dsimp only [initRefineState] at hlt
              omega⟩
            posLe := Nat.zero_le n
            prefixInact := fun _ hi => by
              dsimp only [initRefineState] at hi
              omega
            curLe := fun _ => Nat.zero_le _
            curInv := fun _ _ hj => by
              dsimp only [initRefineState] at hj
              omega
            deficitEq := fun _ _ => rfl
            piTrack := fun _ => by simp
            relBound := fun _ => Nat.zero_le _
            nspBound := by simp }, ?_⟩
  unfold refineRank
  simp only [Finset.sum_const_zero, Nat.sub_zero]
  have h1 : 3 * n * (n - 1) * n ≤ 3 * n * n * n := by
    have hle : n - 1 ≤ n := Nat.sub_le n 1
    gcongr
  omega

theorem refinePhase_inv {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) :
    RefineInv M ε f₀ π₀
        (refineLoop M ε (3 * n * n * n + n + 1) (initRefineState M (ofFlow f₀) π₀)) ∧
      (refineLoop M ε (3 * n * n * n + n + 1) (initRefineState M (ofFlow f₀) π₀)).pos = n := by
  obtain ⟨hinv₀, hrank₀⟩ := initRefineState_inv (M := M) (ε := ε) (f₀ := f₀) (π₀ := π₀)
  exact refineLoop_spec hε hopt (3 * n * n * n + n + 1) _ hinv₀ hrank₀

theorem refinePhase_core_bounds {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) :
    (∀ v, (refineLoop M ε (3 * n * n * n + n + 1)
        (initRefineState M (ofFlow f₀) π₀)).flow.excess v = 0) ∧
      (refineLoop M ε (3 * n * n * n + n + 1)
        (initRefineState M (ofFlow f₀) π₀)).flow.IsEpsOptimal
        (refineLoop M ε (3 * n * n * n + n + 1)
          (initRefineState M (ofFlow f₀) π₀)).pi (ε : ℤ) ∧
      AdmissibleOrdered
        (refineLoop M ε (3 * n * n * n + n + 1) (initRefineState M (ofFlow f₀) π₀)).flow
        (refineLoop M ε (3 * n * n * n + n + 1) (initRefineState M (ofFlow f₀) π₀)).pi
        (refineLoop M ε (3 * n * n * n + n + 1) (initRefineState M (ofFlow f₀) π₀)).ord ∧
      (∑ v : Fin n, (refineLoop M ε (3 * n * n * n + n + 1)
        (initRefineState M (ofFlow f₀) π₀)).relCount v) ≤ 3 * n * (n - 1) ∧
      (refineLoop M ε (3 * n * n * n + n + 1)
        (initRefineState M (ofFlow f₀) π₀)).nonsatPushes ≤ 3 * n ^ 3 ∧
      (∀ v,
        0 ≤ π₀ v - (refineLoop M ε (3 * n * n * n + n + 1)
            (initRefineState M (ofFlow f₀) π₀)).pi v ∧
        π₀ v - (refineLoop M ε (3 * n * n * n + n + 1)
            (initRefineState M (ofFlow f₀) π₀)).pi v ≤ (3 * (n - 1) : ℕ) * (ε : ℤ)) := by
  obtain ⟨hinv, hpos⟩ := refinePhase_inv hε hopt
  set st := refineLoop M ε (3 * n * n * n + n + 1) (initRefineState M (ofFlow f₀) π₀)
  have hle0 : ∀ v : Fin n, st.flow.excess v ≤ 0 := fun v => by
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (hinv.ordOk.mem v)
    have hlen := admissibleOrdered_length_eq hinv.ordOk
    exact hinv.prefixInact i (by omega) v ((List.getElem?_eq_getElem hi).trans (congrArg some hget))
  have hex0 : ∀ v : Fin n, st.flow.excess v = 0 :=
    pseudoflow_excess_eq_zero_of_le_zero f₀ st.flow hle0
  have hsum_rel : (∑ v : Fin n, st.relCount v) ≤ 3 * n * (n - 1) :=
    sum_relCount_le hinv.relBound
  have hnsp : st.nonsatPushes ≤ 3 * n ^ 3 := by
    have h1 := hinv.nspBound
    rw [hpos] at h1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at h1 ⊢
      omega
    · have h2 : (∑ v : Fin n, st.relCount v) * (n - 1) ≤ 3 * n * (n - 1) * (n - 1) :=
        Nat.mul_le_mul_right (n - 1) hsum_rel
      have h3 : 3 * n * (n - 1) * (n - 1) + n ≤ 3 * n ^ 3 := by
        rcases n with _ | _ | k
        · omega
        · simp
        · have hpoly : 3 * (k + 2) * (k + 1) * (k + 1) + (k + 2) ≤ 3 * (k + 2) ^ 3 := by nlinarith
          simpa using hpoly
      omega
  have hpi : ∀ v, 0 ≤ π₀ v - st.pi v ∧ π₀ v - st.pi v ≤ (3 * (n - 1) : ℕ) * (ε : ℤ) := fun v => by
    have htr := hinv.piTrack v
    have hrb := hinv.relBound v
    refine ⟨?_, ?_⟩
    · have hnn : (0 : ℤ) ≤ (st.relCount v : ℤ) * (ε : ℤ) := by positivity
      omega
    · have hmul : (st.relCount v : ℤ) * (ε : ℤ) ≤ ((3 * (n - 1) : ℕ) : ℤ) * (ε : ℤ) :=
        mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hrb) (Int.natCast_nonneg ε)
      omega
  exact ⟨hex0, hinv.epsOpt, hinv.ordOk, hsum_rel, hnsp, hpi⟩

end RefineInvariants

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal
