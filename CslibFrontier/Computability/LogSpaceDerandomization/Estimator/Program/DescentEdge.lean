/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedDescentTour
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentPre

/-!
# The edge procedure of the descent tour

The step procedure (`PositionDescent.stepBody`) and the predecessor procedure
(`PositionDescent.preBody`) of the descent of a position give the hypotheses of the edge
procedure of a predecessor tour (`Turing.CounterProgram.WithCalls.Tour.StepHyp`) for the
specification `PositionDescent.descSpec`. So the edge procedure built from them
(`Turing.CounterProgram.WithCalls.Tour.edgeBody`) meets
`Turing.CounterProgram.WithCalls.Tour.EdgeHyp` for the descent tour, within the budget of the two
procedures plus a constant. With the budgets of the rows (`PositionDescent.Budgeted`), the budget
of the two procedures is a multiple `A` of the budget of the root row plus a constant
(`PositionDescent.step_need_le`, `PositionDescent.pre_need_le`), so the capped move of the tour,
entered from a group with slack `d` at a root budget of at most `M - d`, fits the need `α·M − β·d`
of a position procedure once `α ≥ A` and `(α - β)·d` pays the constant (`need_fits`).

## Main definitions

* `PositionDescent.descSpec`: the specification of the step and predecessor procedures.

## Main results

* `PositionDescent.descent_stepHyp`: the step and predecessor procedures meet `StepHyp`.
* `PositionDescent.descent_edgeHyp`: the edge procedure of the descent tour meets `EdgeHyp`.
* `PositionDescent.descent_need`: the budget of the step and predecessor procedures by the budget
  of the root row.
* `capDescent_need`: the same for the capped descent of the positions, with the factor of
  `capDescent_budgeted`.
* `PositionDescent.need_fits`: a capped move entered below the budget less the slack fits the need
  of a position procedure.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] List.getD_cons_zero List.getD_cons_succ

namespace PositionDescent

variable {ρ σ : Type} {D : PositionDescent ρ σ} {root : ρ}

variable (D root) in
/-- The specification of the step procedure `a.step` and the predecessor procedure `a.pre` at the
legal states in the global registers: they end as `PositionDescent.StepPost` and
`PositionDescent.PrePost` say, within the budget `nS`. -/
def descSpec (Lb : σ → Prop) (Rb' : List ℕ → σ → Prop) (a : EdgeIdx) (B nS : ℕ) : Spec where
  pre p g args := ∃ z, EdgeR Rb' a.node (D.pk root B) g z ∧ D.Legal root Lb z ∧
    (p = a.step ∧ args = [] ∨ p = a.pre ∧ ∃ i, args = [i] ∧ i < nc z.2)
  post p g args g' v := ∀ z, EdgeR Rb' a.node (D.pk root B) g z →
    if p = a.step then D.StepPost root Rb' a.node B g z (g', [v])
    else D.PrePost root Rb' a.node B g z (args.getD 0 0) (g', [v])
  need _ _ _ := nS

section Assembly

variable {S : Spec} {P : WithCalls} {w : List Bool} {W G : ℕ} {Lb : σ → Prop}
  {Rb' : List ℕ → σ → Prop} {a : PreIdx} {B : ℕ} {nRow : List Record → ℕ → ℕ} {nS : ℕ}
  (hv : D.Valid root Lb) (hrow : D.RowHyp root S P w W G Lb Rb' a.toDescentIdx B nRow)
  (hpr : D.PreRowHyp root S P w W G Lb Rb' a B nRow) (hB : 7 ≤ B)
  (hnth : P.prim a.nth = Nums.nthPrim) (hdrop : P.prim a.drop = Nums.dropPrim)
  (hcons : P.prim a.cons = Nums.consPrim) (hpair : P.prim a.pair = Nums.pairPrim)
  (hunpair : P.prim a.unpair = Nums.unpairPrim)
  (hRbw : ∀ {g x v}, Rb' g x → Rb' (write g a.node v) x)
  (hfit : ∀ {g z}, EdgeR Rb' a.node (D.pk root B) g z → D.Legal root Lb z → width g ≤ G)
  (hfitb : ∀ {g x}, EdgeRb Rb' a.node g x → Lb x → width g ≤ G)
  (hW : ∀ {z}, D.Legal root Lb z → 16 * (2 * D.szPre root B z.2 + 1) ≤ W)
  (hn : ∀ {z}, D.Legal root Lb z → 16 * (2 * D.sCall z.2 + 1) + 1 + stepNeed nRow z.2 ≤ nS)
  (hnP : ∀ {z i}, D.Legal root Lb z → i < nc z.2 →
    16 * (2 * D.sPre z.2 + 1) + 1 + preNeed nRow z.2 i ≤ nS)
  (hu : ∀ {g x x'}, Rb' g x → Rb' g x' → x = x')
  (hbs : P.body a.step = stepBody a.toDescentIdx B) (hbp : P.body a.pre = preBody a B D.ports)
  (hsp : a.step ≠ a.pre)

include hB hu in
private theorem state_unique {g : List ℕ} {z z' : σ × Node}
    (hR : EdgeR Rb' a.node (D.pk root B) g z) (hR' : EdgeR Rb' a.node (D.pk root B) g z') :
    z' = z :=
  Prod.ext (hu hR'.1 hR.1) (pk_injective hB (hR'.2.symm.trans hR.2))

include hv hrow hpr hB hnth hdrop hcons hpair hunpair hRbw hfit hW hn hnP hu hbs hbp
  hsp in
/-- **The step and predecessor procedures meet the hypotheses of the edge procedure** for the
specification `PositionDescent.descSpec` within the budget `nS`. -/
theorem descent_stepHyp {start : ℕ → Node} {sink : Node} {port' : Node → ℕ} :
    StepHyp (D.descSpec root Lb Rb' a.toEdgeIdx B nS) P w W G (D.tour root) (D.Legal root Lb)
      (EdgeR Rb' a.node (D.pk root B)) (EdgeRb Rb' a.node) start sink port' a.toEdgeIdx nS where
  step {g z} hR hz := by
    have hWs : ∀ {z}, D.Legal root Lb z → 16 * (2 * D.sz root B z.2 + 1) ≤ W := fun hz =>
      le_trans (by simp only [sz, szPre]; omega) (hW hz)
    refine ⟨fun _ => ?_, ⟨z, hR, hz, .inl ⟨rfl, rfl⟩⟩, le_rfl⟩
    change P.Triple w W G nS (· = (g, [])) (P.body a.step) _
    rw [hbs]
    refine (step_triple hv hrow hB hnth hdrop hcons hpair hRbw hfit hWs hn hR
      hz).conseq (fun _ h => h) fun y hy z' hR' => ?_
    obtain rfl := state_unique hB hu hR hR'
    simp only [↓reduceIte]
    simpa [StepPost] using hy
  pre {g z i} hR hz hi := by
    refine ⟨fun _ => ?_, ⟨z, hR, hz, .inr ⟨rfl, i, rfl, hi⟩⟩, le_rfl⟩
    change P.Triple w W G nS (· = (g, [i])) (P.body a.pre) _
    rw [hbp]
    refine (pre_triple hv hrow hpr hB hnth hdrop hcons hunpair hRbw hfit hW hR hz hi
      (hnP hz hi)).conseq (fun _ h => h) fun y hy z' hR' => ?_
    obtain rfl := state_unique hB hu hR hR'
    simp only [Ne.symm hsp, ↓reduceIte, List.getD_cons_zero]
    simpa [PrePost] using hy
  step_post {g g' v} h z hR := by
    have := h z hR
    simp only [↓reduceIte, StepPost, List.getD_cons_zero] at this
    exact this
  pre_post {g g' i v} h z hR := by
    have := h z hR
    simp only [Ne.symm hsp, ↓reduceIte, List.getD_cons_zero, PrePost] at this
    simpa using this

include hv hrow hpr hB hnth hdrop hcons hpair hunpair hRbw hfit hfitb hW hn hnP hu hbs hbp
  hsp in
/-- **The edge procedure of the descent tour** meets `Turing.CounterProgram.WithCalls.Tour.EdgeHyp`
within the budget of the step and predecessor procedures plus its two arguments, for a radix `B`
above the ports of the legal states. -/
theorem descent_edgeHyp {K h E : ℕ}
    (hT : (D.tour root).Hyp (D.Legal root Lb) Lb .start (.done []) port K 5 h)
    (hport : ∀ {z}, D.Legal root Lb z → port z.2 < B)
    (hb : P.body E = edgeBody a.toEdgeIdx B (.mul (.const (2 * B * B)) (.reg 1))
      (D.pk root B (.done [])))
    (hWe : ∀ {z}, D.Legal root Lb z → width [B + K + 8, B + K + 8, D.pk root B z.2] ≤ W) :
    EdgeHyp (edgeSpec (D.tour root) (D.Legal root Lb) Lb (EdgeR Rb' a.node (D.pk root B))
      (EdgeRb Rb' a.node) .start (.done []) port K (width [B + K + 8, B + K + 8] + 1 + nS))
      P w W G (D.tour root) (D.Legal root Lb) Lb (EdgeR Rb' a.node (D.pk root B))
      (EdgeRb Rb' a.node) .start (.done []) port K E (width [B + K + 8, B + K + 8] + 1 + nS) :=
  edgeHyp hT (descent_stepHyp hv hrow hpr hB hnth hdrop hcons hpair hunpair hRbw hfit
      hW hn hnP hu hbs hbp hsp) (by omega) hport
    (fun i _ => by simp [pk_start]; ring) rfl hRbw hfit hfitb
    (fun hR hR' => (state_unique hB hu hR hR').symm) (fun hb hb' => hu hb.1 hb'.1) hWe hb

end Assembly

/-! ### Budgets -/

section Need

variable {budget : ρ → ℕ} {slack : ρ → ℕ → ℕ} {α : ℕ}

/-- **The budget of the step and predecessor procedures**: if the row procedures need at most `A`
times the budget of their row plus `cR`, less `β` times the slack of their group, then the budget
`A` times the budget of the root row plus a constant covers the step and the predecessor
procedures at every legal state. No record is charged: the frames of the calls hold only numbers
paid by the slack of the group of the call. -/
theorem descent_need (hBud : D.Budgeted budget slack α) (hs0 : ∀ c, slack c 0 ≤ 1)
    (hs1 : ∀ c ℓ, slack c ℓ ≤ slack c (ℓ + 1)) (hs2 : ∀ c ℓ, slack c (ℓ + 1) ≤ 2 * slack c ℓ)
    {nRow : List Record → ℕ → ℕ} {β A cR : ℕ} (hnRow : ∀ {rs c ℓ}, D.row root rs = some c →
      nRow rs ℓ + β * slack c ℓ ≤ A * budget c + cR)
    (hβ : 128 * α ≤ β) {Lb : σ → Prop} :
    let nS := A * budget root + cR + 64 * α + 32 * Nat.size D.ports + 32 * Nums.len D.tokens + 273
    (∀ {z}, D.Legal root Lb z → 16 * (2 * D.sCall z.2 + 1) + 1 + stepNeed nRow z.2 ≤ nS) ∧
      ∀ {z i}, D.Legal root Lb z → i < nc z.2 →
        16 * (2 * D.sPre z.2 + 1) + 1 + preNeed nRow z.2 i ≤ nS :=
  ⟨fun hz => (step_need_le hBud hnRow (by omega) hz.2).trans (by omega),
    fun hz hi => (pre_need_le hBud hs0 hs1 hs2 hnRow hβ hz.2 hi).trans (by omega)⟩

end Need

/-- **A capped move fits the need of a position procedure.** A need `A` times the root budget `M'`
plus a constant `c`, with the root budget at most `M - d`, is at most `α·M − β·d` if `α ≥ A` and
`(α - β)·d` pays the constant. The capped move of a descent tour has the need
`16(2s+1) + 1 + width [B+K+8, B+K+8] + 1 + nS` with `nS` from `PositionDescent.descent_need`;
it is entered from a group with slack `d ≥ 1` at a root budget of at most `M - d`. -/
theorem need_fits {A c α β M M' d : ℕ} (hM : M' + d ≤ M) (hA : A ≤ α) (hc : c + β * d ≤ α * d) :
    A * M' + c ≤ α * M - β * d := by
  have h1 : A * M' ≤ α * M' := Nat.mul_le_mul_right M' hA
  have h2 : α * (M' + d) ≤ α * M := Nat.mul_le_mul_left α hM
  rw [Nat.mul_add] at h2
  omega

end PositionDescent

section Capped

open Matrix.HierarchyParams.H4RankEnvironment Cslib.RowCompression NormalizedMoments
  Matrix.FourthRootHierarchyParams

variable {P : ℕ} [Fact P.Prime] {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin : ℕ} {base : Move ℕ} {low : RowCallData concreteParams.m → Move ℕ}
  {M₀ tokens : ℕ} {admits : ℕ → ℕ → Bool} {K : ℕ}

/-- **The budget of the step and predecessor procedures of the capped descent**: with the factor
`descentDigits p.walk N tokens` of `capDescent_budgeted` and the dyadic slacks of the rows, a
multiple `A` of the budget of the root row plus a constant. -/
theorem capDescent_need [NeZero N] (root : DescentRow P)
    {nRow : List PositionDescent.Record → ℕ → ℕ} {β A cR : ℕ}
    (hnRow : ∀ {rs r ℓ}, (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits
      K).row root rs = some r →
      nRow rs ℓ + β * r.slack ℓ ≤ A * r.budget + cR)
    (hβ : 128 * descentDigits p.walk N tokens ≤ β) {Lb : ℕ → Prop} :
    let D := capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K
    let nS := A * root.budget + cR + 64 * descentDigits p.walk N tokens +
      32 * Nat.size D.ports + 32 * Turing.CounterProgram.WithCalls.Nums.len D.tokens + 273
    (∀ {z}, D.Legal root Lb z →
      16 * (2 * D.sCall z.2 + 1) + 1 + PositionDescent.stepNeed nRow z.2 ≤ nS) ∧
      ∀ {z i}, D.Legal root Lb z → i < PositionDescent.nc z.2 →
        16 * (2 * D.sPre z.2 + 1) + 1 + PositionDescent.preNeed nRow z.2 i ≤ nS :=
  PositionDescent.descent_need capDescent_budgeted (fun r => (DescentRow.slack_zero r).le)
    DescentRow.slack_le_succ DescentRow.slack_succ_le hnRow hβ

end Capped

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
