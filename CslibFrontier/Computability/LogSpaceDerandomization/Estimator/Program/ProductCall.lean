/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.Leaf
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.RowArgs

/-!
# The product line with its calls set up

A product descriptor reads two rows (`Desc.firstRowCall`, `Desc.secondRowCall`). The procedure of
its line asks them through the row-call interface, so the arguments of the two calls and the
environment they read have to be in registers while it runs:

1. `productArgsBody` writes the arguments of the two calls (`productArgs_writes`);
2. a move procedure writes the environment moved by the word of the descriptor into the
   environment registers, and a second one restores it (`SetGlobals` hypotheses: the move is
   invertible and restores the global registers exactly);
3. the product line answers its digits on the calls of the registers;
4. the environment is restored and the arguments are cleared.

`productCall_digitProc` composes these with two nested `setBody`. While the line runs, the two
frames of `setBody` hold one register each: no endpoint and no record is held across a call.

## Main results

* `Desc.lineDigits_of_product_calls`: the line of a product descriptor on calls equal to its
  first and second calls.
* `productArgs_calls`: after the writes of the arguments and the move of the environment, the calls
  of the registers are the calls of the descriptor.
* `productCall_digitProc`: the product line with its calls set up.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Turing.CounterProgram Turing.CounterProgram.WithCalls
open Turing.CounterProgram.WithCalls.Digits Turing.MultiTapeTM

attribute [-simp] List.getD_eq_getElem?_getD

/-- **The line of a product descriptor on its calls.** If the left factor exists and the calls
`rL`, `rR` are the calls of the two factors at the visit `v`, the line reads the product at the
position of `rL`. -/
theorem Desc.lineDigits_of_product_calls {m : ℕ} (D : Desc m) (read : DescriptorRead m)
    (c : ℕ) (τ : RowTaskData m) (rounds N d P : ℕ) (v : DescVisitData) (x : ℕ)
    {κ : RowKind (Fin (m + 1))} (hk : D.kind = .product) (hκ : τ.kind.leftFactor rounds = some κ)
    {rL rR : RowCallData m} (hL : rL = ⟨τ.left κ, v.tableBudget, v.environment, D.left % N⟩)
    (hR : rR = ⟨τ.right (D.exponent τ.frame.a d), v.tableBudget, v.environment, D.right % N⟩) :
    D.lineDigits read c τ rounds N d P v x =
      ((read.position rL x).map fun z =>
        productDigits c P τ.stage (read.row rL x) (read.row rR z)).getD fun _ => zeroDig := by
  subst hL hR
  rw [lineDigits, hk]
  simp only [RowTaskData.resolveLeft, hκ, Option.map_some, Option.bind_some]

/-- The line of a product descriptor whose task has no left factor is zero. -/
theorem Desc.lineDigits_of_product_none {m : ℕ} (D : Desc m) (read : DescriptorRead m)
    (c : ℕ) (τ : RowTaskData m) (rounds N d P : ℕ) (v : DescVisitData) (x : ℕ)
    (hk : D.kind = .product) (hκ : τ.kind.leftFactor rounds = none) :
    D.lineDigits read c τ rounds N d P v x = fun _ => zeroDig := by
  rw [lineDigits, hk]
  simp only [RowTaskData.resolveLeft, hκ, Option.map_none, Option.bind_none, Option.getD_none]

/-- The table budget of a visit is the budget of the descriptor. -/
theorem Desc.tableBudget_of_visitContext {m : ℕ} (D : Desc m) {p : EstimatorParams}
    {τ : RowTaskData m} {M d P : ℕ} {σ : EnvData 3} {v : DescVisitData}
    (hv : D.visitContext p τ M d P σ = some v) : v.tableBudget = D.budget τ.frame.a M d := by
  unfold visitContext at hv
  split at hv
  · cases hv; rfl
  · cases hv

/-- **The calls of the registers.** At the global registers `g` that hold the arguments of the
task `τ` and the decoded descriptor `D` and store `τ`, the writes of `productArgsBody` followed by
a move `mv` that writes the environment of the visit `v` and keeps the arguments and the suffix
stacks,
give the registers whose calls are the two calls of `D` at `v`. -/
theorem productArgs_calls {m rounds N M d P : ℕ} {A AL AR : RowArgIdx} {R : DecodeIdx}
    {Y : RowCallIdx} {D : Desc m} {p : EstimatorParams} {τ : RowTaskData m} {σ : EnvData 3}
    {κ : RowKind (Fin (m + 1))} {v : DescVisitData} {g : List ℕ} {mv : List ℕ → List ℕ}
    (hnd : (productArgsOutputs AL AR).Nodup)
    (hsfxO : ∀ r ∈ Y.stackRegs, r ∉ productArgsOutputs AL AR)
    (ht : (A.task.map fun i => g.getD i 0) = .ofTask τ) (hκ : τ.kind.leftFactor rounds = some κ)
    (hk : g.getD R.exponent 0 = D.exponent τ.frame.a d) (hM : g.getD R.budget 0 = M)
    (hd : g.getD R.slack 0 = d) (hdiff : g.getD R.diff 0 = D.diff)
    (hs : g.getD R.sign 0 = if D.sign then 1 else 0) (hl : g.getD R.left 0 = D.left)
    (hr : g.getD R.right 0 = D.right) (hN : g.getD R.ports 0 = N)
    (hv : D.visitContext p τ M d P σ = some v) (hst : Y.Stores τ σ g)
    (hmvA : ∀ r ∈ productArgsOutputs AL AR,
      (mv (productArgsAt rounds A AL AR R g)).getD r 0 =
        (productArgsAt rounds A AL AR R g).getD r 0)
    (hmvE : ∀ j, (mv (productArgsAt rounds A AL AR R g)).getD (Y.env j) 0 =
      RowCall.channelCode (v.environment j))
    (hmvS : ∀ r ∈ Y.stackRegs, (mv (productArgsAt rounds A AL AR R g)).getD r 0 =
      (productArgsAt rounds A AL AR R g).getD r 0) :
    AL.call m Y (mv (productArgsAt rounds A AL AR R g)) =
        ⟨τ.left κ, v.tableBudget, v.environment, D.left % N⟩ ∧
      AR.call m Y (mv (productArgsAt rounds A AL AR R g)) =
        ⟨τ.right (D.exponent τ.frame.a d), v.tableBudget, v.environment, D.right % N⟩ := by
  set g' := productArgsAt rounds A AL AR R g
  obtain ⟨hLt, hLb, hLp, hRt, hRb, hRp⟩ :=
    productArgs_writes (rounds := rounds) (A := A) (AL := AL) (AR := AR) (κ := κ) hnd ht hκ hk hM
      hd hdiff hs hl hr hN
  have hsfx : ∀ r ∈ Y.stackRegs, (mv g').getD r 0 = g.getD r 0 := fun r hr => by
    rw [hmvS r hr]
    refine getD_writes_of_not_mem ?_
    rw [loadStoreWrites, List.map_map]
    change r ∉ (productArgsStores rounds AL AR).map Prod.fst
    rw [map_fst_productArgsStores]
    exact hsfxO r hr
  have hkeep : ∀ i ∈ productArgsOutputs AL AR, (mv g').getD i 0 = g'.getD i 0 := hmvA
  have hmapL : (AL.task.map fun i => (mv g').getD i 0) = AL.task.map fun i => g'.getD i 0 :=
    RowTaskArgs.map_congr fun i hi => hkeep i (by simp [productArgsOutputs, hi])
  have hmapR : (AR.task.map fun i => (mv g').getD i 0) = AR.task.map fun i => g'.getD i 0 :=
    RowTaskArgs.map_congr fun i hi => hkeep i (by simp [productArgsOutputs, hi])
  have hb := D.tableBudget_of_visitContext hv
  constructor
  · refine RowArgIdx.call_of_stores (hmapL.trans hLt) ?_ ?_
      (hst.left κ hmvE hsfx)
    · rw [hkeep _ (by simp [productArgsOutputs]), hb]; exact hLb
    · rw [hkeep _ (by simp [productArgsOutputs])]; exact hLp
  · refine RowArgIdx.call_of_stores (hmapR.trans hRt) ?_ ?_
      (hst.right _ hmvE hsfx)
    · rw [hkeep _ (by simp [productArgsOutputs]), hb]; exact hRb
    · rw [hkeep _ (by simp [productArgsOutputs])]; exact hRp

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-- **The product line with its calls set up.** The procedure `self` writes the arguments of the
two calls (`st`, `cl`: `productArgsBody` and its clearing), moves the environment (`mvSt`, `mvCl`),
and asks the product line `line` on the calls of the registers. If at the registers so set the
calls are the two calls of the descriptor at the visit `v` and the cursor is unchanged, `self`
answers the line of the descriptor. -/
theorem productCall_digitProc {m : ℕ} {read : DescriptorRead m} {Y : RowCallIdx}
    {AL AR : RowArgIdx} {self inner st cl mvSt mvCl line pl J D b n c rounds N d P' : ℕ}
    {Ok Ok₁ Ok₂ : List ℕ → Prop} {F mv : List ℕ → List ℕ} {Dd : Desc m} {τ : RowTaskData m}
    {κ : RowKind (Fin (m + 1))} {v : DescVisitData}
    (hself : P.body self = setBody st inner cl) (hinner : P.body inner = setBody mvSt line mvCl)
    (hst : SetGlobals P w W G pl st Ok (fun g => g) F J n)
    (hcl : SetGlobals P w W G pl cl Ok F (fun g => g) J n)
    (hmv : SetGlobals P w W G pl mvSt Ok₁ (fun g => g) mv J n)
    (hmvb : SetGlobals P w W G pl mvCl Ok₁ mv (fun g => g) J n)
    (hline : DigitProc P w W G pl line Ok₂ (fun g t =>
      (((read.position (AL.call m Y g) (Y.curAt g)).map fun z =>
        productDigits c P' τ.stage (read.row (AL.call m Y g) (Y.curAt g))
          (read.row (AR.call m Y g) z)).getD (fun _ => zeroDig) t).val) J D b)
    (hOk₁ : ∀ g, Ok g → Ok₁ (F g)) (hOk₂ : ∀ g, Ok₁ g → Ok₂ (mv g))
    (hk : Dd.kind = .product) (hκ : τ.kind.leftFactor rounds = some κ)
    (hcalls : ∀ g, Ok g →
      AL.call m Y (mv (F g)) = ⟨τ.left κ, v.tableBudget, v.environment, Dd.left % N⟩ ∧
        AR.call m Y (mv (F g)) =
          ⟨τ.right (Dd.exponent τ.frame.a d), v.tableBudget, v.environment, Dd.right % N⟩)
    (hcur : ∀ g, Ok g → Y.curAt (mv (F g)) = Y.curAt g) (hW : 18 ≤ W) :
    DigitProc P w W G pl self Ok
      (fun g t => (Dd.lineDigits read c τ rounds N d P' v (Y.curAt g) t).val) J D
      (max (max b n + 10) n + 10) := by
  have hi := setBody_digitProc (x := fun g t =>
      (((read.position (AL.call m Y g) (Y.curAt g)).map fun z =>
        productDigits c P' τ.stage (read.row (AL.call m Y g) (Y.curAt g))
          (read.row (AR.call m Y g) z)).getD (fun _ => zeroDig) t).val)
    hinner hmv hmvb hline hOk₂ (fun _ _ => isSignedStream_val _) hW
  have ho := setBody_digitProc hself hst hcl hi hOk₁ (fun _ _ => isSignedStream_val _) hW
  refine ho.congr fun g hg => ?_
  obtain ⟨hL, hR⟩ := hcalls g hg
  funext t
  rw [Desc.lineDigits_of_product_calls Dd read c τ rounds N d P' v (Y.curAt g) hk hκ hL hR,
    hcur g hg]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
