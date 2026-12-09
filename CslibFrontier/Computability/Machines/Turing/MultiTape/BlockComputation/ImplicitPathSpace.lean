/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ImplicitPathCorrect
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleReadSearchSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Data.List.FinRange

/-!
# Native implicit block-tree navigation

Every provider branch is compiled for a fixed simulated work head. A fixed finite list of
provider searches is assembled and indexed by the runtime child number. Thus no head exponent
depends on runtime data. Following a path retains only its binary interval cursor and schedule.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.ImplicitPath

open MultiTapeTM MultiTapeTM.ComputableInSpace

private theorem fixedList {α β ι : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (items : List ι) (f : ι → α → β)
    (hf : ∀ i, ComputableInSpace (f i) encA encB (fun a => (encA a).length)) :
    ComputableInSpace (fun a => items.map (fun i => f i a)) encA (encList encB)
      (fun a => (encA a).length) := by
  induction items with
  | nil => exact budget_const []
  | cons i items ih => exact budget_cons (hf i) ih

/-- Binary schedule and current source interval. -/
@[expose] noncomputable def encProviderArgs : (ℕ × ℕ) ↪ List Bool := encProd encNat encNat

/-- Binary encoding of `(schedule, (horizon, (index, child)))` as framed binary naturals
(`encNat`). -/
enc_structure encChildArgs : Args where
  schedule : encNat, horizon : encNat, index : encNat, child : encNat

/-- One fixed work-head provider is computed in native linear space. -/
theorem provider_inSpace (k : ℕ) (p : Fin (k * 3)) :
    ComputableInSpace (fun a => provider k a p) encProviderArgs encNat
      (fun a => (encProviderArgs a).length) := by
  let hd := finProdFinEquiv.symm p
  have := ScheduleRead.search_inSpace k (hd.1.val + 1)
  have := ScheduleRead.encSearchArgs_mk_budget
    (fst encNat encNat) (snd encNat encNat) (budget_const (encB := encNat) hd.2.val)
  refine (by space : ComputableInSpace (fun a : ℕ × ℕ =>
      if (ScheduleRead.search k (hd.1.val + 1) ⟨a.1, a.2, hd.2.val⟩).isSome then
        (ScheduleRead.search k (hd.1.val + 1) ⟨a.1, a.2, hd.2.val⟩).getD 0 + 1
      else 0) encProviderArgs encNat (fun a => (encProviderArgs a).length)).of_enc_eq ?_
  rintro ⟨σ, n⟩
  change encNat (((ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩).map
    fun j => j + 1).getD 0) = encNat (if
      (ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩).isSome then
        (ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩).getD 0 + 1 else 0)
  cases ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩ <;> simp

/-- The provider family is fixed by the simulated machine, not by the runtime horizon. -/
theorem providers_inSpace (k : ℕ) :
    ComputableInSpace (providers k) encProviderArgs (encList encNat)
      (fun a => (encProviderArgs a).length) := by
  have h := fixedList encProviderArgs encNat (List.finRange (k * 3))
    (fun p a => provider k a p) (provider_inSpace k)
  exact h.of_enc_eq fun _ => by simp only [providers, List.ofFn_eq_map]

/-- Child navigation uses only binary comparisons and the fixed provider family. -/
theorem child_inSpace (k : ℕ) :
    ComputableInSpace (child k) encChildArgs encNat (fun a => (encChildArgs a).length) := by
  have := providers_inSpace k
  refine (by space : ComputableInSpace (fun a : Args =>
      if a.index = 0 then 0
      else if decide (a.index - 1 < a.horizon) && decide (a.child < k * 3 + 1) then
        if a.child = 0 then a.index - 1
        else (providers k (a.schedule, a.index - 1)).getD (a.child - 1) 0
      else 0) encChildArgs encNat (fun a => (encChildArgs a).length)).of_enc_eq ?_
  rintro ⟨σ, q, n, j⟩
  cases n with
  | zero => simp [child]
  | succ n =>
    by_cases hn : n < q <;> by_cases hj : j < k * 3 + 1 <;>
      simp [child, hn, hj]

/-- The actual path and its binary schedule/horizon storage. -/
@[expose] noncomputable def encWalkArgs : WalkArgs ↪ List Bool :=
  encProd encNat (encProd encNat (encList encNat))

/-- Private structured view of `WalkArgs` `(schedule, horizon, path)`. -/
private structure WalkView where
  /-- Binary schedule index (`encNat`). -/
  schedule : ℕ
  /-- Binary horizon / initial interval cursor (`encNat`). -/
  horizon : ℕ
  /-- Path of binary child indices to follow (`encList encNat`). -/
  path : List ℕ

/-- Bit-for-bit encoding of `WalkView` matching `encWalkArgs`: framed binary `schedule`, framed
binary `horizon`, then `encList encNat` `path`. -/
private enc_structure encWalkView : WalkView where
  schedule : encNat,
  horizon : encNat,
  path : (encList encNat)

private theorem pathStep_inSpace (k : ℕ) :
    ComputableInSpace (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
      child k ⟨p.1.1.1, p.1.1.2, p.1.2, p.2⟩)
      (encProd (encProd encProviderArgs encNat) encNat) encNat
      (fun p => (encProd (encProd encProviderArgs encNat) encNat p).length) := by
  have := child_inSpace k
  space

/-- Walking a stored path keeps only its decreasing binary interval cursor and fixed metadata. -/
theorem walk_inSpace (k : ℕ) :
    ComputableInSpace (walk k) encWalkArgs encNat (fun a => (encWalkArgs a).length) := by
  have hstates (a : WalkView) (i : ℕ) (_hi : i ≤ a.path.length) :
      (encNat ((a.path.take i).foldl (fun n j => child k ⟨a.schedule, a.horizon, n, j⟩)
        a.horizon)).length ≤ (encNat a.horizon).length :=
    length_encNat_mono (walk_le k a.schedule a.horizon (a.path.take i))
  have hspace (a : WalkView) (i : ℕ) (hi : i < a.path.length) :
      (encProd (encProd encProviderArgs encNat) encNat
        (((a.schedule, a.horizon), (a.path.take i).foldl
          (fun n j => child k ⟨a.schedule, a.horizon, n, j⟩) a.horizon), a.path[i])).length ≤
            16 * ((encWalkView a).length + 1) := by
    have hc := hstates a i hi.le
    have hm := length_le_encList_of_mem encNat (List.getElem_mem hi)
    enc_len [encWalkView_apply, encWalkViewFields, encProviderArgs] at *
  have hfold := ComputableInSpace.foldlWith
    (encIn := encWalkView) (encP := encProviderArgs) (encB := encNat)
    (encA := encNat) (encL := encList encNat)
    (par := fun a : WalkView => (a.schedule, a.horizon))
    (list := fun a : WalkView => a.path) (init := fun a : WalkView => a.horizon)
    (Sp := fun a => (encWalkView a).length) (Sl := fun a => (encWalkView a).length)
    (Si := fun a => (encWalkView a).length)
    (Q := fun a => 16 * ((encWalkView a).length + 1))
    (B := fun a => (encNat a.horizon).length)
    (step := fun par n j => child k ⟨par.1, par.2, n, j⟩)
    (by space) (by space) (by space) (pathStep_inSpace k)
    hspace hstates
  let toView : WalkArgs → WalkView := fun (σ, q, p) => ⟨σ, q, p⟩
  have henc (a : WalkArgs) : encWalkArgs a = encWalkView (toView a) := by
    rcases a with ⟨_, _, _⟩
    simp only [toView, encWalkArgs, encWalkView_apply, encWalkViewFields, encProd_apply]
  exact ((hfold.of_encIn_eq (encIn' := encWalkArgs) toView henc).weaken
    (.of_le_linear 100 100 fun ⟨σ, q, p⟩ => by
      dsimp only [toView]
      enc_len [encWalkView_apply, encWalkViewFields, encWalkArgs, encProviderArgs])).of_enc_eq
    fun ⟨_, _, _⟩ => rfl

end Turing.MultiTapePTM.BlockComputation.ImplicitPath
