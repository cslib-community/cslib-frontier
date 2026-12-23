/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPrevConsumer
public import CslibFrontier.Foundations.Data.List.PrevIdx

/-!
# Budgeted predicate search for previous argument slots on a `Dag`

The previous-consumer search on a `Dag` asks for the largest argument slot `< k` of node `i`
that reads a given wire. Where `Dag.outPreimagesDesc` cannot list the outputs of an earlier part
that carry the wire, for instance at a constant gate of a substitution node, the search instead
looks in the later part for every slot whose input wire is traced back to the wire. This file
provides that second search.

A search answers with a `PrevResult`: a hit, a certified miss, or `unknown` when its budget runs
out. `PrevResult.Sound` relates the answer to `listPrevIdx?` over the argument wires of the node,
so `unknown` is always sound. The predicate on input wires is first-order data, a list of
`PredStep`s evaluated by `Dag.evalPred`, so that a recursive call into a child only extends the
list: a parallel or replicated child shifts the wire, and the later part of a composition traces
it through an output of the earlier part. An interval of input wires that contains every wire
satisfying the predicate prunes the search, and `Dag.childSupportImage` carries this interval
across a composition whose earlier part is a single wiring or substitution node.

## Main definitions

* `PrevResult`, `PrevResult.Sound`: the three-valued answer of a budgeted search and its meaning.
* `PredStep`, `Dag.evalPred`: first-order predicates on wires, traced through output descents.
* `Dag.childSupportImage`: an interval of outputs of a node that carry wires of a given interval.
* `replicatePrevLoop`: the budgeted loop over the copies of a replicated node.
* `Dag.argPrevPredDesc`: the budgeted search for the largest argument slot before a cutoff that
  reads an input wire satisfying a predicate.

## Main results

* `Dag.childSupportImage_spec`: the interval contains every output carrying a wire of the input
  interval.
* `replicatePrevLoop_sound`: the loop over copies is sound if each copy's search is.
* `Dag.argPrevPredDesc_sound`: every `hit` and `miss` of the search agrees with `listPrevIdx?`
  over the argument wires of node `i`. This holds on any `Dag` whose children precede their
  parents and whose arities agree, with a valid cache and the `Dag.allGates` table, when
  `i < fuel` and `i ≤ outFuel`, and when `[lo, hi)` contains every input wire of node `i` that
  satisfies the predicate.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Circuit

/-! ### Sound three-valued previous-index result -/

/-- Result of a budgeted previous-consumer search: exact match `hit j`, certified absence `miss`,
or `unknown` when a budget was exhausted. -/
inductive PrevResult where
  /-- The search found the index `j`. -/
  | hit (j : ℕ)
  /-- The search certified that there is no index. -/
  | miss
  /-- The search ran out of budget. -/
  | unknown
  deriving DecidableEq

namespace PrevResult

/-- Convert an exact `Option ℕ` to a `PrevResult`. -/
def ofOption : Option ℕ → PrevResult
  | some j => hit j
  | none => miss

/-- A `PrevResult` is sound for `target : Option ℕ` if `hit j` means `target = some j` and `miss`
means `target = none`. -/
def Sound (r : PrevResult) (target : Option ℕ) : Prop :=
  match r with
  | hit j => target = some j
  | miss => target = none
  | unknown => True

/-- An exact answer is sound for itself. -/
theorem sound_ofOption (x : Option ℕ) : Sound (ofOption x) x := by
  cases x <;> rfl

/-- Search a concatenation with a cutoff. Either the right part is pruned
(the cutoff lies in the left part, or the predicate misses on the right),
or a right miss gives the left part one less unit of fallback budget. -/
private theorem sound_pred_append {off budget k : ℕ} {l r : List ℕ} {P : ℕ → Bool}
    {left right : PrevResult} {skipRight skipLeft : Prop}
    [Decidable skipRight] [Decidable skipLeft] {fallback : ℕ → PrevResult}
    (hlen : l.length = off) (hshort : k ≤ off → skipRight)
    (hprune : skipRight → off < k → listPrevIdx? r P (k - off) = none)
    (hl : skipRight → left.Sound (listPrevIdx? l P k))
    (hr : right.Sound (listPrevIdx? r P (k - off)))
    (hs : skipLeft → listPrevIdx? l P off = none)
    (hf : ∀ b, (fallback b).Sound (listPrevIdx? l P off)) :
    (if skipRight then left else
      match (generalizing := false) right with
      | hit j => hit (off + j)
      | unknown => unknown
      | miss => if skipLeft then miss else match budget with
        | 0 => unknown
        | b + 1 => fallback b).Sound (listPrevIdx? (l ++ r) P k) := by
  rw [listPrevIdx?_append, hlen]
  by_cases hk : k ≤ off
  · rw [ite_eq_left hk, ite_eq_left (hshort hk)]
    exact hl (hshort hk)
  rw [ite_eq_right hk]
  by_cases h : skipRight
  · rw [ite_eq_left h, hprune h (lt_of_not_ge hk)]
    simpa only [listPrevIdx?_of_length_le (l := l) (k := k) (by omega), hlen] using hl h
  rw [ite_eq_right h]
  cases right <;> simp only [Sound] at hr
  · rw [hr]
    rfl
  · rw [hr]
    dsimp only
    split
    · exact hs ‹_›
    · cases budget with | zero => trivial | succ b => exact hf b
  · trivial

end PrevResult

/-- Truncate a family of equal-length blocks at a support cutoff, or earlier
when the slot bound already ends the search. -/
private theorem listPrevIdx_clip_blocks {B : ℕ → List ℕ} {L m hi k : ℕ} {P : ℕ → Bool}
    (hlen : ∀ q, (B q).length = L) (hL : 0 < L) (hhi : hi ≤ m)
    (hout : ∀ q, hi ≤ q → ∀ x ∈ B q, P x = false) :
    listPrevIdx? ((List.range m).flatMap B) P k =
      listPrevIdx? ((List.range (min hi ((k - 1) / L + 1))).flatMap B) P k := by
  refine eq_of_exists_mem_ge_iff fun a => ?_
  rw [exists_mem_listPrevIdx?_flatMap_range_iff, exists_mem_listPrevIdx?_flatMap_range_iff]
  refine exists_congr fun q => ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
  obtain ⟨_, i, hi', _⟩ := h
  have hk : q * L < k := by
    by_contra hle
    simp [List.length_flatMap, hlen, Nat.sub_eq_zero_of_le (not_lt.mp hle)] at hi'
  refine lt_min (lt_of_not_ge fun hq => ?_)
    (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hL).2 (by omega)))
  rw [listPrevIdx?_eq_none_of_forall (hout q hq)] at hi'
  cases hi'

/-! ### Budgeted loop over the copies of a replicated node -/

/-- Budgeted downward loop across copies `q, q - 1, …, qLo` of a `replicate` node. -/
def replicatePrevLoop (n Ac lo hi qLo : ℕ)
    (search : ℕ → ℕ → ℕ → ℕ → ℕ → PrevResult) : ℕ → ℕ → ℕ → PrevResult
  | budget, q, lim =>
    let lo' := if q = qLo then lo - q * n else 0
    let hi' := min n (hi - q * n)
    match search budget q lo' hi' lim with
    | .hit j => .hit (q * Ac + j)
    | .unknown => .unknown
    | .miss =>
      if q ≤ qLo then .miss
      else match budget with
        | 0 => .unknown
        | b' + 1 => replicatePrevLoop n Ac lo hi qLo search b' (q - 1) Ac

/-- The loop over copies is sound when the search inside each copy is sound and the copies
below `qLo` contain no match. -/
theorem replicatePrevLoop_sound {n Ac lo hi qLo qBound : ℕ} {B : ℕ → List ℕ} {Q : ℕ → Bool}
    (hLen : ∀ q, (B q).length = Ac)
    (hlow : ∀ q < qLo, ∀ x ∈ B q, Q x = false)
    {search : ℕ → ℕ → ℕ → ℕ → ℕ → PrevResult}
    (hsearch : ∀ b q lim, qLo ≤ q → q ≤ qBound → 0 < lim → lim ≤ Ac →
      (search b q (if q = qLo then lo - q * n else 0) (min n (hi - q * n)) lim).Sound
        (listPrevIdx? (B q) Q lim)) :
    ∀ budget q lim, qLo ≤ q → q ≤ qBound → 0 < lim → lim ≤ Ac →
      (replicatePrevLoop n Ac lo hi qLo search budget q lim).Sound
        (listPrevIdx? ((List.range (q + 1)).flatMap B) Q (q * Ac + lim))
  | budget, q, lim, hqLo, hqHi, hlim0, hlimLe => by
    unfold replicatePrevLoop
    dsimp only
    have hstep := hsearch budget q lim hqLo hqHi hlim0 hlimLe
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, listPrevIdx?_append,
      show ((List.range q).flatMap B).length = q * Ac by simp [List.length_flatMap, hLen],
      ite_eq_right (not_le_of_gt (Nat.lt_add_of_pos_right hlim0)), Nat.add_sub_cancel_left]
    cases hr : search budget q (if q = qLo then lo - q * n else 0) (min n (hi - q * n)) lim with
    | unknown => trivial
    | hit j =>
      rw [hr] at hstep
      change _ = some j at hstep
      rw [hstep]
      rfl
    | miss =>
      rw [hr] at hstep
      simp only [PrevResult.Sound] at hstep
      rw [hstep]
      by_cases hle : q ≤ qLo
      · rw [ite_eq_left hle]
        exact listPrevIdx?_flatMap_range B _ Q _ [] fun s hs _ => hlow s (hs.trans_le hle)
      rw [ite_eq_right hle]
      cases budget with
      | zero => trivial
      | succ b =>
        cases q with
        | zero => omega
        | succ q =>
          rw [Nat.succ_mul]
          exact replicatePrevLoop_sound hLen hlow hsearch b q Ac (by omega) (by omega)
            (hlim0.trans_le hlimLe) le_rfl

/-! ### First-order wire-trace predicates -/

/-- One step in a first-order wire-trace predicate pushed across `parallel`, `replicate`, and `comp`
nodes without higher-order closures. -/
inductive PredStep where
  /-- Shift wire index by `off`: `u ↦ off + u`. -/
  | shift (off : ℕ)
  /-- Trace through output `u` of node `c`, optionally requiring the output wire `< limit`. -/
  | out (c : ℕ) (limit : Option ℕ)
  deriving DecidableEq

/-! ### Budgeted predicate search over input-reading argument slots -/

/-- A valid cache counts the argument wires of each node. -/
theorem DagCache.Valid.arity_eq {W S F : Type*} [DagWireMap W] [DagSubstMap S] [DagCodeFamily F]
    {D : Dag W S F} {K : DagCache} (hK : K.Valid D) (i : ℕ) :
    K.arity i = (argWires (D.code i)).length := by
  rw [(hK i).2.2, length_argSlots, length_argWires, dagArity]

namespace Dag

variable {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F]

/-- Evaluate one `PredStep`, tracing an output step with the descent `Dag.outDesc`. -/
def evalPredStep (D : Dag WireExpr SubstExpr F) (K : DagCache) (outFuel : ℕ) :
    PredStep → ℕ → Option ℕ
  | .shift off, u => some (off + u)
  | .out c lim, u =>
    (D.outDesc K outFuel c u).bind fun w =>
      match lim with
      | none => some w
      | some n => if w < n then some w else none

/-- Evaluate a first-order wire-trace predicate `(steps, target)` on wire `u`. -/
def evalPred (D : Dag WireExpr SubstExpr F) (K : DagCache) (outFuel : ℕ) :
    List PredStep → ℕ → ℕ → Bool
  | [], target, u => u == target
  | s :: rest, target, u =>
    match D.evalPredStep K outFuel s u with
    | some v => D.evalPred K outFuel rest target v
    | none => false

/-- A shift step moves the wire before the remaining steps. -/
@[simp] theorem evalPred_shift (D : Dag WireExpr SubstExpr F) (K : DagCache) (outFuel : ℕ)
    (off : ℕ) (steps : List PredStep) (target u : ℕ) :
    D.evalPred K outFuel (.shift off :: steps) target u =
      D.evalPred K outFuel steps target (off + u) := rfl

/-- An output step with a limit traces the wire and checks the limit. -/
theorem evalPred_out_some (D : Dag WireExpr SubstExpr F) (K : DagCache) (outFuel : ℕ)
    (c n : ℕ) (steps : List PredStep) (target u : ℕ) :
    D.evalPred K outFuel (.out c (some n) :: steps) target u =
      match D.outDesc K outFuel c u with
      | some w => decide (w < n) && D.evalPred K outFuel steps target w
      | none => false := by
  simp only [evalPred, evalPredStep]
  cases D.outDesc K outFuel c u with
  | none => rfl
  | some w => by_cases h : w < n <;> simp [h]

/-- An output step without a limit only traces the wire. -/
theorem evalPred_out_none (D : Dag WireExpr SubstExpr F) (K : DagCache) (outFuel : ℕ)
    (c : ℕ) (steps : List PredStep) (target u : ℕ) :
    D.evalPred K outFuel (.out c none :: steps) target u =
      match D.outDesc K outFuel c u with
      | some w => D.evalPred K outFuel steps target w
      | none => false := by
  simp only [evalPred, evalPredStep]
  cases D.outDesc K outFuel c u <;> rfl

/-- Conservative image of an input interval `[lo, hi)` through a single wiring or substitution
node, used when `argPrevPredDesc` pushes a predicate across a prefix `c` in `comp d c`. -/
def childSupportImage (D : Dag WireExpr SubstExpr F) (K : DagCache) (c lo hi : ℕ) : ℕ × ℕ :=
  match D.nodes[c]? with
  | some (.wire _ m f) => f.inputImage m lo hi
  | some (.subst _ m ρ) => ρ.inputImage m lo hi
  | _ => (0, K.outputCount c)

omit [DagCodeFamilySums F] in
/-- Every output of node `c` that carries an input wire in `[lo, hi)` lies in the image. -/
theorem childSupportImage_spec {D : Dag WireExpr SubstExpr F} (hD : D.ChildrenEarlier)
    {K : DagCache} (hK : K.Valid D) {c lo hi o u : ℕ} (hco : (D.code c).2[o]? = some u)
    (hun : u < D.inputs c) (hlo : lo ≤ u) (hhi : u < hi) :
    (D.childSupportImage K c lo hi).1 ≤ o ∧ o < (D.childSupportImage K c lo hi).2 := by
  have ho := (List.getElem?_eq_some_iff.mp hco).1
  unfold childSupportImage
  rcases hxc : D.nodes[c]? with _ | x
  · rw [(hK c).2.1]
    exact ⟨Nat.zero_le _, ho⟩
  · cases x with
    | wire n m f =>
      rw [hD.code_eq hxc] at ho hco
      simp only [DagNode.eval, List.length_map, List.length_range] at ho
      simp only [DagNode.eval, getElem?_map_range, ho, ↓reduceIte, WireExpr.wire_eq_eval,
        Option.some.injEq] at hco
      exact f.inputImage_spec ho (hco ▸ hlo) (hco ▸ hhi)
    | subst n m ρ =>
      rw [hD.code_eq hxc] at ho hco
      rw [D.inputs_of_getElem? hxc] at hun
      simp only [DagNode.eval, List.length_map, List.length_range] at ho
      simp only [DagNode.eval, getElem?_map_range, ho, ↓reduceIte, SubstExpr.subst_eq_eval,
        Option.some.injEq] at hco
      rcases hr : ρ.eval o with p | b
      · simp only [dagSubstWire, hr, Sum.elim_inl, id_eq] at hco
        exact ρ.inputImage_spec ho hr (hco ▸ hlo) (hco ▸ hhi)
      · simp only [dagSubstWire, hr, Sum.elim_inr] at hco
        simp only [DagNode.inputs] at hun
        omega
    | _ =>
      rw [(hK c).2.1]
      exact ⟨Nat.zero_le _, ho⟩

/-- Budgeted search for the largest argument slot `< k` of node `i` whose wire is an input wire
`u < D.inputs i` satisfying `D.evalPred K outFuel steps target u = true`, pruned using a
conservative support interval `[lo, hi)` and `budget` for `append`/`parallel`/`comp`/`replicate`
fallbacks. It answers `unknown` at `pi`, `balanced` and `propagate` nodes and whenever the fuel or
the fallback budget runs out. `Dag.argPrevPredDesc_sound` gives the premises under which its
other answers are exact. -/
def argPrevPredDesc (D : Dag WireExpr SubstExpr F) (K : DagCache) (AG : List Bool) (outFuel : ℕ) :
    ℕ → ℕ → ℕ → List PredStep → ℕ → ℕ → ℕ → ℕ → PrevResult
  | 0, _, _, _, _, _, _, _ => .unknown
  | fuel + 1, budget, i, steps, target, lo, hi, k =>
    if k = 0 ∨ hi ≤ lo then .miss
    else match D.nodes[i]? with
    | none => .miss
    | some (.leaf n cd) =>
      PrevResult.ofOption (listPrevIdx? (argWires cd)
        (fun u => decide (u < n) && D.evalPred K outFuel steps target u) k)
    | some (.gen n fam t) =>
      PrevResult.ofOption (listPrevIdx? (argWires (DagCodeFamily.member fam t))
        (fun u => decide (u < n) && D.evalPred K outFuel steps target u) k)
    | some (.wire ..) | some (.subst ..) => .miss
    | some (.append _ c d) =>
      let Ac := K.arity c
      if k ≤ Ac then D.argPrevPredDesc K AG outFuel fuel budget c steps target lo hi k
      else
        match D.argPrevPredDesc K AG outFuel fuel budget d steps target lo hi (k - Ac) with
        | .hit j => .hit (Ac + j)
        | .unknown => .unknown
        | .miss =>
          if Ac = 0 then .miss
          else match budget with
            | 0 => .unknown
            | b' + 1 => D.argPrevPredDesc K AG outFuel fuel b' c steps target lo hi Ac
    | some (.parallel n _ a b) =>
      let Aa := K.arity a
      if k ≤ Aa ∨ hi ≤ n then
        D.argPrevPredDesc K AG outFuel fuel budget a steps target lo (min hi n) (min k Aa)
      else
        match D.argPrevPredDesc K AG outFuel fuel budget b (.shift n :: steps) target
            (lo - n) (hi - n) (k - Aa) with
        | .hit j => .hit (Aa + j)
        | .unknown => .unknown
        | .miss =>
          if n ≤ lo then .miss
          else match budget with
            | 0 => .unknown
            | b' + 1 => D.argPrevPredDesc K AG outFuel fuel b' a steps target lo (min hi n) Aa
    | some (.comp n d c) =>
      let Ac := K.arity c
      if k ≤ Ac ∨ AG.getD c false then
        D.argPrevPredDesc K AG outFuel fuel budget c steps target lo hi (min k Ac)
      else
        let sup := D.childSupportImage K c lo hi
        match D.argPrevPredDesc K AG outFuel fuel budget d (.out c (some n) :: steps) target
            sup.1 sup.2 (k - Ac) with
        | .hit j => .hit (Ac + j)
        | .unknown => .unknown
        | .miss =>
          if Ac = 0 then .miss
          else match budget with
            | 0 => .unknown
            | b' + 1 => D.argPrevPredDesc K AG outFuel fuel b' c steps target lo hi Ac
    | some (.replicate n m c) =>
      let Ac := K.arity c
      if Ac = 0 ∨ m = 0 ∨ n = 0 then .miss
      else
        let qLo := lo / n
        let qHi := min m ((hi + n - 1) / n)
        if qHi ≤ qLo then .miss
        else
          let qMax := min (qHi - 1) ((k - 1) / Ac)
          if qMax < qLo then .miss
          else
            let lim := min Ac (k - qMax * Ac)
            replicatePrevLoop n Ac lo hi qLo
              (fun b q lo' hi' lim' =>
                D.argPrevPredDesc K AG outFuel fuel b c (.shift (q * n) :: steps) target
                  lo' hi' lim')
              budget qMax lim
    | some (.pi ..) | some (.balanced ..) | some (.propagate ..) => .unknown

/-- Soundness of `Dag.argPrevPredDesc`: on a `Dag` whose children precede their parents and whose
arities agree, with a valid cache, the `Dag.allGates` table, `i < fuel` and `i ≤ outFuel`, if
`[lo, hi)` contains every input wire of node `i` satisfying the predicate, every `hit` and `miss`
matches `listPrevIdx?` over `argWires (D.code i)` for input wires satisfying `evalPred`. -/
theorem argPrevPredDesc_sound [DagCodeFamilyGates F] {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hA : D.GateOutputArities)
    {K : DagCache} (hK : K.Valid D) (outFuel : ℕ) :
    ∀ fuel budget i, i < fuel → i ≤ outFuel →
      ∀ (steps : List PredStep) (target lo hi k : ℕ),
      (∀ u < D.inputs i, D.evalPred K outFuel steps target u = true → lo ≤ u ∧ u < hi) →
      (D.argPrevPredDesc K D.allGates outFuel fuel budget i steps target lo hi k).Sound
        (listPrevIdx? (argWires (D.code i))
          (fun u => decide (u < D.inputs i) && D.evalPred K outFuel steps target u) k)
  | 0, _, i, hi, _, _, _, _, _, _, _ => absurd hi (Nat.not_lt_zero i)
  | fuel + 1, budget, i, hi, hfo, steps, target, lo, hiB, k, hsup => by
    have ih (b j) (hj : j < i) :=
      argPrevPredDesc_sound hD hA hK outFuel fuel b j (by omega) (by omega)
    have noHit {j l h : ℕ} {path : List PredStep}
        (support : ∀ u < D.inputs j, D.evalPred K outFuel path target u = true → l ≤ u ∧ u < h)
        (empty : h ≤ l) (m : ℕ) :
        listPrevIdx? (argWires (D.code j))
          (fun u => decide (u < D.inputs j) && D.evalPred K outFuel path target u) m = none := by
      refine listPrevIdx?_eq_none_of_forall fun u _ => Bool.eq_false_iff.mpr fun hit => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
      have := support u hit.1 hit.2
      omega
    unfold argPrevPredDesc
    by_cases htriv : k = 0 ∨ hiB ≤ lo
    · rw [ite_eq_left htriv]
      rcases htriv with rfl | hle
      · exact listPrevIdx?_zero _ _
      · exact noHit hsup hle k
    · rw [ite_eq_right htriv]
      rcases hx : D.nodes[i]? with _ | x
      · rw [D.code_of_getElem?_eq_none hx]
        exact listPrevIdx?_eq_none_of_forall fun _ h => by simp at h
      · have hlt : ∀ j ∈ x.children, j < i := fun j hj => hD.lt hx hj
        rw [hD.code_eq hx]
        rw [D.inputs_of_getElem? hx] at hsup ⊢
        -- The left child of an append or composition uses the parent's entire input range.
        have sameInputs {j : ℕ} (hj : j < i) (size : D.inputs j = x.inputs) (b k : ℕ) :
            (D.argPrevPredDesc K D.allGates outFuel fuel b j steps target lo hiB k).Sound
              (listPrevIdx? (argWires (D.code j))
                (fun u => decide (u < x.inputs) && D.evalPred K outFuel steps target u) k) := by
          rw [← size]
          exact ih b j hj steps target lo hiB k (fun u hu => hsup u (size ▸ hu))
        -- Transport the search through a wire map by checking the predicate pointwise.
        have mapInputs (j n : ℕ) (wire : ℕ → ℕ) (steps' : List PredStep)
            (agree : ∀ u, (decide (wire u < n) && D.evalPred K outFuel steps target (wire u)) =
              (decide (u < D.inputs j) && D.evalPred K outFuel steps' target u)) (lim : ℕ) :
            listPrevIdx? ((argWires (D.code j)).map wire)
              (fun u => decide (u < n) && D.evalPred K outFuel steps target u) lim =
            listPrevIdx? (argWires (D.code j))
              (fun u => decide (u < D.inputs j) && D.evalPred K outFuel steps' target u) lim := by
          rw [listPrevIdx?_map]
          exact listPrevIdx?_congr fun u _ => agree u
        cases x with
        | leaf _ _ | gen _ _ _ => exact PrevResult.sound_ofOption _
        | wire _ _ _ => simp [DagNode.eval, PrevResult.Sound, listPrevIdx?]
        | subst _ _ _ => simp [DagNode.eval, argWires, PrevResult.Sound, listPrevIdx?]
        | append n c d =>
          have hc := hlt c (by simp [DagNode.children])
          have hd := hlt d (by simp [DagNode.children])
          obtain ⟨hcn, hdn⟩ := hA.append i n c d hx
          dsimp +instances only [DagNode.inputs] at hsup ⊢
          simp only [DagNode.eval, argWires_appendCode]
          have hDmap := mapInputs d n (shiftCodeWire n (D.code c).1.length) steps fun u => by
            unfold shiftCodeWire
            split_ifs with hun
            · simp [hdn, hun]
            · simp [hdn, hun, show ¬ u + (D.code c).1.length < n by omega]
          refine PrevResult.sound_pred_append (hK.arity_eq c).symm id
            (fun h h' => (h'.not_ge h).elim) (fun _ => sameInputs hc hcn budget k)
            (by
              rw [hDmap, hdn]
              exact sameInputs hd hdn budget _)
            (fun h => by rw [h, listPrevIdx?_zero]) (fun b => sameInputs hc hcn b _)
        | parallel n p a b =>
          have ha := hlt a (by simp [DagNode.children])
          have hb := hlt b (by simp [DagNode.children])
          obtain ⟨han, hbp⟩ := hA.parallel i n p a b hx
          have hAa := hK.arity_eq a
          dsimp +instances only [DagNode.inputs] at hsup ⊢
          simp only [DagNode.eval, argWires_parallelCode]
          have hAmap := mapInputs a (n + p) (shiftCodeWire n p) steps fun u => by
            unfold shiftCodeWire
            split_ifs with hun
            · simp [han, hun, show u < n + p by omega]
            · simp [han, hun, show ¬ u + p < n + p by omega]
          have hBmap := mapInputs b (n + p)
              (shiftCodeWire (n + p) (D.code a).1.length ∘ shiftCodeWire 0 n)
              (.shift n :: steps) fun u => by
            by_cases hup : u < p
            · simp [shiftCodeWire, hbp, hup, Nat.add_comm u n]
            · simp [shiftCodeWire, hbp, hup, show ¬ u + n < n + p by omega,
                show ¬ u + n + (D.code a).1.length < n + p by omega]
          have hsupA : ∀ u < D.inputs a,
              D.evalPred K outFuel steps target u = true → lo ≤ u ∧ u < min hiB n :=
            fun u hu hP => by
              rw [han] at hu
              have := hsup u (by omega) hP
              omega
          have hsupB : ∀ u < D.inputs b,
              D.evalPred K outFuel (.shift n :: steps) target u = true →
              lo - n ≤ u ∧ u < hiB - n :=
            fun u hu hP => by
              rw [hbp] at hu
              rw [evalPred_shift] at hP
              have := hsup (n + u) (by omega) hP
              omega
          refine PrevResult.sound_pred_append ((List.length_map _).trans hAa.symm) Or.inl
            (fun h hk => by
              have := h.resolve_left hk.not_ge
              rw [hBmap]
              exact noHit hsupB (by omega) _)
            (fun _ => by
              rw [hAmap, ← listPrevIdx?_min_length, ← hAa, min_comm (K.arity a)]
              exact ih budget a ha steps target lo (min hiB n) _ hsupA)
            (by
              rw [hBmap]
              exact ih budget b hb (.shift n :: steps) target (lo - n) (hiB - n) _ hsupB)
            (fun _ => (hAmap _).trans (noHit hsupA (by omega) _))
            (fun b' => (hAmap _).symm ▸ ih b' a ha steps target lo (min hiB n) _ hsupA)
        | comp n d c =>
          have hd := hlt d (by simp [DagNode.children])
          have hc := hlt c (by simp [DagNode.children])
          obtain ⟨hcn, hdn⟩ := hA.comp i n d c hx
          have hAc := hK.arity_eq c
          have hcOut (o) : D.outDesc K outFuel c o = (D.code c).2[o]? :=
            outDesc_eq hD hK outFuel c (by omega) o
          dsimp +instances only [DagNode.inputs] at hsup ⊢
          simp only [DagNode.eval, argWires_compCode]
          have hDmap := mapInputs d n (compCodeWire n (D.code c))
              (.out c (some n) :: steps) fun u => by
            rw [hdn, evalPred_out_some, hcOut]
            unfold compCodeWire
            by_cases hu : u < (D.code c).2.length
            · rw [ite_eq_left hu, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu,
                Option.getD_some]
              simp [hu]
            · rw [ite_eq_right hu]
              simp [hu, show ¬ n + (D.code c).1.length + (u - (D.code c).2.length) < n by omega]
          refine PrevResult.sound_pred_append hAc.symm Or.inl ?_
            (fun _ => by
              rw [← listPrevIdx?_min_length, ← hAc, min_comm]
              exact sameInputs hc hcn budget _)
            ?_ (fun h => by rw [h, listPrevIdx?_zero]) (fun b => sameInputs hc hcn b _)
          · intro h hk
            have hag := h.resolve_left hk.not_ge
            rw [hDmap]
            refine listPrevIdx?_eq_none_of_forall fun u _ => ?_
            rw [evalPred_out_some, hcOut]
            rcases hcu : (D.code c).2[u]? with _ | w
            · simp
            · have hge := allGates_spec hD hA c hag w (List.mem_of_getElem? hcu)
              simp [← hcn, not_lt_of_ge hge]
          · rw [hDmap]
            refine ih budget d hd (.out c (some n) :: steps) target _ _ _ fun o _ hP => ?_
            rw [evalPred_out_some, hcOut] at hP
            rcases hco : (D.code c).2[o]? with _ | w
            · simp [hco] at hP
            · rw [hco] at hP
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
              have hwb := hsup w hP.1 hP.2
              exact childSupportImage_spec hD hK hco (hcn.symm ▸ hP.1) hwb.1 hwb.2
        | replicate n m c =>
          have hcn : D.inputs c = n := hA.replicate i n m c hx
          dsimp +instances only [DagNode.inputs] at hsup ⊢
          simp only [DagNode.eval, argWires_replicateCode]
          set Q : ℕ → Bool := fun u => decide (u < m * n) && D.evalPred K outFuel steps target u
          set B : ℕ → List ℕ := fun q =>
            (argWires (D.code c)).map (replicateWire n (D.code c).1.length m q)
          change (if K.arity c = 0 ∨ m = 0 ∨ n = 0 then PrevResult.miss else _).Sound
            (listPrevIdx? ((List.range m).flatMap B) Q k)
          have hBlen (q) : (B q).length = K.arity c := by simp [B, hK.arity_eq c]
          have input_lt {q u : ℕ} (hq : q < m) (hu : u < n) : q * n + u < m * n :=
            (Nat.add_lt_add_left hu _).trans_le
              (by
                rw [← Nat.succ_mul]
                exact Nat.mul_le_mul_right n hq)
          have hBmap (q : ℕ) (hqm : q < m) :=
            mapInputs c (m * n) (replicateWire n (D.code c).1.length m q)
              (.shift (q * n) :: steps) fun u => by
              rw [evalPred_shift]
              simp only [replicateWire]
              split_ifs with hun
              · simp [hcn, hun, input_lt hqm hun]
              · simp [hcn, hun, show ¬ m * n + q * (D.code c).1.length + (u - n) < m * n by omega]
          by_cases hdeg : K.arity c = 0 ∨ m = 0 ∨ n = 0
          · rw [ite_eq_left hdeg]
            rcases hdeg with hAc0 | rfl | rfl
            · exact listPrevIdx?_flatMap_range B m Q k [] fun q _ _ x hx => by
                simp [List.length_eq_zero_iff.mp ((hBlen q).trans hAc0)] at hx
            · simp [PrevResult.Sound, listPrevIdx?]
            · exact listPrevIdx?_eq_none_of_forall fun _ _ => by simp [Q]
          rw [ite_eq_right hdeg]
          have hAcPos : 0 < K.arity c := by omega
          have hnPos : 0 < n := by omega
          set qLo := lo / n
          set qHi := min m ((hiB + n - 1) / n)
          have outside (q) (hq : q < qLo ∨ qHi ≤ q) (x) (hx : x ∈ B q) : Q x = false := by
            obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
            refine Bool.eq_false_iff.mpr fun hit => ?_
            simp only [Q, Bool.and_eq_true, decide_eq_true_eq, replicateWire] at hit
            split_ifs at hit with hu
            · have hw := hsup _ hit.1 hit.2
              have hqm := Nat.lt_of_mul_lt_mul_right (show q * n < m * n by omega)
              have hL := (Nat.div_lt_iff_lt_mul hnPos).2 (show lo < (q + 1) * n by
                rw [Nat.add_mul, Nat.one_mul]
                omega)
              have hR := (Nat.le_div_iff_mul_le hnPos).2 (show (q + 1) * n ≤ hiB + n - 1 by
                rw [Nat.add_mul, Nat.one_mul]
                omega)
              omega
            · omega
          rw [listPrevIdx_clip_blocks hBlen hAcPos (Nat.min_le_left ..)
            (fun q h => outside q (.inr h))]
          have empty (h : min qHi ((k - 1) / K.arity c + 1) ≤ qLo) :
              listPrevIdx? ((List.range (min qHi ((k - 1) / K.arity c + 1))).flatMap B) Q k =
                none :=
            listPrevIdx?_flatMap_range B _ Q k [] fun q hq _ => outside q (.inl (hq.trans_le h))
          by_cases hqEmpty : qHi ≤ qLo
          · rw [ite_eq_left hqEmpty]
            exact empty (by omega)
          rw [ite_eq_right hqEmpty]
          set qMax := min (qHi - 1) ((k - 1) / K.arity c)
          by_cases hqSmall : qMax < qLo
          · rw [ite_eq_left hqSmall]
            exact empty (by omega)
          rw [ite_eq_right hqSmall]
          set lim := min (K.arity c) (k - qMax * K.arity c)
          have hqMaxMul : qMax * K.arity c < k := by
            have := (Nat.le_div_iff_mul_le hAcPos).1
              (show qMax ≤ (k - 1) / K.arity c from Nat.min_le_right ..)
            omega
          rw [show min qHi ((k - 1) / K.arity c + 1) = qMax + 1 by
              rw [← Nat.add_min_add_right,
                Nat.sub_add_cancel ((Nat.zero_le qLo).trans_lt (lt_of_not_ge hqEmpty))],
            ← listPrevIdx?_min_length,
            show min ((List.range (qMax + 1)).flatMap B).length k = qMax * K.arity c + lim by
              simp [List.length_flatMap, hBlen, Nat.succ_mul]
              omega]
          refine replicatePrevLoop_sound (qBound := qMax) hBlen (fun q hq => outside q (.inl hq))
            (fun b q lim' _ hqLe _ _ => ?_) budget qMax lim (by omega)
            le_rfl (by omega) (Nat.min_le_left _ _)
          have hqm : q < m := by omega
          rw [hBmap q hqm]
          refine ih b c (hlt c (by simp [DagNode.children])) (.shift (q * n) :: steps) target
            (if q = qLo then lo - q * n else 0) (min n (hiB - q * n)) lim' fun u hu hP => ?_
          rw [hcn] at hu
          rw [evalPred_shift] at hP
          have hw := hsup _ (input_lt hqm hu) hP
          split <;> omega
        | pi _ _ _ | balanced _ _ _ _ _ | propagate _ => exact trivial

-- A composition whose earlier part is a substitution: its only argument slot reads the input
-- through the substitution's output, so the predicate search finds it. For target `1` with the
-- interval `[1, 2)`, the image of the interval under the substitution is empty, and the pruned
-- search certifies a miss.
private example [DagCodeFamilyGates F] :
    let D : Dag WireExpr SubstExpr F :=
      ⟨[.subst 1 1 (.inp .idE), .leaf 1 ([(.not, [0])], [1]), .comp 1 1 0], 2⟩
    let K : DagCache := ⟨[2, 1, 3], [1, 1, 1], [0, 1, 1]⟩
    D.argPrevPredDesc K D.allGates 3 3 1 2 [] 0 0 1 1 = .hit 0 ∧
      D.argPrevPredDesc K D.allGates 3 3 1 2 [] 1 1 2 1 = .miss := by
  intro D K
  have hD : D.ChildrenEarlier := by
    rintro (_ | _ | _ | i) hi <;> simp [D, DagNode.children] at hi ⊢
    omega
  -- The substitution's output is its input wire, so it is not a gate.
  have h0 : D.allGates.getD 0 false = false := hD.allGates_eq (x := .subst 1 1 (.inp .idE)) rfl
  generalize D.allGates = AG at h0 ⊢
  rcases AG with _ | ⟨b, AG⟩
  · exact ⟨rfl, rfl⟩
  · obtain rfl : b = false := h0
    exact ⟨rfl, rfl⟩

end Dag

end Cslib.Circuits.Boolean
