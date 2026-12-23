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
* `replicatePrevLoop`, `replicatePrevSearch`: the budgeted search over equal-length blocks whose
  matches lie in a stride-`n` interval, used for the copies of a replicated node.
* `Dag.argPrevPredDesc`: the budgeted search for the largest argument slot before a cutoff that
  reads an input wire satisfying a predicate.

## Main results

* `Dag.childSupportImage_spec`, `Dag.childSupportImage_evalPred`: the interval contains every
  output carrying a wire of the input interval, and every output traced to a wire satisfying a
  predicate supported in the input interval.
* `Dag.evalPred_out_of_allGates`: an output step through a node whose outputs are all gates
  reaches no input wire.
* `replicatePrevLoop_sound`, `replicatePrevSearch_sound`: the search over blocks is sound if each
  block's search is.
* `shiftCodeWire_lt_and`, `compCodeWire_lt_and`, `replicateWire_lt_and`: which wires of a
  combined code are inputs satisfying a predicate, in terms of the wires of a part.
* `Dag.argPrevPredDesc_sound`: every `hit` and `miss` of the search agrees with `listPrevIdx?`
  over the argument wires of node `i`, for every fuel. This holds on any `Dag` whose children
  precede their parents and whose arities agree, with a valid cache and the `Dag.allGates` table,
  when `i ≤ outFuel` and `[lo, hi)` contains every input wire of node `i` that satisfies the
  predicate.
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

/-- A predicate whose matches below `N` lie in an empty interval has no match. -/
theorem listPrevIdx?_eq_none_of_support {l : List ℕ} {P : ℕ → Bool} {N lo hi : ℕ}
    (support : ∀ u < N, P u = true → lo ≤ u ∧ u < hi) (empty : hi ≤ lo) (k : ℕ) :
    listPrevIdx? l (fun u => decide (u < N) && P u) k = none := by
  refine listPrevIdx?_eq_none_of_forall fun u _ => Bool.eq_false_iff.mpr fun hit => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
  have := support u hit.1 hit.2
  omega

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

/-- Budgeted search for the last match before the cutoff `k` in `m` blocks of length `Ac`, whose
matches lie in the stride-`n` support `[lo, hi)`: block `q` can only match when
`[q * n, (q + 1) * n)` meets `[lo, hi)`. The search clips the blocks to this support and to the
cutoff, then runs `replicatePrevLoop` downward from the last block left. -/
def replicatePrevSearch (n m Ac lo hi : ℕ) (search : ℕ → ℕ → ℕ → ℕ → ℕ → PrevResult)
    (budget k : ℕ) : PrevResult :=
  if Ac = 0 ∨ m = 0 ∨ n = 0 then .miss
  else
    let qLo := lo / n
    let qHi := min m ((hi + n - 1) / n)
    if qHi ≤ qLo then .miss
    else
      let qMax := min (qHi - 1) ((k - 1) / Ac)
      if qMax < qLo then .miss
      else replicatePrevLoop n Ac lo hi qLo search budget qMax (min Ac (k - qMax * Ac))

/-- The search over blocks is sound for a positive cutoff when each block's search is sound and
every block `q < m` with a match has `[q * n, (q + 1) * n)` meeting `[lo, hi)`. -/
theorem replicatePrevSearch_sound {n m Ac lo hi : ℕ} {B : ℕ → List ℕ} {Q : ℕ → Bool}
    (hLen : ∀ q, (B q).length = Ac)
    (hout : ∀ q < m, ∀ x ∈ B q, Q x = true → lo < (q + 1) * n ∧ q * n < hi)
    {search : ℕ → ℕ → ℕ → ℕ → ℕ → PrevResult}
    (hsearch : ∀ b q lim, q < m → 0 < lim → lim ≤ Ac →
      (search b q (if q = lo / n then lo - q * n else 0) (min n (hi - q * n)) lim).Sound
        (listPrevIdx? (B q) Q lim))
    (budget : ℕ) {k : ℕ} (hk : 0 < k) :
    (replicatePrevSearch n m Ac lo hi search budget k).Sound
      (listPrevIdx? ((List.range m).flatMap B) Q k) := by
  unfold replicatePrevSearch
  by_cases hdeg : Ac = 0 ∨ m = 0 ∨ n = 0
  · rw [ite_eq_left hdeg]
    refine listPrevIdx?_eq_none_of_forall fun x hx => Bool.eq_false_iff.mpr fun hQ => ?_
    obtain ⟨q, hqm, hxq⟩ := List.mem_flatMap.mp hx
    have hqm := List.mem_range.mp hqm
    have hq := hout q hqm x hxq hQ
    rcases hdeg with h | h | h
    · simp [List.length_eq_zero_iff.mp ((hLen q).trans h)] at hxq
    · omega
    · simp [h] at hq
  rw [ite_eq_right hdeg]
  have hAc : 0 < Ac := by omega
  have hn : 0 < n := by omega
  dsimp only
  set qLo := lo / n
  set qHi := min m ((hi + n - 1) / n)
  have hqHi : qHi ≤ m := Nat.min_le_left ..
  have outside (q) (hqm : q < m) (hq : q < qLo ∨ qHi ≤ q) (x) (hx : x ∈ B q) : Q x = false := by
    refine Bool.eq_false_iff.mpr fun hQ => ?_
    obtain ⟨hlo, hhi⟩ := hout q hqm x hx hQ
    have hL := (Nat.div_lt_iff_lt_mul hn).2 hlo
    have hR := (Nat.le_div_iff_mul_le hn).2 (show (q + 1) * n ≤ hi + n - 1 by
      rw [Nat.add_mul, Nat.one_mul]
      omega)
    omega
  -- Clip the blocks at the support and at the cutoff.
  have clip : listPrevIdx? ((List.range m).flatMap B) Q k =
      listPrevIdx? ((List.range (min qHi ((k - 1) / Ac + 1))).flatMap B) Q k := by
    refine Option.eq_of_exists_mem_ge_iff fun a => ?_
    rw [exists_mem_listPrevIdx?_flatMap_range_iff, exists_mem_listPrevIdx?_flatMap_range_iff]
    refine exists_congr fun q => ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
    obtain ⟨hqm, i, hi', _⟩ := h
    have hk : q * Ac < k := by
      by_contra hle
      simp [List.length_flatMap, hLen, Nat.sub_eq_zero_of_le (not_lt.mp hle)] at hi'
    refine lt_min (lt_of_not_ge fun hq => ?_)
      (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hAc).2 (by omega)))
    rw [listPrevIdx?_eq_none_of_forall (outside q hqm (.inr hq))] at hi'
    cases hi'
  rw [clip]
  have empty (h : min qHi ((k - 1) / Ac + 1) ≤ qLo) :
      listPrevIdx? ((List.range (min qHi ((k - 1) / Ac + 1))).flatMap B) Q k = none :=
    listPrevIdx?_flatMap_range B _ Q k [] fun q hq _ => outside q (by omega) (.inl (by omega))
  by_cases hqEmpty : qHi ≤ qLo
  · rw [ite_eq_left hqEmpty]
    exact empty (by omega)
  rw [ite_eq_right hqEmpty]
  set qMax := min (qHi - 1) ((k - 1) / Ac)
  by_cases hqSmall : qMax < qLo
  · rw [ite_eq_left hqSmall]
    exact empty (by omega)
  rw [ite_eq_right hqSmall]
  set lim := min Ac (k - qMax * Ac)
  have hqMaxMul : qMax * Ac < k := by
    have := (Nat.le_div_iff_mul_le hAc).1 (show qMax ≤ (k - 1) / Ac from Nat.min_le_right ..)
    omega
  rw [show min qHi ((k - 1) / Ac + 1) = qMax + 1 by
      rw [← Nat.add_min_add_right,
        Nat.sub_add_cancel ((Nat.zero_le qLo).trans_lt (lt_of_not_ge hqEmpty))],
    ← listPrevIdx?_min_length,
    show min ((List.range (qMax + 1)).flatMap B).length k = qMax * Ac + lim by
      simp [List.length_flatMap, hLen, Nat.succ_mul]
      omega]
  exact replicatePrevLoop_sound (qBound := qMax) hLen (fun q hq => outside q (by omega) (.inl hq))
    (fun b q lim' _ hqLe => hsearch b q lim' (by omega)) budget qMax lim (by omega) le_rfl
    (by omega) (Nat.min_le_left _ _)

/-! ### First-order wire-trace predicates -/

/-- One step in a first-order wire-trace predicate pushed across `parallel`, `replicate`, and `comp`
nodes without higher-order closures. -/
inductive PredStep where
  /-- Shift wire index by `off`: `u ↦ off + u`. -/
  | shift (off : ℕ)
  /-- Trace through output `u` of node `c`, optionally requiring the output wire `< limit`. -/
  | out (c : ℕ) (limit : Option ℕ)
  deriving DecidableEq

/-! ### Input wires through code wire maps -/

/-- A shifted wire is an input below `N` satisfying `P` exactly when the wire is an input below
`n` satisfying `P`, for any bound `n ≤ N ≤ n + off`. -/
theorem shiftCodeWire_lt_and {n off N : ℕ} (P : ℕ → Bool) (h₁ : n ≤ N) (h₂ : N ≤ n + off)
    (u : ℕ) :
    (decide (shiftCodeWire n off u < N) && P (shiftCodeWire n off u)) =
      (decide (u < n) && P u) := by
  unfold shiftCodeWire
  split_ifs with hu
  · simp [hu, hu.trans_le h₁]
  · simp [hu, show ¬ u + off < N by omega]

/-- An input wire of the later part of a composition reads an input below `n` satisfying `P`
exactly when it is an output of the earlier part that is such an input. -/
theorem compCodeWire_lt_and {Op : Type*} {n : ℕ} (c : List (Op × List ℕ) × List ℕ)
    (P : ℕ → Bool) (u : ℕ) :
    (decide (compCodeWire n c u < n) && P (compCodeWire n c u)) =
      match c.2[u]? with
      | some w => decide (w < n) && P w
      | none => false := by
  unfold compCodeWire
  by_cases hu : u < c.2.length
  · rw [ite_eq_left hu, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
  · rw [ite_eq_right hu, List.getElem?_eq_none (by omega)]
    simp [show ¬ n + c.1.length + (u - c.2.length) < n by omega]

/-- In copy `q < m` of a replicated code, a wire reads an input below `m * n` satisfying `P`
exactly when it is an input `u < n` of the copy and `P (q * n + u)` holds. -/
theorem replicateWire_lt_and {n s m q : ℕ} (P : ℕ → Bool) (hq : q < m) (u : ℕ) :
    (decide (replicateWire n s m q u < m * n) && P (replicateWire n s m q u)) =
      (decide (u < n) && P (q * n + u)) := by
  unfold replicateWire
  split_ifs with hu
  · have : q * n + u < m * n := by nlinarith
    simp [hu, this]
  · simp [hu, show ¬ m * n + q * s + (u - n) < m * n by omega]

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

/-- If the input wires of node `c` below `n` that satisfy a predicate lie in `[lo, hi)`, the outputs
of `c` traced to such wires lie in `Dag.childSupportImage`. -/
theorem childSupportImage_evalPred {D : Dag WireExpr SubstExpr F} (hD : D.ChildrenEarlier)
    {K : DagCache} (hK : K.Valid D) {outFuel c n lo hi : ℕ} (hc : c < outFuel)
    (hn : n ≤ D.inputs c) {steps : List PredStep} {target : ℕ}
    (hsup : ∀ u < n, D.evalPred K outFuel steps target u = true → lo ≤ u ∧ u < hi) (o : ℕ)
    (hP : D.evalPred K outFuel (.out c (some n) :: steps) target o = true) :
    (D.childSupportImage K c lo hi).1 ≤ o ∧ o < (D.childSupportImage K c lo hi).2 := by
  rw [evalPred_out_some, outDesc_eq hD hK outFuel c hc] at hP
  rcases hco : (D.code c).2[o]? with _ | w
  · simp [hco] at hP
  rw [hco] at hP
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
  have hw := hsup w hP.1 hP.2
  exact childSupportImage_spec hD hK hco (hP.1.trans_le hn) hw.1 hw.2

/-- A node whose outputs are all gates has no output below its input count, so an output step
through it with such a limit fails. -/
theorem evalPred_out_of_allGates [DagCodeFamilyGates F] {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hA : D.GateOutputArities) {K : DagCache} (hK : K.Valid D)
    {outFuel c n : ℕ} (hc : c < outFuel) (hAG : D.allGates.getD c false = true)
    (hn : n ≤ D.inputs c) (steps : List PredStep) (target u : ℕ) :
    D.evalPred K outFuel (.out c (some n) :: steps) target u = false := by
  rw [evalPred_out_some, outDesc_eq hD hK outFuel c hc]
  rcases hcu : (D.code c).2[u]? with _ | w
  · rfl
  · have hge := allGates_spec hD hA c hAG w (List.mem_of_getElem? hcu)
    simp [not_lt_of_ge (hn.trans hge)]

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
      replicatePrevSearch n m (K.arity c) lo hi
        (fun b q lo' hi' lim' =>
          D.argPrevPredDesc K AG outFuel fuel b c (.shift (q * n) :: steps) target lo' hi' lim')
        budget k
    | some (.pi ..) | some (.balanced ..) | some (.propagate ..) => .unknown

/-- Soundness of `Dag.argPrevPredDesc` for every fuel: on a `Dag` whose children precede their
parents and whose arities agree, with a valid cache, the `Dag.allGates` table and `i ≤ outFuel`,
if `[lo, hi)` contains every input wire of node `i` satisfying the predicate, every `hit` and
`miss` matches `listPrevIdx?` over `argWires (D.code i)` for input wires satisfying `evalPred`. -/
theorem argPrevPredDesc_sound [DagCodeFamilyGates F] {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hA : D.GateOutputArities)
    {K : DagCache} (hK : K.Valid D) (outFuel : ℕ) :
    ∀ fuel budget i, i ≤ outFuel →
      ∀ (steps : List PredStep) (target lo hi k : ℕ),
      (∀ u < D.inputs i, D.evalPred K outFuel steps target u = true → lo ≤ u ∧ u < hi) →
      (D.argPrevPredDesc K D.allGates outFuel fuel budget i steps target lo hi k).Sound
        (listPrevIdx? (argWires (D.code i))
          (fun u => decide (u < D.inputs i) && D.evalPred K outFuel steps target u) k)
  | 0, _, _, _, _, _, _, _, _, _ => trivial
  | fuel + 1, budget, i, hfo, steps, target, lo, hiB, k, hsup => by
    have ih (b j) (hj : j < i) := argPrevPredDesc_sound hD hA hK outFuel fuel b j (by omega)
    unfold argPrevPredDesc
    by_cases htriv : k = 0 ∨ hiB ≤ lo
    · rw [ite_eq_left htriv]
      rcases htriv with rfl | hle
      · exact listPrevIdx?_zero _ _
      · exact listPrevIdx?_eq_none_of_support hsup hle k
    rw [ite_eq_right htriv]
    rcases hx : D.nodes[i]? with _ | x
    · rw [D.code_of_getElem?_eq_none hx]
      exact listPrevIdx?_eq_none_of_forall fun _ h => by simp at h
    have hlt : ∀ j ∈ x.children, j < i := fun j hj => hD.lt hx hj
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
      obtain ⟨hcn, hdn⟩ := hA.append i n c d hx
      dsimp +instances only [DagNode.inputs] at hsup ⊢
      simp only [DagNode.eval, argWires_appendCode]
      have hDmap := mapInputs d n (shiftCodeWire n (D.code c).1.length) steps fun u => by
        rw [shiftCodeWire_lt_and _ le_rfl (Nat.le_add_right ..), hdn]
      refine PrevResult.sound_pred_append (hK.arity_eq c).symm id
        (fun h h' => (h'.not_ge h).elim) (fun _ => sameInputs hc hcn budget k)
        (by
          rw [hDmap, hdn]
          exact sameInputs (hlt d (by simp [DagNode.children])) hdn budget _)
        (fun h => by rw [h, listPrevIdx?_zero]) (fun b => sameInputs hc hcn b _)
    | parallel n p a b =>
      have ha := hlt a (by simp [DagNode.children])
      have hb := hlt b (by simp [DagNode.children])
      obtain ⟨han, hbp⟩ := hA.parallel i n p a b hx
      have hAa := hK.arity_eq a
      dsimp +instances only [DagNode.inputs] at hsup ⊢
      simp only [DagNode.eval, argWires_parallelCode]
      have hAmap := mapInputs a (n + p) (shiftCodeWire n p) steps fun u => by
        rw [shiftCodeWire_lt_and _ (Nat.le_add_right ..) le_rfl, han]
      have hBmap := mapInputs b (n + p)
          (shiftCodeWire (n + p) (D.code a).1.length ∘ shiftCodeWire 0 n)
          (.shift n :: steps) fun u => by
        rw [Function.comp_apply, shiftCodeWire_lt_and _ le_rfl (Nat.le_add_right ..), hbp,
          evalPred_shift]
        simp [shiftCodeWire, Nat.add_comm u n]
      have hsupA : ∀ u < D.inputs a,
          D.evalPred K outFuel steps target u = true → lo ≤ u ∧ u < min hiB n := fun u hu hP => by
        have := hsup u (by omega) hP
        omega
      have hsupB : ∀ u < D.inputs b, D.evalPred K outFuel (.shift n :: steps) target u = true →
          lo - n ≤ u ∧ u < hiB - n := fun u hu hP => by
        have := hsup (n + u) (by omega) hP
        omega
      refine PrevResult.sound_pred_append ((List.length_map _).trans hAa.symm) Or.inl
        (fun h hk => by
          rw [hBmap]
          exact listPrevIdx?_eq_none_of_support hsupB (by omega) _)
        (fun _ => by
          rw [hAmap, ← listPrevIdx?_min_length, ← hAa, min_comm (K.arity a)]
          exact ih budget a ha steps target lo (min hiB n) _ hsupA)
        (by
          rw [hBmap]
          exact ih budget b hb (.shift n :: steps) target (lo - n) (hiB - n) _ hsupB)
        (fun _ => (hAmap _).trans (listPrevIdx?_eq_none_of_support hsupA (by omega) _))
        (fun b' => (hAmap _).symm ▸ ih b' a ha steps target lo (min hiB n) _ hsupA)
    | comp n d c =>
      have hc := hlt c (by simp [DagNode.children])
      obtain ⟨hcn, hdn⟩ := hA.comp i n d c hx
      have hAc := hK.arity_eq c
      dsimp +instances only [DagNode.inputs] at hsup ⊢
      simp only [DagNode.eval, argWires_compCode]
      have hDmap := mapInputs d n (compCodeWire n (D.code c)) (.out c (some n) :: steps)
        fun u => (compCodeWire_lt_and _ _ u).trans <| by
          rw [hdn, evalPred_out_some, outDesc_eq hD hK outFuel c (by omega)]
          rcases hu : (D.code c).2[u]? with _ | w
          · simp
          · simp [(List.getElem?_eq_some_iff.mp hu).1]
      refine PrevResult.sound_pred_append hAc.symm Or.inl ?_
        (fun _ => by
          rw [← listPrevIdx?_min_length, ← hAc, min_comm]
          exact sameInputs hc hcn budget _)
        ?_ (fun h => by rw [h, listPrevIdx?_zero]) (fun b => sameInputs hc hcn b _)
      · -- An all-gates earlier part has no output below `n`, so the later part reads no input.
        intro h hk
        rw [hDmap]
        refine listPrevIdx?_eq_none_of_forall fun u _ => ?_
        rw [evalPred_out_of_allGates hD hA hK (by omega) (h.resolve_left hk.not_ge) hcn.ge,
          Bool.and_false]
      · rw [hDmap]
        exact ih budget d (hlt d (by simp [DagNode.children])) (.out c (some n) :: steps) target
          _ _ _ fun o _ => childSupportImage_evalPred hD hK (by omega) hcn.ge hsup o
    | replicate n m c =>
      have hcn : D.inputs c = n := hA.replicate i n m c hx
      dsimp +instances only [DagNode.inputs] at hsup ⊢
      simp only [DagNode.eval, argWires_replicateCode]
      refine replicatePrevSearch_sound (fun q => by simp [hK.arity_eq c]) ?_
        (fun b q lim hqm _ _ => ?_) budget (by omega)
      · intro q hqm x hx hQ
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
        have hQ' := (replicateWire_lt_and (D.evalPred K outFuel steps target) hqm u).symm.trans hQ
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ'
        have := hsup _ (by nlinarith) hQ'.2
        have := Nat.add_one_mul q n
        omega
      · rw [mapInputs c (m * n) (replicateWire n (D.code c).1.length m q) (.shift (q * n) :: steps)
          fun u => by rw [replicateWire_lt_and _ hqm, hcn, evalPred_shift]]
        refine ih b c (hlt c (by simp [DagNode.children])) (.shift (q * n) :: steps) target
          _ _ lim fun u hu hP => ?_
        rw [hcn] at hu
        rw [evalPred_shift] at hP
        have hw := hsup _ (by nlinarith) hP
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
