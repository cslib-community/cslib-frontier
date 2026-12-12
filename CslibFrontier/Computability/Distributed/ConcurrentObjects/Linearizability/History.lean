/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Concurrent invocation/response histories and structural properties

Core event, history, subhistory-projection, sequentiality, well-formedness, completion, and
response-extension definitions for concurrent shared objects ([HerlihyWing1990], §§2.1–2.2,
pp. 467–469).

## Main definitions

* `Cslib.Distributed.ConcurrentObjects.Event`,
  `Cslib.Distributed.ConcurrentObjects.History`,
  `Cslib.Distributed.ConcurrentObjects.OpCall`,
  `Cslib.Distributed.ConcurrentObjects.OpId`: invocation and response events, finite execution
  histories, completed call records, and per-process operation identifiers.
* `Cslib.Distributed.ConcurrentObjects.History.procSubhistory`,
  `Cslib.Distributed.ConcurrentObjects.History.objSubhistory`: process (`H | p`) and object
  (`H | x`) subhistory projections ([HerlihyWing1990], §2.1, p. 467).
* `Cslib.Distributed.ConcurrentObjects.History.IsSequential`,
  `Cslib.Distributed.ConcurrentObjects.History.WellFormed`,
  `Cslib.Distributed.ConcurrentObjects.History.Equivalent`,
  `Cslib.Distributed.ConcurrentObjects.History.complete`,
  `Cslib.Distributed.ConcurrentObjects.History.IsRespList`,
  `Cslib.Distributed.ConcurrentObjects.History.IsExtension`: sequentiality, per-process
  well-formedness, process-subhistory equivalence, maximal completed subhistory `complete(H)`, and
  response-append completion extensions ([HerlihyWing1990], §§2.1–2.2, pp. 467–469).

## References

* [M. P. Herlihy, J. M. Wing, *Linearizability: A Correctness Condition for Concurrent
  Objects*][HerlihyWing1990]
-/

public section

namespace Cslib.Distributed.ConcurrentObjects

/-! ### Events, histories, and subhistory projections -/

/-- A single invocation or response event in a concurrent object history ([HerlihyWing1990], §2.1,
p. 467), parameterized by process type `P`, object index type `Obj`, and per-object operation and
response families `Op` and `Resp`. -/
inductive Event (P : Type*) {Obj : Type*} (Op Resp : Obj → Type*) where
  /-- Process `proc` invokes `op` on object `obj` (`⟨obj op proc⟩`). -/
  | inv (proc : P) (obj : Obj) (op : Op obj)
  /-- Process `proc` receives `res` from object `obj` (`⟨obj res proc⟩`). -/
  | resp (proc : P) (obj : Obj) (res : Resp obj)

namespace Event

variable {P Obj : Type*} {Op Resp : Obj → Type*}

/-- Process associated with an event. -/
@[expose]
def proc : Event P Op Resp → P
  | .inv p _ _ => p
  | .resp p _ _ => p

/-- Object associated with an event. -/
@[expose]
def obj : Event P Op Resp → Obj
  | .inv _ x _ => x
  | .resp _ x _ => x

/-- Whether an event is a response event. -/
@[expose]
def isResp : Event P Op Resp → Bool
  | .inv _ _ _ => false
  | .resp _ _ _ => true

@[simp]
theorem proc_inv (p : P) (x : Obj) (op : Op x) : (Event.inv p x op : Event P Op Resp).proc = p :=
  rfl

@[simp]
theorem proc_resp (p : P) (x : Obj) (res : Resp x) :
    (Event.resp p x res : Event P Op Resp).proc = p :=
  rfl

@[simp]
theorem obj_inv (p : P) (x : Obj) (op : Op x) : (Event.inv p x op : Event P Op Resp).obj = x :=
  rfl

@[simp]
theorem obj_resp (p : P) (x : Obj) (res : Resp x) :
    (Event.resp p x res : Event P Op Resp).obj = x :=
  rfl

@[simp]
theorem isResp_inv (p : P) (x : Obj) (op : Op x) :
    (Event.inv p x op : Event P Op Resp).isResp = false :=
  rfl

@[simp]
theorem isResp_resp (p : P) (x : Obj) (res : Resp x) :
    (Event.resp p x res : Event P Op Resp).isResp = true :=
  rfl

instance instDecidableEq [DecidableEq P] [DecidableEq Obj]
    [∀ x, DecidableEq (Op x)] [∀ x, DecidableEq (Resp x)] :
    DecidableEq (Event P Op Resp) := fun a b =>
  match a, b with
  | .inv p₁ x₁ op₁, .inv p₂ x₂ op₂ =>
    if hp : p₁ = p₂ then
      if hx : x₁ = x₂ then by
        subst hp hx
        exact if hop : op₁ = op₂ then isTrue (congrArg _ hop)
          else isFalse fun h => hop (by injection h)
      else isFalse fun h => hx (by injection h)
    else isFalse fun h => hp (by injection h)
  | .resp p₁ x₁ res₁, .resp p₂ x₂ res₂ =>
    if hp : p₁ = p₂ then
      if hx : x₁ = x₂ then by
        subst hp hx
        exact if hres : res₁ = res₂ then isTrue (congrArg _ hres)
          else isFalse fun h => hres (by injection h)
      else isFalse fun h => hx (by injection h)
    else isFalse fun h => hp (by injection h)
  | .inv _ _ _, .resp _ _ _ => isFalse fun h => nomatch h
  | .resp _ _ _, .inv _ _ _ => isFalse fun h => nomatch h

end Event

/-- A history is a finite sequence of invocation and response events ([HerlihyWing1990], §2.1,
p. 467). -/
abbrev History (P : Type*) {Obj : Type*} (Op Resp : Obj → Type*) : Type _ :=
  List (Event P Op Resp)

/-- Completed operation call `(proc, obj, op, res)` pairing an invocation with its matching
response. -/
structure OpCall (P : Type*) {Obj : Type*} (Op Resp : Obj → Type*) where
  /-- Invoking process. -/
  proc : P
  /-- Target object. -/
  obj : Obj
  /-- Invoked operation. -/
  op : Op obj
  /-- Returned response. -/
  res : Resp obj

namespace OpCall

variable {P Obj : Type*} {Op Resp : Obj → Type*}

/-- Expand a completed `OpCall` into its adjacent `[inv, resp]` event pair. -/
@[expose]
def toEvents (c : OpCall P Op Resp) : History P Op Resp :=
  [.inv c.proc c.obj c.op, .resp c.proc c.obj c.res]

end OpCall

/-- Per-process operation identifier `(proc, idx)` naming the `idx`-th operation invoked by process
`proc` in a history. -/
@[ext]
structure OpId (P : Type*) where
  /-- Process that invoked this operation. -/
  proc : P
  /-- Zero-based index among operations invoked by `proc`. -/
  idx : ℕ
  deriving @[expose] DecidableEq

namespace History

variable {P Obj : Type*} {Op Resp : Obj → Type*}

/-- Process subhistory `H | p` ([HerlihyWing1990], §2.1, p. 467): the subsequence of all events in
`H` whose process is `p`. -/
@[expose]
def procSubhistory [DecidableEq P] (H : History P Op Resp) (p : P) : History P Op Resp :=
  H.filter fun e => decide (e.proc = p)

/-- Object subhistory `H | x` ([HerlihyWing1990], §2.1, p. 467): the subsequence of all events in
`H` whose object is `x`. -/
@[expose]
def objSubhistory [DecidableEq Obj] (H : History P Op Resp) (x : Obj) : History P Op Resp :=
  H.filter fun e => decide (e.obj = x)

@[simp]
theorem procSubhistory_nil [DecidableEq P] (p : P) :
    procSubhistory ([] : History P Op Resp) p = [] :=
  rfl

@[simp]
theorem procSubhistory_cons [DecidableEq P] (e : Event P Op Resp) (H : History P Op Resp) (p : P) :
    procSubhistory (e :: H) p =
      if e.proc = p then e :: procSubhistory H p else procSubhistory H p := by
  simp only [procSubhistory, List.filter]
  by_cases h : e.proc = p <;> simp only [h, decide_true, decide_false, ↓reduceIte]

@[simp]
theorem procSubhistory_append [DecidableEq P] (H₁ H₂ : History P Op Resp) (p : P) :
    procSubhistory (H₁ ++ H₂) p = procSubhistory H₁ p ++ procSubhistory H₂ p := by
  simp only [procSubhistory, List.filter_append]

@[simp]
theorem objSubhistory_nil [DecidableEq Obj] (x : Obj) :
    objSubhistory ([] : History P Op Resp) x = [] :=
  rfl

@[simp]
theorem objSubhistory_cons [DecidableEq Obj] (e : Event P Op Resp) (H : History P Op Resp)
    (x : Obj) :
    objSubhistory (e :: H) x =
      if e.obj = x then e :: objSubhistory H x else objSubhistory H x := by
  simp only [objSubhistory, List.filter]
  by_cases h : e.obj = x <;> simp only [h, decide_true, decide_false, ↓reduceIte]

@[simp]
theorem objSubhistory_append [DecidableEq Obj] (H₁ H₂ : History P Op Resp) (x : Obj) :
    objSubhistory (H₁ ++ H₂) x = objSubhistory H₁ x ++ objSubhistory H₂ x := by
  simp only [objSubhistory, List.filter_append]

/-- Process and object subhistory projections commute. -/
theorem procSubhistory_objSubhistory_comm [DecidableEq P] [DecidableEq Obj]
    (H : History P Op Resp) (p : P) (x : Obj) :
    procSubhistory (objSubhistory H x) p = objSubhistory (procSubhistory H p) x := by
  simp only [procSubhistory, objSubhistory, List.filter_filter]
  exact congrArg (List.filter · H) (funext fun _ => Bool.and_comm _ _)

/-- Object subhistory projection is idempotent. -/
theorem objSubhistory_idem [DecidableEq Obj] (H : History P Op Resp) (x : Obj) :
    objSubhistory (objSubhistory H x) x = objSubhistory H x := by
  simp only [objSubhistory, List.filter_filter, Bool.and_self]

/-- Projecting onto two distinct objects yields the empty history. -/
theorem objSubhistory_of_ne [DecidableEq Obj] (H : History P Op Resp) {x y : Obj} (hne : x ≠ y) :
    objSubhistory (objSubhistory H x) y = [] := by
  simp only [objSubhistory, List.filter_filter, List.filter_eq_nil_iff, Bool.and_eq_true,
    decide_eq_true_eq]
  rintro _ _ ⟨rfl, rfl⟩
  exact hne rfl

/-- If every event of `H` targets `x`, then `H | x = H`. -/
theorem objSubhistory_eq_self_of_forall_obj [DecidableEq Obj] {H : History P Op Resp} {x : Obj}
    (h : ∀ e ∈ H, e.obj = x) : objSubhistory H x = H :=
  List.filter_eq_self.mpr fun e hm => decide_eq_true (h e hm)

/-- If no event of `H` targets `x`, then `H | x = []`. -/
theorem objSubhistory_eq_nil_of_forall_ne [DecidableEq Obj] {H : History P Op Resp} {x : Obj}
    (h : ∀ e ∈ H, e.obj ≠ x) : objSubhistory H x = [] :=
  List.filter_eq_nil_iff.mpr fun e hm hd => h e hm (of_decide_eq_true hd)

/-- Two histories are *equivalent* if they have identical process subhistories for every process `p`
([HerlihyWing1990], §2.1, p. 467). -/
@[expose]
def Equivalent [DecidableEq P] (H₁ H₂ : History P Op Resp) : Prop :=
  ∀ p, procSubhistory H₁ p = procSubhistory H₂ p

/-- Reflexivity of `History.Equivalent`. -/
theorem Equivalent.refl [DecidableEq P] (H : History P Op Resp) : Equivalent H H :=
  fun _ => rfl

/-- Symmetry of `History.Equivalent`. -/
theorem Equivalent.symm [DecidableEq P] {H₁ H₂ : History P Op Resp} (h : Equivalent H₁ H₂) :
    Equivalent H₂ H₁ :=
  fun p => (h p).symm

/-- Transitivity of `History.Equivalent`. -/
theorem Equivalent.trans [DecidableEq P] {H₁ H₂ H₃ : History P Op Resp}
    (h₁₂ : Equivalent H₁ H₂) (h₂₃ : Equivalent H₂ H₃) : Equivalent H₁ H₃ :=
  fun p => (h₁₂ p).trans (h₂₃ p)

/-- Equivalent histories have equivalent object subhistories on every object `x`. -/
theorem Equivalent.objSubhistory [DecidableEq P] [DecidableEq Obj] {H₁ H₂ : History P Op Resp}
    (h : Equivalent H₁ H₂) (x : Obj) :
    Equivalent (objSubhistory H₁ x) (objSubhistory H₂ x) := by
  intro p
  rw [procSubhistory_objSubhistory_comm, procSubhistory_objSubhistory_comm, h p]

/-- Sequential history ([HerlihyWing1990], §2.1, p. 467): starts with an invocation (when nonempty),
alternates invocations with immediately matching responses (`proc` and `obj` agree), and optionally
ends with a single pending invocation. -/
@[expose]
def IsSequential : History P Op Resp → Prop
  | [] => True
  | [.inv _ _ _] => True
  | .inv p₁ x₁ _ :: .resp p₂ x₂ _ :: rest => p₁ = p₂ ∧ x₁ = x₂ ∧ IsSequential rest
  | _ => False

instance instDecidableIsSequential [DecidableEq P] [DecidableEq Obj] :
    ∀ H : History P Op Resp, Decidable (IsSequential H)
  | [] => isTrue trivial
  | [.inv _ _ _] => isTrue trivial
  | [.resp _ _ _] => isFalse id
  | .inv p₁ x₁ _ :: .resp p₂ x₂ _ :: rest =>
    have := instDecidableIsSequential rest
    inferInstanceAs (Decidable (p₁ = p₂ ∧ x₁ = x₂ ∧ IsSequential rest))
  | .inv _ _ _ :: .inv _ _ _ :: _ => isFalse id
  | .resp _ _ _ :: _ :: _ => isFalse id

/-- Prefix closure of `IsSequential` under `++`. -/
theorem isSequential_append_left :
    ∀ {L₁ L₂ : History P Op Resp}, IsSequential (L₁ ++ L₂) → IsSequential L₁
  | [], _, _ | [.inv _ _ _], _, _ => trivial
  | [.resp _ _ _], [], h | [.resp _ _ _], _ :: _, h
  | .resp _ _ _ :: _ :: _, _, h | .inv _ _ _ :: .inv _ _ _ :: _, _, h => False.elim h
  | .inv _ _ _ :: .resp _ _ _ :: _, _, h => ⟨h.1, h.2.1, isSequential_append_left h.2.2⟩

/-- A history is *well-formed* if every process subhistory `H | p` is sequential
([HerlihyWing1990], §2.1, p. 467). -/
@[expose]
def WellFormed [DecidableEq P] (H : History P Op Resp) : Prop :=
  ∀ p, IsSequential (procSubhistory H p)

/-- The empty history is well-formed. -/
theorem wellFormed_nil [DecidableEq P] : WellFormed ([] : History P Op Resp) :=
  fun _ => trivial

/-- Prefix closure of `WellFormed` under `++`. -/
theorem WellFormed.of_append_left [DecidableEq P] {H₁ H₂ : History P Op Resp}
    (hwf : WellFormed (H₁ ++ H₂)) : WellFormed H₁ :=
  fun p => isSequential_append_left (procSubhistory_append H₁ H₂ p ▸ hwf p)

/-- Restricting a sequential history to a single object preserves sequentiality. -/
theorem isSequential_objSubhistory [DecidableEq Obj] {H : History P Op Resp}
    (hseq : IsSequential H) (x : Obj) : IsSequential (objSubhistory H x) := by
  match H with
  | [] => trivial
  | [.inv p y op] =>
    simp only [objSubhistory_cons, objSubhistory_nil, Event.obj_inv]
    by_cases h : y = x <;> simp only [h, ↓reduceIte] <;> trivial
  | [.resp _ _ _] | .inv _ _ _ :: .inv _ _ _ :: _ | .resp _ _ _ :: _ :: _ => exact False.elim hseq
  | .inv p₁ x₁ op :: .resp p₂ x₂ res :: rest =>
    obtain ⟨rfl, rfl, hrest⟩ := hseq
    simp only [objSubhistory_cons, Event.obj_inv, Event.obj_resp]
    by_cases hxx : x₁ = x
    · simp only [hxx, ↓reduceIte]
      exact ⟨rfl, rfl, isSequential_objSubhistory hrest x⟩
    · simp only [hxx, ↓reduceIte]
      exact isSequential_objSubhistory hrest x

/-- Restricting a well-formed history to a single object preserves well-formedness. -/
theorem WellFormed.objSubhistory [DecidableEq P] [DecidableEq Obj] {H : History P Op Resp}
    (hwf : WellFormed H) (x : Obj) : WellFormed (objSubhistory H x) := by
  intro p
  rw [procSubhistory_objSubhistory_comm]
  exact isSequential_objSubhistory (hwf p) x

/-- Expanding a list of completed `OpCall`s produces a sequential history. -/
theorem isSequential_flatMap_toEvents (calls : List (OpCall P Op Resp)) :
    IsSequential (calls.flatMap OpCall.toEvents) := by
  induction calls with
  | nil => trivial
  | cons _ _ ih => exact ⟨rfl, rfl, ih⟩

/-- Completed `OpCall`s followed by a single pending invocation form a sequential history. -/
theorem isSequential_flatMap_toEvents_append_inv (cs : List (OpCall P Op Resp)) (p : P) (x : Obj)
    (op : Op x) : IsSequential (cs.flatMap OpCall.toEvents ++ [.inv p x op]) := by
  induction cs with
  | nil => trivial
  | cons _ _ ih => exact ⟨rfl, rfl, ih⟩

/-- Expanding `calls` into `[inv, resp]` pairs doubles the list length. -/
theorem length_flatMap_toEvents (calls : List (OpCall P Op Resp)) :
    (calls.flatMap OpCall.toEvents).length = 2 * calls.length := by
  induction calls with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append,
      List.length_cons, ih]
    omega

/-- Filtering `calls.flatMap OpCall.toEvents` by an event predicate agreeing with `pred` on both
invocations and responses commutes with `List.flatMap OpCall.toEvents`. -/
theorem filter_flatMap_toEvents (pred : OpCall P Op Resp → Bool)
    (evPred : Event P Op Resp → Bool)
    (hinv : ∀ c : OpCall P Op Resp, evPred (.inv c.proc c.obj c.op) = pred c)
    (hresp : ∀ c : OpCall P Op Resp, evPred (.resp c.proc c.obj c.res) = pred c)
    (calls : List (OpCall P Op Resp)) :
    (calls.flatMap OpCall.toEvents).filter evPred =
      (calls.filter pred).flatMap OpCall.toEvents := by
  induction calls with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append,
      List.filter, hinv c, hresp c]
    cases pred c <;>
      simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append, ih]

/-- Process subhistory commutes with `List.flatMap OpCall.toEvents`. -/
theorem procSubhistory_flatMap_toEvents [DecidableEq P] (calls : List (OpCall P Op Resp)) (p : P) :
    procSubhistory (calls.flatMap OpCall.toEvents) p =
      (calls.filter fun c => decide (c.proc = p)).flatMap OpCall.toEvents :=
  filter_flatMap_toEvents _ _ (fun _ => rfl) (fun _ => rfl) calls

/-- Object subhistory commutes with `List.flatMap OpCall.toEvents`. -/
theorem objSubhistory_flatMap_toEvents [DecidableEq Obj] (calls : List (OpCall P Op Resp))
    (x : Obj) :
    objSubhistory (calls.flatMap OpCall.toEvents) x =
      (calls.filter fun c => decide (c.obj = x)).flatMap OpCall.toEvents :=
  filter_flatMap_toEvents _ _ (fun _ => rfl) (fun _ => rfl) calls

/-- Expanding any list of completed `OpCall`s yields a well-formed history. -/
theorem wellFormed_flatMap_toEvents [DecidableEq P] (calls : List (OpCall P Op Resp)) :
    WellFormed (calls.flatMap OpCall.toEvents) := by
  intro p
  rw [procSubhistory_flatMap_toEvents]
  exact isSequential_flatMap_toEvents _

/-- Every sequential history decomposes into completed `OpCall`s optionally followed by one
trailing pending invocation. -/
theorem isSequential_decomp {S : History P Op Resp} (hseq : IsSequential S) :
    (∃ calls : List (OpCall P Op Resp), S = calls.flatMap OpCall.toEvents) ∨
      ∃ (calls : List (OpCall P Op Resp)) (p : P) (x : Obj) (op : Op x),
        S = calls.flatMap OpCall.toEvents ++ [.inv p x op] := by
  match S with
  | [] => exact Or.inl ⟨[], rfl⟩
  | [.inv p x op] => exact Or.inr ⟨[], p, x, op, rfl⟩
  | [.resp _ _ _] | .inv _ _ _ :: .inv _ _ _ :: _ | .resp _ _ _ :: _ :: _ => exact False.elim hseq
  | .inv p₁ x₁ op :: .resp p₂ x₂ res :: rest =>
    obtain ⟨rfl, rfl, hrest⟩ := hseq
    rcases isSequential_decomp hrest with ⟨cs, rfl⟩ | ⟨cs, p, x, op', rfl⟩
    · exact Or.inl ⟨⟨p₁, x₁, op, res⟩ :: cs, rfl⟩
    · exact Or.inr ⟨⟨p₁, x₁, op, res⟩ :: cs, p, x, op', rfl⟩

/-- Every even-length sequential history is the expansion of a list of completed `OpCall`s. -/
theorem exists_calls_of_isSequential_even {S : History P Op Resp}
    (hseq : IsSequential S) (heven : S.length % 2 = 0) :
    ∃ calls : List (OpCall P Op Resp), S = calls.flatMap OpCall.toEvents := by
  rcases isSequential_decomp hseq with ⟨cs, rfl⟩ | ⟨cs, p, x, op, rfl⟩
  · exact ⟨cs, rfl⟩
  · simp only [List.length_append, length_flatMap_toEvents, List.length_singleton] at heven
    omega

/-- Appending a matched `[inv, resp]` pair to an even-length sequential history preserves
sequentiality. -/
theorem isSequential_append_pair {S : History P Op Resp} (hseq : IsSequential S)
    (heven : S.length % 2 = 0) (p : P) (x : Obj) (op : Op x) (res : Resp x) :
    IsSequential (S ++ [.inv p x op, .resp p x res]) := by
  obtain ⟨cs, rfl⟩ := exists_calls_of_isSequential_even hseq heven
  have h := isSequential_flatMap_toEvents (cs ++ [⟨p, x, op, res⟩])
  simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    OpCall.toEvents] using h

/-- Maximal completed subhistory `complete(H)` ([HerlihyWing1990], §2.1, p. 467): drops pending
invocations (those with no subsequent event of the same process) while retaining all matched
invocations and responses. -/
@[expose]
def complete [DecidableEq P] : History P Op Resp → History P Op Resp
  | [] => []
  | .inv p x op :: rest =>
    if rest.any fun e => decide (e.proc = p) then .inv p x op :: complete rest
    else complete rest
  | .resp p x res :: rest => .resp p x res :: complete rest

@[simp]
theorem complete_nil [DecidableEq P] : complete ([] : History P Op Resp) = [] :=
  rfl

/-- Process subhistory commutes with `History.complete`. -/
theorem procSubhistory_complete [DecidableEq P] (H : History P Op Resp) (p : P) :
    procSubhistory (complete H) p = complete (procSubhistory H p) := by
  induction H with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | inv q x op =>
      have hany : ((procSubhistory rest q).any fun e' => decide (e'.proc = q)) =
          rest.any fun e' => decide (e'.proc = q) := by
        simp only [procSubhistory, List.any_filter, Bool.and_self]
      by_cases hqp : q = p
      · subst hqp
        simp only [complete, procSubhistory_cons, Event.proc_inv, ↓reduceIte, hany]
        cases rest.any fun e' => decide (e'.proc = q) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, procSubhistory_cons, Event.proc_inv, ih]
      · simp only [complete, procSubhistory_cons, Event.proc_inv, hqp, ↓reduceIte]
        cases rest.any fun e' => decide (e'.proc = q) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, procSubhistory_cons, Event.proc_inv, hqp, ih]
    | resp q x res =>
      simp only [complete, procSubhistory_cons, Event.proc_resp]
      by_cases hqp : q = p <;> simp only [hqp, ↓reduceIte, complete, ih]

/-- Completing a sequential history yields an even-length sequential history. -/
theorem complete_isSequential [DecidableEq P] {H : History P Op Resp} (hseq : IsSequential H) :
    IsSequential (complete H) ∧ (complete H).length % 2 = 0 := by
  match H with
  | [] => exact ⟨trivial, rfl⟩
  | [.inv p x op] =>
    simp only [complete, List.any_nil, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, rfl⟩
  | [.resp _ _ _] | .inv _ _ _ :: .inv _ _ _ :: _ | .resp _ _ _ :: _ :: _ => exact False.elim hseq
  | .inv p₁ x₁ op :: .resp p₂ x₂ res :: rest =>
    obtain ⟨rfl, rfl, hrest⟩ := hseq
    simp only [complete, List.any_cons, Event.proc_resp, decide_true, Bool.true_or, ↓reduceIte,
      List.length_cons]
    obtain ⟨hseq', hev'⟩ := complete_isSequential hrest
    exact ⟨⟨rfl, rfl, hseq'⟩, by omega⟩

/-- An even-length sequential history has no pending invocations, so `complete H = H`. -/
theorem complete_eq_self_of_isSequential_even [DecidableEq P] {H : History P Op Resp}
    (hseq : IsSequential H) (heven : H.length % 2 = 0) : complete H = H := by
  match H with
  | [] => rfl
  | [.inv _ _ _] =>
    simp only [List.length_singleton] at heven
    omega
  | [.resp _ _ _] | .inv _ _ _ :: .inv _ _ _ :: _ | .resp _ _ _ :: _ :: _ => exact False.elim hseq
  | .inv p₁ x₁ op :: .resp p₂ x₂ res :: rest =>
    obtain ⟨rfl, rfl, hrest⟩ := hseq
    simp only [List.length_cons] at heven
    simp only [complete, List.any_cons, Event.proc_resp, decide_true, Bool.true_or, ↓reduceIte]
    exact congrArg (fun t => .inv p₁ x₁ op :: .resp p₁ x₁ res :: t)
      (complete_eq_self_of_isSequential_even hrest (by omega))

/-- Completing a well-formed history preserves well-formedness. -/
theorem complete_wellFormed [DecidableEq P] {H : History P Op Resp} (hwf : WellFormed H) :
    WellFormed (complete H) := by
  intro p
  rw [procSubhistory_complete]
  exact (complete_isSequential (hwf p)).1

private theorem isSequential_inv_suffix_resp {L₁ L₂ : History P Op Resp} {p : P} {x : Obj}
    {op : Op x} (hseq : IsSequential (L₁ ++ .inv p x op :: L₂)) (hne : L₂ ≠ []) :
    ∃ (res : Resp x) (L₂' : History P Op Resp), L₂ = .resp p x res :: L₂' := by
  match L₁ with
  | [] =>
    match L₂ with
    | [] => exact absurd rfl hne
    | .inv _ _ _ :: _ => exact False.elim hseq
    | .resp p₂ x₂ res :: L₂' =>
      obtain ⟨rfl, rfl, _⟩ := hseq
      exact ⟨res, L₂', rfl⟩
  | [.resp _ _ _] | [.inv _ _ _] | .inv _ _ _ :: .inv _ _ _ :: _ | .resp _ _ _ :: _ :: _ =>
    exact False.elim hseq
  | .inv _ _ _ :: .resp _ _ _ :: _ =>
    exact isSequential_inv_suffix_resp hseq.2.2 hne

/-- On well-formed histories, `complete` commutes with object subhistory projection. -/
theorem complete_objSubhistory [DecidableEq P] [DecidableEq Obj] {H : History P Op Resp}
    (hwf : WellFormed H) (x : Obj) :
    complete (objSubhistory H x) = objSubhistory (complete H) x := by
  let rec go (pre suf : History P Op Resp) (h : pre ++ suf = H) :
      complete (objSubhistory suf x) = objSubhistory (complete suf) x := by
    match suf with
    | [] => rfl
    | .resp p y res :: rest =>
      have ih := go (pre ++ [.resp p y res]) rest (by rw [List.append_assoc]; exact h)
      simp only [objSubhistory_cons, Event.obj_resp, complete]
      by_cases hyx : y = x <;> simp only [hyx, ↓reduceIte, complete, ih]
    | .inv p y op :: rest =>
      have ih := go (pre ++ [.inv p y op]) rest (by rw [List.append_assoc]; exact h)
      simp only [objSubhistory_cons, Event.obj_inv, complete]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, complete]
        have hseq_p :
            IsSequential (procSubhistory pre p ++ .inv p y op :: procSubhistory rest p) := by
          have hp := hwf p
          rw [← h, procSubhistory_append, procSubhistory_cons, Event.proc_inv] at hp
          simpa only [↓reduceIte] using hp
        have hany_eq :
            ((objSubhistory rest y).any fun e => decide (e.proc = p)) =
              (rest.any fun e => decide (e.proc = p)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true]
          refine ⟨fun ⟨e, hm, hep⟩ => ⟨e, (List.mem_filter.mp hm).1, hep⟩, fun ⟨e, hm, hep⟩ => ?_⟩
          obtain ⟨res, L₂', hL₂⟩ := isSequential_inv_suffix_resp hseq_p
            (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hm, hep⟩))
          have hmem_p : Event.resp p y res ∈ procSubhistory rest p := hL₂ ▸ List.mem_cons_self
          exact ⟨.resp p y res,
            List.mem_filter.mpr ⟨(List.mem_filter.mp hmem_p).1, decide_eq_true rfl⟩,
            decide_eq_true rfl⟩
        rw [hany_eq]
        cases rest.any fun e => decide (e.proc = p) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, objSubhistory_cons, Event.obj_inv, ih]
      · simp only [hyx, ↓reduceIte]
        cases rest.any fun e => decide (e.proc = p) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, objSubhistory_cons, Event.obj_inv, hyx, ih]
  exact go [] H rfl

/-! ### Extensions by response events -/

/-- `R` consists solely of response events. -/
@[expose]
def IsRespList (R : History P Op Resp) : Prop :=
  ∀ e ∈ R, e.isResp = true

/-- Filtering a response-only list preserves `IsRespList`. -/
theorem IsRespList.filter {R : History P Op Resp} (h : IsRespList R)
    (pred : Event P Op Resp → Bool) : IsRespList (R.filter pred) :=
  fun e hm => h e (List.mem_filter.mp hm).1

/-- `H'` is a well-formed *completion extension* of `H` obtained by appending zero or more response
events ([HerlihyWing1990], §2.2, p. 469). -/
@[expose]
def IsExtension [DecidableEq P] (H H' : History P Op Resp) : Prop :=
  ∃ R : History P Op Resp, IsRespList R ∧ H' = H ++ R ∧ WellFormed H'

/-- Every well-formed history is a trivial extension of itself. -/
theorem IsExtension.refl [DecidableEq P] {H : History P Op Resp} (hwf : WellFormed H) :
    IsExtension H H :=
  ⟨[], fun _ hm => False.elim (List.not_mem_nil hm), (List.append_nil H).symm, hwf⟩

end History

end Cslib.Distributed.ConcurrentObjects
