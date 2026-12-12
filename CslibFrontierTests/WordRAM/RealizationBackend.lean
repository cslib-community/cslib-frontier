/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- module: exempt (inspects unexposed Stack.Native backend definitions)
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.Realization.BackendFrame
import CslibFrontier.Computability.WordRAM.Realization.Client.MemoryStack
import CslibFrontier.Computability.WordRAM.Realization.Function
import CslibFrontier.DataStructure.Stack.Native
import CslibFrontier.Tactic.Realize

/-! ## WordRAMRealizationBackend -/

section WordRAMRealizationBackendSection

/-! The per-constructor backend on the array stack, `Stack.Native`. Three tags select the bodies
of `MemoryStack.realizes_push`, `realizes_pop` and `realizes_size`. The push carries a value and
answers `()`; its result encoding has no words, so the value is not echoed. The layout is a
runtime argument of every tag. -/

open Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
  Cslib.DataStructure.Queue Cslib.DataStructure.Stack.Native

namespace CslibFrontierTests.WordRAMRealizationBackend

-- A full stack rejects another push, while the largest fitting word remains a valid value.
example : ¬(Stack.spec 4 2).valid [4, 7] (.push 2) ∧ (Stack.spec 4 2).valid [] (.push 15) := by
  decide

-- The push value never selects code: every push runs the body of the `push` tag.
example (w C : ℕ) (L : Stack.Memory.Layout) :
    Backend.code certificates ((backend w C L).tag (.push 3)) =
      Backend.code certificates ((backend w C L).tag (.push 4)) := rfl

-- A push answers `()` through an empty result encoding; its value is not echoed.
example : (certificates .push).l = 0 := rfl

-- Every native execution from a represented stack takes the specified step, and its memory is
-- the method's final memory, so it writes only the layout's cells.
example {w C : ℕ} {L : Stack.Memory.Layout} (hL : L.Valid w C) {vs : List ℕ}
    {x y : Data (Backend.registers certificates)} {o : StackOp ℕ}
    {a : (Stack.spec w C).Result o} {n : ℕ} (hr : (implementation hL).rep vs x)
    (hv : (Stack.spec w C).valid vs o) (he : (backend w C L).exec w x o a y n) :
    a = ((Stack.spec w C).stepFn vs o).2 ∧ Modifies L.footprint x.mem y.mem := by
  refine ⟨((implementation hL).correct_ofFn hr hv he).1, ?_⟩
  have hm : memoryState (Backend.frontier certificates) y = (Memory.spec w).clientState
      (memoryState (Backend.frontier certificates) x) (Stack.Memory.methods L w C o) :=
    Backend.exec_memoryState (implements hL) hr hv he
  rw [← ((Backend.rep_iff _ _ _).mp hr).2.1] at hv
  have hmem := (Stack.Memory.modifies_methods hL o hv).1
  rw [← hm] at hmem
  exact hmem

/-- An empty stack of capacity two at address three, held in zero memory with the frontier at
six: the native data holding that memory state represents it. -/
theorem empty_rep : (implementation (Stack.Memory.valid_allocLayout (w := 4) (f := 3) (C := 2)
    (by decide))).rep [] (Backend.data certificates ⟨fun _ => 0, 6⟩) :=
  Backend.rep_data _ ⟨by decide, fun _ => fits_zero 4⟩ ⟨le_of_lt (by decide), le_rfl, by simp⟩
    (by simp [Stack.Memory.refinement, Stack.Memory.abs])

/-- An adaptive client chooses whether to pop from the observed size. -/
def stackClient : (Stack.spec 4 2).Client (Option ℕ × ℕ) :=
  .liftBind (.push 7) fun _ =>
    .liftBind .size fun (n : ℕ) =>
      if n = 1 then
        .liftBind .pop fun v => .liftBind .size fun (m : ℕ) => .pure (v, m)
      else .pure (none, n)

-- The native stack runs the client from the empty stack, one operation at a time: it pops the
-- pushed value, ends empty, and spends at most the uniform per-operation bound from
-- `instruction_bound` (and explicitly `Backend.factor certificates * 23`) on each of its four
-- calls.
example : ∃ y traces,
    Executes ((backend 4 2 ⟨⟨3, 1⟩, ⟨4, 2⟩⟩).exec 4) stackClient
        (Backend.data certificates ⟨fun _ => 0, 6⟩) (some 7, 0) y traces ∧
      total id traces ≤ 4 * instruction_bound.choose ∧
      total id traces ≤ 4 * (Backend.factor certificates * 23) := by
  have hv : (Stack.spec 4 2).ValidHistory [] ((Stack.spec 4 2).clientHistory [] stackClient) := by
    change (0 < 2 ∧ Fits 4 7) ∧ True ∧ True ∧ True ∧ True
    decide
  obtain ⟨y, traces, he, -, hb⟩ :=
    Bound.exists_executes_const (instruction_bound.choose_spec _) stackClient empty_rep hv
  let hL := Stack.Memory.valid_allocLayout (w := 4) (f := 3) (C := 2) (by decide)
  have hB : Bound (implementation hL) id fun _ _ => Backend.factor certificates * 23 :=
    Backend.bound (implements hL) (Stack.Memory.amortized hL) 19 fun o _ _ => by
      cases o <;> exact Nat.le_of_ble_eq_true rfl
  exact ⟨y, traces, he, hb, hB.client_const empty_rep hv he⟩

-- Two stacks with disjoint layouts: product operations select tags of `Tag ⊕ Tag`.
example {w C : ℕ} {L₁ L₂ : Stack.Memory.Layout} (h₁ : L₁.Valid w C) (h₂ : L₂.Valid w C) :
    ((backend w C L₁).sum (backend w C L₂)).Implements
      ((Stack.Memory.framed h₁).prod (Stack.Memory.framed h₂)).toRefinement :=
  (implements h₁).prod (frame₁ := Memory.Framed.prod_frame_left _ _)
    (frame₂ := Memory.Framed.prod_frame_right _ _) (implements h₂)

-- Doubling at every width of at least `2 * (log₂ n + 1)` bits, as one flat program.
example : UniformComputableInPolyTime .standard (fun n => n + n) (fun _ n => [n]) id :=
  (Realizes.addWords (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding 0 0).uniformComputableInPolyTime
    .exactStandard 0 (.const 3) 2 (by decide) (inputAdmissible_of_widthIndependent _ _)
    (fun _ _ j => by fin_cases j; rfl)
    fun n w hw _ => by
      have h2 : Fits w 2 := (show Fits 2 2 by decide).mono (le_trans (by simp [logWidth]) hw)
      have hn : Fits w (n + n) := (fits_of_lt_pow (k := 2) (n := n) (by nlinarith)).mono hw
      exact ⟨le_rfl, h2, hn, trivial, rfl, le_rfl⟩

end CslibFrontierTests.WordRAMRealizationBackend

end WordRAMRealizationBackendSection

/-! ## WordRAMRealizationFramed -/

section WordRAMRealizationFramedSection

/-! The array stack's backend from `CslibFrontierTests/WordRAM/RealizationBackend.lean`, framed.
Its operations write only
their layout's cells (`modifies`, `frame`), as the hand-stepped `Stack.WordRAM.modifies` and
`frame` did. An allocation tag, added by `Backend.extend`, sets up an empty stack from arbitrary
bounded data in constant time, clearing only the count cell (`allocate`), and a client then runs
on it (`run_allocated`). Two stacks share one memory with two frames (`modifies_left`,
`instruction_bound_pair`), and one body allocates both (`allocate_pair`). -/

open Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
  Cslib.WordRAM.Realization.MemoryStack Cslib.DataStructure.Queue

namespace CslibFrontierTests.WordRAMRealizationFramed

open Cslib.DataStructure.Stack.Native (Tag certificates backend implements)

/-- The stack's operations implement the framed stack. -/
theorem implements_framed {w C : ℕ} {L : Stack.Memory.Layout} (hL : L.Valid w C) :
    (backend w C L).Implements (Stack.Memory.framed hL).toRefinement :=
  implements hL

/-! ## The frame of the stack -/

/-- **Modifies.** A native stack operation writes only its layout's cells. -/
theorem modifies {w C : ℕ} {L : Stack.Memory.Layout} (hL : L.Valid w C) {vs : List ℕ}
    {x y : Data (Backend.registers certificates)} {o : StackOp ℕ}
    {a : (Stack.spec w C).Result o} {n : ℕ}
    (hr : (Backend.implementation (implements_framed hL)).rep vs x)
    (hv : (Stack.spec w C).valid vs o) (he : (backend w C L).exec w x o a y n) :
    Modifies L.footprint x.mem y.mem := by
  have h := Backend.modifies (implements_framed hL) hr hv he
  rwa [Memory.Framed.region_eq_footprint _ rfl, Stack.Memory.framed_footprint] at h

/-- **Frame.** A native stack operation keeps every assertion on cells outside its layout. -/
theorem frame {w C : ℕ} {L : Stack.Memory.Layout} (hL : L.Valid w C) {vs : List ℕ}
    {x y : Data (Backend.registers certificates)} {o : StackOp ℕ}
    {a : (Stack.spec w C).Result o} {n : ℕ}
    (hr : (Backend.implementation (implements_framed hL)).rep vs x)
    (hv : (Stack.spec w C).valid vs o) (he : (backend w C L).exec w x o a y n)
    {Q : HeapAssertion} (hQ : Q.holds x.mem) (hd : Disjoint Q.footprint L.footprint) :
    Q.holds y.mem :=
  HeapAssertion.frame hQ hd (modifies hL hr hv he)

/-! ## Allocation from dirty memory -/

/-- Allocating a stack of capacity `C` zeroes one count cell and leaves the item array as it
was. -/
theorem realizes_allocLayout : Realizes .exact Stack.Memory.allocLayout
    (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding layoutWords
    (fun w C s => Fits w (s.frontier + 1 + C)) (fun _ _ => 0) := by
  realize
  exact h.of_le (by omega)

/-- The allocation's body. -/
noncomputable def allocCertificate : Unit → Certificate .exact :=
  fun _ => Certificate.ofRealizes realizes_allocLayout

/-- The stack's bodies and the allocation's. -/
noncomputable abbrev withAlloc : Tag ⊕ Unit → Certificate .exact :=
  Sum.elim certificates allocCertificate

/-- The stack on layout `L`, with the allocation tag. -/
noncomputable def allocated (w C : ℕ) (L : Stack.Memory.Layout) :
    Backend (Stack.spec w C) withAlloc :=
  (backend w C L).extend allocCertificate

/-- The allocation tag allocates a stack of capacity `C` and returns its layout. -/
noncomputable def allocation (w C : ℕ) :
    Backend.Allocation (Stack.Memory.allocator w C) withAlloc where
  tag := .inr ()
  arg := C
  handle := id
  run _ := rfl
  entry _ _ hroom := by
    change Fits w (_ + (C + 1)) at hroom
    exact ⟨fun _ => (hroom.of_le (by omega) : Fits w C), hroom.of_le (by omega)⟩

/-- The layout that allocation returns at frontier `f`. -/
def layoutAt (f C : ℕ) : Stack.Memory.Layout := ⟨⟨f, 1⟩, ⟨f + 1, C⟩⟩

/-- **Allocation in constant time.** One constant `K`, chosen before every width, capacity and
memory, bounds the allocation of an empty stack from any bounded data whose frontier leaves room
for it. It writes only the `C + 1` cells above the frontier, returns the layout, and leaves data
that represents the empty stack on it. -/
theorem allocate : ∃ K, ∀ {w C : ℕ} {x : Data (Backend.registers withAlloc)}, x.Bounded w →
    ∀ (hroom : Fits w (x.regs (Backend.frontier withAlloc) + 1 + C)),
    ∃ y n, Exec w (Backend.code withAlloc (.inr ())) (Backend.install withAlloc (.inr ()) C x)
        y n ∧ n ≤ K ∧
      (∀ j, y.regs (Backend.tmp withAlloc (.inr ())
        (Fin.castAdd ((withAlloc (.inr ())).realizes.scratchSize + 1) j)) =
          (withAlloc (.inr ())).output (layoutAt (x.regs (Backend.frontier withAlloc)) C) j) ∧
      Modifies (Finset.Ico (x.regs (Backend.frontier withAlloc))
        (x.regs (Backend.frontier withAlloc) + (C + 1))) x.mem y.mem ∧
      (Backend.implementation
        ((implements_framed (Stack.Memory.valid_allocLayout hroom)).extend allocCertificate)).rep
          [] y := by
  refine ⟨Backend.factor withAlloc * 4, fun {w C x} hx hroom => ?_⟩
  obtain ⟨y, n, b, he, hn, hout, hb, hmod, hrep⟩ := (allocation w C).exec (F := allocated w C)
    (fun s _ hr => (implements_framed (Stack.Memory.valid_allocLayout
      ((show Fits w (s.frontier + (C + 1)) from hr).of_le (by omega)))).extend allocCertificate)
    hx trivial (show Fits w (x.regs (Backend.frontier withAlloc) + (C + 1)) from
      hroom.of_le (by omega))
  cases hb
  exact ⟨y, n, he, hn, hout, hmod, hrep⟩

/-- Every operation of the stack with the allocation tag has one constant bound. -/
theorem instruction_bound : ∃ K, ∀ {w C : ℕ} {L : Stack.Memory.Layout} (hL : L.Valid w C),
    Bound (Backend.implementation ((implements_framed hL).extend allocCertificate)) id
      fun _ _ => K :=
  ⟨Backend.factor withAlloc * 23, fun hL =>
    Backend.bound ((implements_framed hL).extend allocCertificate) (Stack.Memory.amortized hL) 19
      fun o _ _ => by
      cases o <;> exact Nat.le_of_ble_eq_true rfl⟩

/-- **Allocate, then run any admissible client**, as the hand-stepped `run_initialized`: from
arbitrary bounded data with room, the allocation and `m` operations take at most `K₀ + m * K`
instructions. -/
theorem run_allocated : ∃ K₀ K, ∀ {w C : ℕ} {x : Data (Backend.registers withAlloc)},
    x.Bounded w → Fits w (x.regs (Backend.frontier withAlloc) + 1 + C) → ∀ {α : Type}
    (p : (Stack.spec w C).Client α),
    (Stack.spec w C).ValidHistory [] ((Stack.spec w C).clientHistory [] p) →
    ∃ ready y n traces,
      Exec w (Backend.code withAlloc (.inr ())) (Backend.install withAlloc (.inr ()) C x) ready n ∧
      Executes ((allocated w C (layoutAt (x.regs (Backend.frontier withAlloc)) C)).exec w) p ready
        ((Stack.spec w C).clientResult [] p) y traces ∧
      n + total id traces ≤ K₀ + ((Stack.spec w C).clientHistory [] p).length * K := by
  obtain ⟨K₀, h₀⟩ := allocate
  obtain ⟨K, hK⟩ := instruction_bound
  refine ⟨K₀, K, fun {w C x} hx hroom {α} p hv => ?_⟩
  obtain ⟨ready, n, he, hn, -, -, hrep⟩ := h₀ hx hroom
  obtain ⟨y, traces, hex, -, htot⟩ := Bound.exists_executes_const (hK _) p hrep hv
  exact ⟨ready, y, n, traces, he, hex, by omega⟩

/-! ## Two stacks in one memory -/

/-- Two stacks run as the product of two stacks over one memory, each operation selecting a body
of its own side. -/
theorem implements_pair {w C : ℕ} {L₁ L₂ : Stack.Memory.Layout} (h₁ : L₁.Valid w C)
    (h₂ : L₂.Valid w C) :
    ((backend w C L₁).sum (backend w C L₂)).Implements
      ((Stack.Memory.framed h₁).prod (Stack.Memory.framed h₂)).toRefinement :=
  (implements_framed h₁).prod_framed (implements_framed h₂)

/-- **Two frames.** An operation of the left stack writes only the left layout's cells. -/
theorem modifies_left {w C : ℕ} {L₁ L₂ : Stack.Memory.Layout} (h₁ : L₁.Valid w C)
    (h₂ : L₂.Valid w C) {vs₁ vs₂ : List ℕ}
    {x y : Data (Backend.registers (Sum.elim certificates certificates))} {o : StackOp ℕ}
    {a : (Stack.spec w C).Result o} {n : ℕ}
    (hr : (Backend.implementation (implements_pair h₁ h₂)).rep (vs₁, vs₂) x)
    (hv : (Stack.spec w C).valid vs₁ o)
    (he : ((backend w C L₁).sum (backend w C L₂)).exec w x (.inl o) a y n) :
    Modifies L₁.footprint x.mem y.mem := by
  have h := Backend.modifies_inl (implements_framed h₁) (implements_framed h₂) hr hv he
  rwa [Memory.Framed.region_eq_footprint _ rfl, Stack.Memory.framed_footprint] at h

/-- The whole pair writes only the two layouts' cells. -/
theorem modifies_pair {w C : ℕ} {L₁ L₂ : Stack.Memory.Layout} (h₁ : L₁.Valid w C)
    (h₂ : L₂.Valid w C) {vs : List ℕ × List ℕ}
    {x y : Data (Backend.registers (Sum.elim certificates certificates))}
    {o : (product (Stack.spec w C) (Stack.spec w C)).Op}
    {a : (product (Stack.spec w C) (Stack.spec w C)).Result o} {n : ℕ}
    (hr : (Backend.implementation (implements_pair h₁ h₂)).rep vs x)
    (hv : (product (Stack.spec w C) (Stack.spec w C)).valid vs o)
    (he : ((backend w C L₁).sum (backend w C L₂)).exec w x o a y n) :
    Modifies (L₁.footprint ∪ L₂.footprint) x.mem y.mem := by
  have h := Backend.modifies (implements_pair h₁ h₂) hr hv he
  rwa [Memory.Framed.region_eq_footprint _ rfl] at h

/-- One constant bounds every operation of the pair, before every width, capacity and pair of
layouts. The stacks' charges add across the product (`Memory.Framed.amortized_prod`). -/
theorem instruction_bound_pair : ∃ K, ∀ {w C : ℕ} {L₁ L₂ : Stack.Memory.Layout}
    (h₁ : L₁.Valid w C) (h₂ : L₂.Valid w C),
    Bound (Backend.implementation (implements_pair h₁ h₂)) id fun _ _ => K := by
  refine ⟨Backend.factor (Sum.elim certificates certificates) * (3 + 19 + 1),
    fun {w C L₁ L₂} h₁ h₂ => ?_⟩
  have A : ((Stack.Memory.framed h₁).prod (Stack.Memory.framed h₂)).Amortized Memory.charge
      (fun _ _ => 3) fun _ => 0 := by
    have A := Memory.Framed.amortized_prod (Stack.Memory.amortized h₁)
      (Stack.Memory.amortized h₂) (Memory.Framed.Local.const _ 0) (Memory.Framed.Local.const _ 0)
    rwa [productCharge_const] at A
  have hwork : ∀ {e} o, ((Stack.Memory.framed h₁).prod (Stack.Memory.framed h₂)).inv e →
      (product (Stack.spec _ _) (Stack.spec _ _)).valid
        (((Stack.Memory.framed h₁).prod (Stack.Memory.framed h₂)).abs e) o →
      (Sum.elim certificates certificates (((backend _ _ L₁).sum (backend _ _ L₂)).tag o)).work
        (((backend _ _ L₁).sum (backend _ _ L₂)).arg o) e ≤ 19 := by
    intro e o _ _
    rcases o with o | o <;> cases o <;> exact Nat.le_of_ble_eq_true rfl
  intro s x o a y n hr hv he
  exact Backend.bound (implements_pair h₁ h₂) A 19 hwork hr hv he

/-! ## Allocating two stacks in one body -/

/-- The four layout words, for a bind that returns a layout. -/
instance : WordEncoding Stack.Memory.Layout := ⟨4, layoutWords⟩

/-- Allocate two stacks of capacity `C`, one after the other, as `Memory.Allocator.prod` does. -/
def allocTwo (C : ℕ) : Memory.Prog (Stack.Memory.Layout × Stack.Memory.Layout) := do
  let L₁ ← Stack.Memory.allocLayout C
  let L₂ ← Stack.Memory.allocLayout C
  pure (L₁, L₂)

/-- Allocating two stacks clears only their two count cells. -/
theorem realizes_allocTwo : Realizes .exact allocTwo (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
    (appendWords layoutWords layoutWords) (fun w C s => Fits w (s.frontier + 2 * (C + 1)))
    (fun _ _ => 0) := by
  realize
  exact h.of_le (by omega)

/-- The body allocating both stacks. -/
noncomputable def pairAllocCertificate : Unit → Certificate .exact :=
  fun _ => Certificate.ofRealizes realizes_allocTwo

/-- The pair's bodies and the allocation's. -/
noncomputable abbrev pairWithAlloc : (Tag ⊕ Tag) ⊕ Unit → Certificate .exact :=
  Sum.elim (Sum.elim certificates certificates) pairAllocCertificate

/-- Two stacks on a pair of layouts, with the allocation tag. -/
noncomputable def pairAllocated (w C : ℕ) :
    Stack.Memory.Layout × Stack.Memory.Layout →
      Backend (product (Stack.spec w C) (Stack.spec w C)) pairWithAlloc
  | (L₁, L₂) => ((backend w C L₁).sum (backend w C L₂)).extend pairAllocCertificate

/-- The allocation tag allocates both stacks. -/
noncomputable def pairAllocation (w C : ℕ) :
    Backend.Allocation ((Stack.Memory.allocator w C).prod (Stack.Memory.allocator w C))
      pairWithAlloc where
  tag := .inr ()
  arg := C
  handle := id
  run _ := rfl
  entry _ _ hroom := by
    change Fits w (_ + ((C + 1) + (C + 1))) at hroom
    exact ⟨fun _ => (hroom.of_le (by omega) : Fits w C), hroom.of_le (by omega)⟩

/-- **Two stacks from dirty memory in constant time.** One constant bounds the allocation of two
empty stacks, one after the other, from any bounded data with room for both; the data then
represents the pair of empty stacks, each on its own layout. -/
theorem allocate_pair : ∃ K, ∀ {w C : ℕ} {x : Data (Backend.registers pairWithAlloc)},
    x.Bounded w → Fits w (x.regs (Backend.frontier pairWithAlloc) + 2 * (C + 1)) →
    ∃ y n, Exec w (Backend.code pairWithAlloc (.inr ()))
        (Backend.install pairWithAlloc (.inr ()) C x) y n ∧ n ≤ K ∧
      ∃ (h₁ : (layoutAt (x.regs (Backend.frontier pairWithAlloc)) C).Valid w C)
        (h₂ : (layoutAt (x.regs (Backend.frontier pairWithAlloc) + 1 + C) C).Valid w C),
        (Backend.implementation (((implements_framed h₁).prod_framed
          (implements_framed h₂)).extend pairAllocCertificate)).rep ([], []) y := by
  refine ⟨Backend.factor pairWithAlloc * 7, fun {w C x} hx hroom => ?_⟩
  have hF : ∀ s (hs : ((Stack.Memory.allocator w C).prod (Stack.Memory.allocator w C)).Pre s)
      (hr : Fits w (s.frontier + ((Stack.Memory.allocator w C).prod
        (Stack.Memory.allocator w C)).room)),
      (pairAllocated w C ((Memory.spec w).clientResult s
        ((Stack.Memory.allocator w C).prod (Stack.Memory.allocator w C)).alloc)).Implements
        (((Stack.Memory.allocator w C).prod (Stack.Memory.allocator w C)).framed s hs
          hr).toRefinement :=
    fun s hs hr =>
      ((implements_framed _).prod_framed (implements_framed _)).extend pairAllocCertificate
  obtain ⟨y, n, b, he, hn, -, -, -, hrep⟩ := (pairAllocation w C).exec hF hx
    ⟨trivial, trivial, Finset.disjoint_empty_left _⟩
    (show Fits w (x.regs (Backend.frontier pairWithAlloc) + ((C + 1) + (C + 1))) from
      hroom.of_le (by omega))
  exact ⟨y, n, he, hn, _, _, hrep⟩

end CslibFrontierTests.WordRAMRealizationFramed

end WordRAMRealizationFramedSection

/-! ## WordRAMMemoryStack -/

section WordRAMMemoryStackSection

/-! Concrete native instances of the unchanged stack methods. The pop uses the largest four-bit
payload, so a successor-based option encoding could not satisfy this instance. Both methods retain
the literal inaccessible memory. These instruction bounds include certified local work. -/

namespace CslibFrontierTests.WordRAMMemoryStack

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open MemoryStack

private def front {k t : ℕ} : Fin (1 + (k + t)) := ⟨0, by omega⟩
private def src {k t : ℕ} (i : Fin k) : Fin (1 + (k + t)) :=
  Fin.natAdd 1 (Fin.castAdd t i)
private def tmp {k t : ℕ} (i : Fin t) : Fin (1 + (k + t)) := Fin.natAdd 1 (Fin.natAdd k i)

private theorem layout (k t : ℕ) :
    Function.Injective (tmp (k := k) (t := t)) ∧
      (∀ i j, src (t := t) i ≠ tmp (k := k) j) ∧
      (∀ j, tmp (k := k) (t := t) j ≠ front) ∧
      (∀ i, src (k := k) (t := t) i ≠ front) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    simp only [tmp, Fin.val_natAdd] at this
    omega
  · intro i j h
    have := congrArg Fin.val h
    simp only [src, tmp, Fin.val_natAdd, Fin.val_castAdd] at this
    have := i.isLt
    omega
  · intro i h
    have := congrArg Fin.val h
    simp only [tmp, front, Fin.val_natAdd] at this
    omega
  · intro i h
    have := congrArg Fin.val h
    simp only [src, front, Fin.val_natAdd, Fin.val_castAdd] at this
    omega

private def packed {k t : ℕ} (v : Fin k → ℕ) (s : Memory.State) : Data (1 + (k + t)) :=
  ⟨Fin.addCases (fun _ => s.frontier) (Fin.addCases v (fun _ => 0)), s.mem⟩

private theorem packed_bounded {k t w : ℕ} {v : Fin k → ℕ} {s : Memory.State}
    (hv : ∀ i, Fits w (v i)) (hs : Memory.WellFormed w s) :
    (packed (t := t) v s).Bounded w := by
  refine ⟨fun i => ?_, hs.mem_fits⟩
  refine Fin.addCases (fun _ => by simpa [packed] using hs.frontier_fits) (fun j => ?_) i
  exact Fin.addCases (fun i => by simpa [packed] using hv i)
    (fun _ => by simp [packed]) j

private theorem packed_input {k t : ℕ} (v : Fin k → ℕ) (s : Memory.State) :
    (packed (t := t) v s).regs ∘ src = v := by
  funext i
  simp [packed, src]

private theorem packed_state {k t : ℕ} (v : Fin k → ℕ) (s : Memory.State) :
    memoryState front (packed (t := t) v s) = s := by
  cases s
  rfl

private def L : Stack.Memory.Layout := ⟨⟨2, 1⟩, ⟨3, 2⟩⟩
private def empty : Memory.State := ⟨fun a => if a = 2 then 0 else 7, 8⟩
private def singleton : Memory.State :=
  ⟨fun a => if a = 2 then 1 else if a = 3 then 15 else 7, 8⟩

private theorem valid_layout : L.Valid 4 2 := by
  refine ⟨rfl, ?_, rfl, by decide⟩
  change ¬(3 ≤ 2 ∧ 2 < 3 + 2)
  omega

private theorem empty_inv : Stack.Memory.Inv L empty := by
  constructor
  · change 2 + 1 ≤ 8; decide
  · change 3 + 2 ≤ 8; decide
  · change 0 ≤ 2; decide

private theorem singleton_inv : Stack.Memory.Inv L singleton := by
  constructor
  · change 2 + 1 ≤ 8; decide
  · change 3 + 2 ≤ 8; decide
  · change 1 ≤ 2; decide

private theorem empty_wf : Memory.WellFormed 4 empty := by
  refine ⟨by decide, fun a => ?_⟩
  change Fits 4 (if a = 2 then 0 else 7)
  split <;> decide

private theorem singleton_wf : Memory.WellFormed 4 singleton := by
  refine ⟨by decide, fun a => ?_⟩
  change Fits 4 (if a = 2 then 1 else if a = 3 then 15 else 7)
  split
  · decide
  · split <;> decide

-- A maximum-word push executes the generic certificate on a complete runtime layout.
example : ∃ y,
    ExecWithin 4
      (realizes_push.code (r := 1 + (5 + (0 + realizes_push.scratchSize + 1))) front src tmp)
      (packed (t := 0 + realizes_push.scratchSize + 1) (pushWords (L, 15)) empty)
      y (realizes_push.factor * 14) ∧
      y.mem 2 = 1 ∧ y.mem 3 = 15 ∧ y.mem 10 = 7 := by
  let x := packed (t := 0 + realizes_push.scratchSize + 1) (pushWords (L, 15)) empty
  obtain ⟨hi, hd, hf, hs⟩ := layout 5 (0 + realizes_push.scratchSize + 1)
  have hx : x.Bounded 4 := packed_bounded (by intro i; fin_cases i <;> decide) empty_wf
  have hin := packed_input (t := 0 + realizes_push.scratchSize + 1) (pushWords (L, 15)) empty
  have hm := packed_state (t := 0 + realizes_push.scratchSize + 1) (pushWords (L, 15)) empty
  have hsafe : L.Valid 4 L.items.length ∧ Stack.Memory.Inv L (memoryState front x) ∧
      (memoryState front x).mem L.count.base < L.items.length := by
    rw [hm]
    exact ⟨valid_layout, empty_inv, by decide⟩
  have hv : (Memory.spec 4).ValidHistory (memoryState front x)
      ((Memory.spec 4).clientHistory (memoryState front x) (Stack.Memory.push L 15)) := by
    rw [hm]
    decide
  obtain ⟨y, hy, hmem, _, _⟩ :=
    (realizes_push.code_spec front src tmp hi hd hf hs).2 4 (L, 15) x hx hin hsafe hv
  rw [hm] at hy hmem
  refine ⟨y, hy, ?_, ?_, ?_⟩
  · exact congrArg (fun s : Memory.State => s.mem 2) hmem
  · exact congrArg (fun s : Memory.State => s.mem 3) hmem
  · exact congrArg (fun s : Memory.State => s.mem 10) hmem

-- One native pop body handles both actual branches. The positive branch returns the maximum
-- word as (tag=1,payload=15), while the empty branch returns (0,0).
example : ∃ y y₀,
    ExecWithin 4
      (realizes_pop.code (r := 1 + (4 + (2 + realizes_pop.scratchSize + 1))) front src tmp)
      (packed (t := 2 + realizes_pop.scratchSize + 1) (layoutWords L) singleton)
      y (realizes_pop.factor * 23) ∧
      y.regs (tmp (k := 4) (Fin.castAdd (realizes_pop.scratchSize + 1) 0)) = 1 ∧
      y.regs (tmp (k := 4) (Fin.castAdd (realizes_pop.scratchSize + 1) 1)) = 15 ∧
      y.mem 2 = 0 ∧ y.mem 10 = 7 ∧
    ExecWithin 4
      (realizes_pop.code (r := 1 + (4 + (2 + realizes_pop.scratchSize + 1))) front src tmp)
      (packed (t := 2 + realizes_pop.scratchSize + 1) (layoutWords L) empty)
      y₀ (realizes_pop.factor * 21) ∧
      y₀.regs (tmp (k := 4) (Fin.castAdd (realizes_pop.scratchSize + 1) 0)) = 0 ∧
      y₀.regs (tmp (k := 4) (Fin.castAdd (realizes_pop.scratchSize + 1) 1)) = 0 ∧
      y₀.mem 2 = 0 ∧ y₀.mem 10 = 7 := by
  let x := packed (t := 2 + realizes_pop.scratchSize + 1) (layoutWords L) singleton
  obtain ⟨hi, hd, hf, hs⟩ := layout 4 (2 + realizes_pop.scratchSize + 1)
  have hx : x.Bounded 4 := packed_bounded (by intro i; fin_cases i <;> decide) singleton_wf
  have hin := packed_input (t := 2 + realizes_pop.scratchSize + 1) (layoutWords L) singleton
  have hm := packed_state (t := 2 + realizes_pop.scratchSize + 1) (layoutWords L) singleton
  have hsafe : L.Valid 4 L.items.length ∧ Stack.Memory.Inv L (memoryState front x) := by
    rw [hm]
    exact ⟨valid_layout, singleton_inv⟩
  have hv : (Memory.spec 4).ValidHistory (memoryState front x)
      ((Memory.spec 4).clientHistory (memoryState front x) (Stack.Memory.pop L)) := by
    rw [hm]
    decide
  obtain ⟨y, hy, hmem, hout, _⟩ :=
    (realizes_pop.code_spec front src tmp hi hd hf hs).2 4 L x hx hin hsafe hv
  rw [hm] at hy hmem hout
  let x₀ := packed (t := 2 + realizes_pop.scratchSize + 1) (layoutWords L) empty
  have hx₀ : x₀.Bounded 4 := packed_bounded (by intro i; fin_cases i <;> decide) empty_wf
  have hin₀ := packed_input (t := 2 + realizes_pop.scratchSize + 1) (layoutWords L) empty
  have hm₀ := packed_state (t := 2 + realizes_pop.scratchSize + 1) (layoutWords L) empty
  have hsafe₀ : L.Valid 4 L.items.length ∧ Stack.Memory.Inv L (memoryState front x₀) := by
    rw [hm₀]
    exact ⟨valid_layout, empty_inv⟩
  have hv₀ : (Memory.spec 4).ValidHistory (memoryState front x₀)
      ((Memory.spec 4).clientHistory (memoryState front x₀) (Stack.Memory.pop L)) := by
    rw [hm₀]
    decide
  obtain ⟨y₀, hy₀, hmem₀, hout₀, _⟩ :=
    (realizes_pop.code_spec front src tmp hi hd hf hs).2 4 L x₀ hx₀ hin₀ hsafe₀ hv₀
  rw [hm₀] at hy₀ hmem₀ hout₀
  refine ⟨y, y₀, hy, hout 0, hout 1, ?_, ?_, hy₀, hout₀ 0, hout₀ 1, ?_, ?_⟩
  · exact congrArg (fun s : Memory.State => s.mem 2) hmem
  · exact congrArg (fun s : Memory.State => s.mem 10) hmem
  · exact congrArg (fun s : Memory.State => s.mem 2) hmem₀
  · exact congrArg (fun s : Memory.State => s.mem 10) hmem₀

-- The empty path is semantically none and uses a valid, non-vacuous layout and memory state.
example : (Memory.spec 4).clientResult empty (Stack.Memory.pop L) = none := by decide

example : optionWords (some 15) = ![1, 15] ∧ Fits 4 15 ∧ ¬Fits 4 (15 + 1) := by decide

end CslibFrontierTests.WordRAMMemoryStack

end WordRAMMemoryStackSection
