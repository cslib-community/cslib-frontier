/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- module: exempt (inspects unexposed Stack.Native backend definitions)
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.Realization.Backend
import CslibFrontier.Computability.WordRAM.Realization.BackendFrame
import CslibFrontier.Computability.WordRAM.Realization.Client.MemoryStack
import CslibFrontier.Computability.WordRAM.Realization.Function
import CslibFrontier.Computability.WordRAM.Realization.MemoryBackend
import CslibFrontier.Computability.WordRAM.Realization.Module
import CslibFrontier.Computability.WordRAM.Realization.Primitive
import CslibFrontier.Computability.WordRAM.Realization.Result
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
-- pushed value, ends empty, and spends at most the constant `K` on each of its four calls.
example : ∃ K, ∃ y traces,
    Executes ((backend 4 2 ⟨⟨3, 1⟩, ⟨4, 2⟩⟩).exec 4) stackClient
        (Backend.data certificates ⟨fun _ => 0, 6⟩) (some 7, 0) y traces ∧
      total id traces ≤ 4 * K := by
  obtain ⟨K, hK⟩ := instruction_bound
  obtain ⟨y, traces, he, -, hb⟩ := Bound.exists_executes_const (hK _) stackClient empty_rep (by
    change (0 < 2 ∧ Fits 4 7) ∧ True ∧ True ∧ True ∧ True
    decide)
  exact ⟨K, y, traces, he, hb⟩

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

/-! The array stack's backend from `WordRAMRealizationBackend`, framed. Its operations write only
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

/-! ## WordRAMRealizationBackendLive -/

section WordRAMRealizationBackendLiveSection

/-!
# Already resident arguments and the common Backend register banks

The two tags have the same five-word input and different result widths, as the queue's count
and count/optional-answer methods do. These query-free fixtures check that native execution
still has its positive per-call allowance, starts from the actual live input, and preserves the
other registers and complete dirty memory. They add no queue dispatcher or initialization claim.
-/


namespace Cslib.WordRAM.Realization.Tests.BackendLive

open Cslib.DataStructure

abbrev Input := Fin 5 → ℕ
abbrev counts : ℕ × ℕ ↪ (Fin 2 → ℕ) := WordEncoding.encode
abbrev answer : (ℕ × ℕ) × Option ℕ ↪ (Fin 4 → ℕ) := WordEncoding.encode

private theorem pure_counts : Realizes .exact
    (fun d : Input => (pure (d 0, d 1) : Memory.Prog (ℕ × ℕ))) (.refl (Fin 5 → ℕ)) counts
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private theorem pure_answer : Realizes .exact
    (fun d : Input => (pure ((d 0, d 1), none) : Memory.Prog ((ℕ × ℕ) × Option ℕ)))
    (.refl (Fin 5 → ℕ)) answer (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

/-- A fixed finite family; the second tag has a larger output bank. -/
noncomputable def certificates : Bool → Certificate .exact
  | false => Certificate.ofRealizes pure_counts
  | true => Certificate.ofRealizes pure_answer

-- Constructor tags use the same resident count/layout coordinates.
example (i : Fin 5) : Backend.src certificates false i = Backend.src certificates true i :=
  Backend.src_eq_of_val_eq certificates false true rfl

-- The dispatcher may consume the first two shared scratch words before the body reclaims them.
example (i : Fin 2) :
    Backend.tmp certificates false ⟨i.val, by
      change i.val < 2 + pure_counts.scratchSize + 1
      have := i.isLt
      omega⟩ =
      Backend.tmp certificates true ⟨i.val, by
        change i.val < 4 + pure_answer.scratchSize + 1
        have := i.isLt
        omega⟩ :=
  Backend.tmp_eq_of_val_eq certificates false true rfl

-- Materializing zero cannot overwrite the delivered constructor tag.
example : Backend.tmp certificates false ⟨0, by
      change 0 < 2 + pure_counts.scratchSize + 1
      omega⟩ ≠
    Backend.tmp certificates false ⟨1, by
      change 1 < 2 + pure_counts.scratchSize + 1
      omega⟩ := by
  intro h
  have h' := Backend.tmp_injective certificates false h
  have := congrArg Fin.val h'
  change 0 = 1 at this
  omega

example (i : Fin 5) (j : Fin (4 + pure_answer.scratchSize + 1)) :
    Backend.src certificates false i ≠ Backend.tmp certificates true j :=
  Backend.src_ne_tmp certificates false true i j

/-- One actual constructor-tag coordinate, shared with the other tag's scratch prefix. -/
noncomputable def tagSlot : Fin (Backend.registers certificates) :=
  Backend.tmp certificates false ⟨0, by
    change 0 < 2 + pure_counts.scratchSize + 1
    omega⟩

/-- A different shared coordinate used for the paid zero materialization. -/
noncomputable def zeroSlot : Fin (Backend.registers certificates) :=
  Backend.tmp certificates true ⟨1, by
    change 1 < 4 + pure_answer.scratchSize + 1
    omega⟩

private theorem tag_ne_zero : tagSlot ≠ zeroSlot := by
  have hz : zeroSlot = Backend.tmp certificates false ⟨1, by
      change 1 < 2 + pure_counts.scratchSize + 1
      omega⟩ := Backend.tmp_eq_of_val_eq certificates true false rfl
  intro h
  have h' := h.trans hz
  have hh := Backend.tmp_injective certificates false h'
  have := congrArg Fin.val hh
  change 0 = 1 at this
  omega

-- The real paid zero instruction retains the delivered tag, resident arguments and memory.
example {w : ℕ} {x : Data (Backend.registers certificates)} (hx : x.Bounded w) :
    ∃ y, Exec (B := .exact) w (.op (.const zeroSlot 0)) x y 1 ∧ y.Bounded w ∧
      y.regs tagSlot = x.regs tagSlot ∧
      (∀ j : Fin 5, y.regs (Backend.src certificates false j) =
        x.regs (Backend.src certificates false j)) ∧
      memoryState (Backend.frontier certificates) y =
        memoryState (Backend.frontier certificates) x := by
  let y := x.set zeroSlot 0
  have he : Exec (B := .exact) w (.op (.const zeroSlot 0)) x y 1 := Exec.const (fits_zero w)
  refine ⟨y, he, he.bounded hx, ?_, ?_, ?_⟩
  · exact Function.update_of_ne tag_ne_zero 0 x.regs
  · intro j
    change Function.update x.regs zeroSlot 0 _ = _
    apply Function.update_of_ne
    exact Backend.src_ne_tmp certificates false true j _
  · apply Memory.State.ext
    · exact Data.set_mem x zeroSlot 0
    · have hf : Backend.frontier certificates ≠ zeroSlot := by
        unfold zeroSlot
        exact (Backend.tmp_ne_frontier certificates true _).symm
      simpa only [memoryState, y, Data.set] using Function.update_of_ne hf 0 x.regs

-- The identity is conditional on the supplied words actually occupying the input bank.
example (x : Data (Backend.registers certificates)) (d : Input)
    (hin : x.regs ∘ Backend.src certificates false = d) :
    Backend.install certificates false d x = x :=
  Backend.install_eq_self certificates false d x hin

-- Raw data with different input words does not meet that entry condition.
example : ¬(fun _ : Fin 5 => 0) = (fun _ : Fin 5 => 1) := by
  intro h
  have := congrFun h 0
  omega

/-- The same fixed body runs at zero width and on maximum three-bit input words. Neither
query-free execution is assigned zero native charge; both use the common exchange factor. -/
theorem live_zero_and_max : ∃ r, ∃ code : Code .exact r, ∃ C, ∃ out : Fin 2 → Fin r,
    ∃ x₀ y₀ x₇ y₇ : Data r,
      x₀.Bounded 0 ∧ x₇.Bounded 3 ∧
      ExecWithin 0 code x₀ y₀ C ∧ (∀ j, y₀.regs (out j) = 0) ∧ y₀.mem = x₀.mem ∧
      ExecWithin 3 code x₇ y₇ C ∧ (∀ j, y₇.regs (out j) = 7) ∧ y₇.mem = x₇.mem := by
  let x₀ : Data (Backend.registers certificates) := ⟨fun _ => 0, fun _ => 0⟩
  let x₇ : Data (Backend.registers certificates) := ⟨fun _ => 7, fun _ => 7⟩
  let d₀ : Input := fun _ => 0
  let d₇ : Input := fun _ => 7
  have hx₀ : x₀.Bounded 0 := ⟨fun _ => fits_zero _, fun _ => fits_zero _⟩
  have hx₇ : x₇.Bounded 3 :=
    ⟨fun _ => by change Fits 3 7; decide, fun _ => by change Fits 3 7; decide⟩
  obtain ⟨y₀, n₀, he₀, hn₀, hm₀, ho₀, -, hf₀⟩ :=
    Backend.exists_exec_live certificates false d₀ hx₀ rfl trivial (by trivial)
  obtain ⟨y₇, n₇, he₇, hn₇, hm₇, ho₇, -, hf₇⟩ :=
    Backend.exists_exec_live certificates false d₇ hx₇ rfl trivial (by trivial)
  have hc₀ : memoryCost ((certificates false).prog d₀)
      (memoryState (Backend.frontier certificates) x₀) = 0 := rfl
  have hc₇ : memoryCost ((certificates false).prog d₇)
      (memoryState (Backend.frontier certificates) x₇) = 0 := rfl
  have hw₀ : (certificates false).work d₀
      (memoryState (Backend.frontier certificates) x₀) = 0 := rfl
  have hw₇ : (certificates false).work d₇
      (memoryState (Backend.frontier certificates) x₇) = 0 := rfl
  have hn₀' : n₀ ≤ Backend.factor certificates := by
    simpa only [hc₀, hw₀, Nat.zero_add, Nat.mul_one] using hn₀
  have hn₇' : n₇ ≤ Backend.factor certificates := by
    simpa only [hc₇, hw₇, Nat.zero_add, Nat.mul_one] using hn₇
  refine ⟨Backend.registers certificates, Backend.code certificates false,
    Backend.factor certificates,
    (fun j => Backend.tmp certificates false
      (Fin.castAdd ((certificates false).realizes.scratchSize + 1) j)),
    x₀, y₀, x₇, y₇, hx₀, hx₇, ⟨n₀, hn₀', he₀⟩, ?_,
    congrArg Memory.State.mem hm₀, ⟨n₇, hn₇', he₇⟩, ?_, congrArg Memory.State.mem hm₇⟩
  · intro j
    have h := ho₀ j
    change _ = counts (0, 0) j at h
    fin_cases j <;> exact h
  · intro j
    have h := ho₇ j
    change _ = counts (7, 7) j at h
    fin_cases j <;> exact h

-- The full frame recovers every live source coordinate, including resident layout words.
example {w : ℕ} (d : Input) {x : Data (Backend.registers certificates)} (hx : x.Bounded w)
    (hin : x.regs ∘ Backend.src certificates false = d) :
    ∃ y n, Exec w (Backend.code certificates false) x y n ∧
      (∀ j : Fin 5, y.regs (Backend.src certificates false j) =
        x.regs (Backend.src certificates false j)) := by
  obtain ⟨y, n, he, -, -, -, -, hf⟩ :=
    Backend.exists_exec_live certificates false d hx hin trivial (by trivial)
  refine ⟨y, n, he, fun j => hf _ (Backend.src_ne_frontier certificates false j) ?_⟩
  intro a
  exact (Backend.src_ne_tmp certificates false false j a).symm

-- The larger result retains the same frame; its absent answer is represented by two zero words.
example {w : ℕ} (d : Input) {x : Data (Backend.registers certificates)} (hx : x.Bounded w)
    (hin : x.regs ∘ Backend.src certificates true = d) :
    ∃ y n, Exec w (Backend.code certificates true) x y n ∧ y.mem = x.mem := by
  obtain ⟨y, n, he, -, hm, -, -, -⟩ :=
    Backend.exists_exec_live certificates true d hx hin trivial (by trivial)
  exact ⟨y, n, he, congrArg Memory.State.mem hm⟩

/-- A genuine memory-reading provider, as used by raw-entry layout/counter consumers. -/
noncomputable def sizeCertificate (_ : Unit) : Certificate .exact :=
  Certificate.ofRealizes MemoryStack.realizes_size

-- The live rule also runs a real query and retains all resident layout words.
example {w : ℕ} (L : Stack.Memory.Layout)
    {x : Data (Backend.registers sizeCertificate)} (hx : x.Bounded w)
    (hin : x.regs ∘ Backend.src sizeCertificate () = MemoryStack.layoutWords L)
    (haddr : L.count.base < x.regs (Backend.frontier sizeCertificate)) :
    ∃ y n, Exec w (Backend.code sizeCertificate ()) x y n ∧ y.mem = x.mem ∧
      ∀ j : Fin 4, y.regs (Backend.src sizeCertificate () j) =
        x.regs (Backend.src sizeCertificate () j) := by
  have hv : (Memory.spec w).ValidHistory (memoryState (Backend.frontier sizeCertificate) x)
      ((Memory.spec w).clientHistory (memoryState (Backend.frontier sizeCertificate) x)
        ((sizeCertificate ()).prog L)) := by
    exact ⟨haddr, trivial⟩
  obtain ⟨y, n, he, -, hm, -, -, hf⟩ :=
    Backend.exists_exec_live sizeCertificate () L hx hin trivial hv
  refine ⟨y, n, he, congrArg Memory.State.mem hm, fun j =>
    hf _ (Backend.src_ne_frontier sizeCertificate () j) ?_⟩
  intro a
  exact (Backend.src_ne_tmp sizeCertificate () () j a).symm

section Metadata

variable {B : Basis} {ι ι' : Type} [Fintype ι] [Fintype ι']
  {D : StateTransitionSpec.{0, 0, 0}} {C : ι → Certificate B}

-- Adding a fixed family preserves dependent method arguments, results and observations.
example (S : Backend D C) (extra : ι' → Certificate B) (o : D.Op)
    (a : (C (S.tag o)).Res) : (S.extend extra).answer o a = S.answer o a := rfl

-- This is the extended-bank bound pattern needed by the heap's actual bound_extend caller.
example {w : ℕ} (S : Backend D C) (extra : ι' → Certificate B)
    {R : Refinement D (Memory.spec w)} (hS : S.Implements R)
    {upper : D.State → D.Op → ℕ} (A : R.Amortized Memory.charge upper (fun _ => 0))
    (c : ℕ) (hw : ∀ {e} o, R.inv e → D.valid (R.abs e) o →
      (C (S.tag o)).work (S.arg o) e ≤ c) :
    Bound (Backend.implementation (hS.extend extra)) id
      (fun s o => Backend.factor (Sum.elim C extra) * (upper s o + c + 1)) :=
  Backend.bound (hS.extend extra) A c (fun o hi hv => hw o hi hv)

-- Preparation is the identity only when the selected method's actual words are live.
example (S : Backend D C) (o : D.Op) (x : Data (Backend.registers C))
    (hin : x.regs ∘ Backend.src C (S.tag o) = (C (S.tag o)).input (S.arg o)) :
    S.prepare o x = x :=
  Backend.install_eq_self C (S.tag o) (S.arg o) x hin

-- A real live-input body execution enters the existing operation relation with its decoder.
example (S : Backend D C) (w : ℕ) (o : D.Op) (a : D.Result o)
    (x y : Data (Backend.registers C)) (n : ℕ)
    (hin : x.regs ∘ Backend.src C (S.tag o) = (C (S.tag o)).input (S.arg o))
    (he : Exec w (Backend.code C (S.tag o)) x y n)
    (hout : ∃ b, a = S.answer o b ∧ ∀ j,
      y.regs (Backend.tmp C (S.tag o)
        (Fin.castAdd ((C (S.tag o)).realizes.scratchSize + 1) j)) =
          (C (S.tag o)).output b j) :
    S.exec w x o a y n := by
  have hp : S.prepare o x = x := Backend.install_eq_self C (S.tag o) (S.arg o) x hin
  exact (S.exec_iff w x y o a n).mpr ⟨by simpa only [hp] using he, hout⟩

end Metadata

end Cslib.WordRAM.Realization.Tests.BackendLive

end WordRAMRealizationBackendLiveSection

/-! ## WordRAMMemoryBackend -/

section WordRAMMemoryBackendSection

/-! The operation-level backend composes through the existing generic semantics. These examples
exercise reply-dependent addresses, full-memory retention, body-only costs and zero-width empty
allocation. Argument delivery and client control are not charged by this backend. -/

open Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

namespace CslibFrontierTests.WordRAMMemoryBackend

open MemoryBackend

-- These equalities compute from the supplied data through the generic backend. They could not
-- follow from the classically selected witness of an otherwise identical existential proof.


example (a : ℕ) : body (.read a) =
    .op (.load ⟨3, by rw [registers_eq]; decide⟩ ⟨1, by rw [registers_eq]; decide⟩) := rfl

example (a v : ℕ) : body (.write a v) =
    .op (.store ⟨1, by rw [registers_eq]; decide⟩ ⟨2, by rw [registers_eq]; decide⟩) := rfl

-- The backend plugs into the existing semantic module projection without changing that API.
noncomputable example {D : StateTransitionSpec} (w : ℕ)
    (M : DataStructure.Module D (Memory.spec w)) :
    StateTransitionImpl D (fun x o a y ts => DataStructure.Executes (exec w)
      (M.methods o) x a y ts) := M.realize (implementation w)

-- Every actual native execution from the prepared state has the specified typed result and
-- full-memory post-state, even when that execution was not obtained from `total`.
example {w n : ℕ} {s : Memory.State} {x y : Data registers} {o : Memory.Op}
    (hr : memoryState frontier x = s ∧ x.Bounded w) (hv : Memory.valid w s o)
    (he : Exec w (body o) (prepare o x) y n) :
    result o y = (Memory.step s o).2 ∧ memoryState frontier y = (Memory.step s o).1 ∧
      n ≤ factor * (Memory.charge s o + 1) := by
  have hr' := (rep_iff w s x).mpr hr
  have he' := (exec_iff w x y o (result o y) n).mpr ⟨he, rfl⟩
  obtain ⟨ha, hs⟩ := (implementation w).correct_ofFn hr' hv he'
  exact ⟨ha, ((rep_iff w _ _).mp hs).1, instruction_bound w hr' hv he'⟩

private def client : Memory.Prog ℕ := do
  let base ← Memory.alloc 2
  Memory.write base 7
  Memory.read base

private noncomputable def initial : Data registers := ⟨fun _ => 3, fun _ => 9⟩

private theorem initial_bounded : initial.Bounded 4 := by
  constructor
  · intro i; change Fits 4 3; decide
  · intro a; change Fits 4 9; decide

private theorem initial_valid :
    (Memory.spec 4).ValidHistory (memoryState frontier initial)
      ((Memory.spec 4).clientHistory (memoryState frontier initial) client) := by
  change Fits 4 (3 + 2) ∧ (3 < 3 + 2 ∧ Fits 4 7) ∧ 3 < 3 + 2 ∧ True
  decide

-- Allocation's answer determines both later query addresses. The backend retains inaccessible
-- cells as well as the frontier, and exposes the actual three native instruction-count traces.
example : ∃ y ts, DataStructure.Executes (exec 4) client initial 7 y ts ∧
    (memoryState frontier y).frontier = 5 ∧ y.mem 3 = 7 ∧ y.mem 10 = 9 ∧
    DataStructure.total id ts ≤ 32 := by
  have hr := (rep_iff 4 _ initial).mpr ⟨rfl, initial_bounded⟩
  obtain ⟨y, ts, he, hy⟩ := (implementation 4).exists_executes client hr initial_valid
  have hb := DataStructure.Bound.client (instruction_bound 4) hr initial_valid he
  obtain ⟨hm, _⟩ := (rep_iff 4 _ y).mp hy
  refine ⟨y, ts, he, ?_, ?_, ?_, ?_⟩
  · exact congrArg Memory.State.frontier hm
  · exact congrArg (fun s : Memory.State => s.mem 3) hm
  · change (memoryState frontier y).mem 10 = 9
    have hc := congrArg (fun s : Memory.State => s.mem 10) hm
    simpa [StateTransitionSpec.clientState, StateTransitionSpec.runClient, client,
      Memory.step, memoryState, initial, clear, Block.Owns] using hc
  · change DataStructure.total id ts ≤ factor * 4 + (factor * 2 + (factor * 2 + 0)) at hb
    rw [factor_eq] at hb
    omega

private noncomputable def zeroState : Data registers := ⟨fun _ => 0, fun _ => 0⟩

private theorem zero_rep :
    (implementation 0).rep (memoryState frontier zeroState) zeroState := by
  apply (rep_iff 0 _ _).mpr
  refine ⟨rfl, ?_, ?_⟩ <;> intro i <;> exact fits_zero 0

-- Empty allocations remain valid at width zero, for both static allocation bodies.
example : ∃ y n, exec 0 zeroState (.alloc 0) 0 y n ∧
    memoryState frontier y = memoryState frontier zeroState := by
  obtain ⟨a, y, n, he⟩ := (implementation 0).total (.alloc 0) zero_rep (fits_zero 0)
  obtain ⟨ha, hr⟩ := (implementation 0).correct_ofFn (o := .alloc 0) zero_rep (fits_zero 0) he
  change a = 0 at ha
  subst a
  refine ⟨y, n, he, ?_⟩
  exact ((rep_iff 0 _ _).mp hr).1.trans (by
    apply Memory.State.ext
    · simp [Memory.step]
    · rfl)

example : ∃ y n, exec 0 zeroState (.allocDirty 0) 0 y n ∧
    memoryState frontier y = memoryState frontier zeroState := by
  obtain ⟨a, y, n, he⟩ := (implementation 0).total (.allocDirty 0) zero_rep (fits_zero 0)
  obtain ⟨ha, hr⟩ := (implementation 0).correct_ofFn (o := .allocDirty 0) zero_rep (fits_zero 0) he
  change a = 0 at ha
  subst a
  exact ⟨y, n, he, ((rep_iff 0 _ _).mp hr).1⟩

-- The four bodies are invariant under delivered argument values.

end CslibFrontierTests.WordRAMMemoryBackend

end WordRAMMemoryBackendSection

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
example : ∃ r C, ∃ (code : Code .exact r) (x y : Data r),
    ExecWithin 4 code x y (C * 14) ∧ y.mem 3 = 15 ∧ y.mem 10 = 7 := by
  obtain ⟨n, C, emit, he⟩ := realizes_push
  let x := packed (t := 0 + n + 1) (pushWords (L, 15)) empty
  obtain ⟨hi, hd, hf, hs⟩ := layout 5 (0 + n + 1)
  have hx : x.Bounded 4 := packed_bounded (by intro i; fin_cases i <;> decide) empty_wf
  have hin := packed_input (t := 0 + n + 1) (pushWords (L, 15)) empty
  have hm := packed_state (t := 0 + n + 1) (pushWords (L, 15)) empty
  have hsafe : L.Valid 4 L.items.length ∧ Stack.Memory.Inv L (memoryState front x) ∧
      (memoryState front x).mem L.count.base < L.items.length := by
    rw [hm]
    exact ⟨valid_layout, empty_inv, by decide⟩
  have hv : (Memory.spec 4).ValidHistory (memoryState front x)
      ((Memory.spec 4).clientHistory (memoryState front x) (Stack.Memory.push L 15)) := by
    rw [hm]
    decide
  obtain ⟨y, hy, hmem, _, _⟩ := (he front src tmp hi hd hf hs).2 4 (L, 15) x hx hin hsafe hv
  rw [hm] at hy hmem
  refine ⟨_, C, emit front src tmp, x, y, hy, ?_, ?_⟩
  · exact congrArg (fun s : Memory.State => s.mem 3) hmem
  · exact congrArg (fun s : Memory.State => s.mem 10) hmem

-- One native pop body handles both actual branches. The positive branch returns the maximum
-- word as (tag=1,payload=15), while the empty branch returns (0,0).
example : ∃ r C, ∃ (code : Code .exact r) (x y x₀ y₀ : Data r) (tag payload : Fin r),
    ExecWithin 4 code x y (C * 23) ∧ y.regs tag = 1 ∧ y.regs payload = 15 ∧
      y.mem 2 = 0 ∧ y.mem 10 = 7 ∧ ExecWithin 4 code x₀ y₀ (C * 21) ∧
      y₀.regs tag = 0 ∧ y₀.regs payload = 0 ∧ y₀.mem 10 = 7 := by
  obtain ⟨n, C, emit, he⟩ := realizes_pop
  let x := packed (t := 2 + n + 1) (layoutWords L) singleton
  obtain ⟨hi, hd, hf, hs⟩ := layout 4 (2 + n + 1)
  have hx : x.Bounded 4 := packed_bounded (by intro i; fin_cases i <;> decide) singleton_wf
  have hin := packed_input (t := 2 + n + 1) (layoutWords L) singleton
  have hm := packed_state (t := 2 + n + 1) (layoutWords L) singleton
  have hsafe : L.Valid 4 L.items.length ∧ Stack.Memory.Inv L (memoryState front x) := by
    rw [hm]
    exact ⟨valid_layout, singleton_inv⟩
  have hv : (Memory.spec 4).ValidHistory (memoryState front x)
      ((Memory.spec 4).clientHistory (memoryState front x) (Stack.Memory.pop L)) := by
    rw [hm]
    decide
  obtain ⟨y, hy, hmem, hout, _⟩ := (he front src tmp hi hd hf hs).2 4 L x hx hin hsafe hv
  rw [hm] at hy hmem hout
  let x₀ := packed (t := 2 + n + 1) (layoutWords L) empty
  have hx₀ : x₀.Bounded 4 := packed_bounded (by intro i; fin_cases i <;> decide) empty_wf
  have hin₀ := packed_input (t := 2 + n + 1) (layoutWords L) empty
  have hm₀ := packed_state (t := 2 + n + 1) (layoutWords L) empty
  have hsafe₀ : L.Valid 4 L.items.length ∧ Stack.Memory.Inv L (memoryState front x₀) := by
    rw [hm₀]
    exact ⟨valid_layout, empty_inv⟩
  have hv₀ : (Memory.spec 4).ValidHistory (memoryState front x₀)
      ((Memory.spec 4).clientHistory (memoryState front x₀) (Stack.Memory.pop L)) := by
    rw [hm₀]
    decide
  obtain ⟨y₀, hy₀, hmem₀, hout₀, _⟩ :=
    (he front src tmp hi hd hf hs).2 4 L x₀ hx₀ hin₀ hsafe₀ hv₀
  rw [hm₀] at hy₀ hmem₀ hout₀
  refine ⟨_, C, emit front src tmp, x, y, x₀, y₀, tmp (Fin.castAdd (n + 1) 0),
    tmp (Fin.castAdd (n + 1) 1), hy, hout 0, hout 1, ?_, ?_, hy₀, hout₀ 0, hout₀ 1, ?_⟩
  · exact congrArg (fun s : Memory.State => s.mem 2) hmem
  · exact congrArg (fun s : Memory.State => s.mem 10) hmem
  · exact congrArg (fun s : Memory.State => s.mem 10) hmem₀

-- The empty path is semantically none and uses a valid, non-vacuous layout and memory state.
example : (Memory.spec 4).clientResult empty (Stack.Memory.pop L) = none := by decide

example : optionWords (some 15) = ![1, 15] ∧ Fits 4 15 ∧ ¬Fits 4 (15 + 1) := by decide

end CslibFrontierTests.WordRAMMemoryStack

end WordRAMMemoryStackSection

/-! ## WordRAMRealizationLocal -/

section WordRAMRealizationLocalSection

/-!
# A concrete local ADT realized through the memory kernel

A read-only cell has natural-number state and one unit-indexed operation returning its state.
Its local representation owns exactly address zero. This client supplies the existing
`SubroutineBase` initialization, boundedness, locality and ABI obligations, then obtains the
native method execution from `Realizes.toStateTransitionImpl`. It does not supply an independent
execution proof for the method.
-/

namespace CslibFrontierTests.WordRAMRealizationLocal

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

private abbrev cell : StateTransitionSpec :=
  StateTransitionSpec.ofFn (State := ℕ) (Op := Unit) (Result := fun _ => ℕ)
    (fun s _ => (s, s)) (fun _ _ => True)

private def cellModule (w : ℕ) : Module cell (Memory.spec w) :=
  Module.ofFn (methods := fun _ => Memory.read 0)
    (rep := fun s e => e.mem 0 = s ∧ e.frontier = 1)
    (valid := by
      intro s e o hr _
      change 0 < e.frontier ∧ True
      exact ⟨by omega, trivial⟩)
    (correct := by
      intro s e o hr _
      change e.mem 0 = s ∧ (e.mem 0 = s ∧ e.frontier = 1)
      exact ⟨hr.1, hr⟩)

private def input : Unit ↪ (Fin 1 → ℕ) where
  toFun _ _ := 0
  inj' := fun _ _ _ => Subsingleton.elim _ _

private abbrev word : ℕ ↪ (Fin 1 → ℕ) :=
  Equiv.toEmbedding (Equiv.symm (Equiv.funUnique (Fin 1) ℕ))

private def output : cell.Label ↪ (Fin 1 → ℕ) where
  toFun a := word a.2
  inj' := by
    rintro ⟨o, a⟩ ⟨o', a'⟩ h
    cases o
    cases o'
    have ha := congrFun h 0
    change a = a' at ha
    cases ha
    rfl

private def method (o : Unit) : Memory.Prog cell.Label := do
  let a ← Memory.read 0
  pure ⟨o, a⟩

private theorem realized :
    Realizes .exact method input output (fun _ _ _ => True) (fun _ _ => 0) :=
  (Realizes.read (B := .exact) input 0).result (fun o a => (⟨o, a⟩ : cell.Label))
    (fun _ _ => rfl)

private noncomputable def registers : ℕ := realized.scratchSize + 8

private noncomputable def reg (i : Fin 8) : Fin registers :=
  ⟨i.val, by have := i.isLt; unfold registers; omega⟩

private noncomputable def src : Fin 1 → Fin registers := fun _ => reg 0

private noncomputable def scratch : Fin (1 + realized.scratchSize + 1) → Fin registers :=
  fun i => ⟨6 + i.val, by have := i.isLt; unfold registers; omega⟩

private theorem scratch_injective : Function.Injective scratch := by
  intro i j hij
  apply Fin.ext
  have hval := congrArg Fin.val hij
  change 6 + i.val = 6 + j.val at hval
  omega

private theorem src_scratch (i : Fin 1) (j : Fin (1 + realized.scratchSize + 1)) :
    src i ≠ scratch j := by
  intro hij
  have hval := congrArg Fin.val hij
  change 0 = 6 + j.val at hval
  omega

private theorem scratch_frontier (j : Fin (1 + realized.scratchSize + 1)) :
    scratch j ≠ reg 1 := by
  intro hj
  have hval := congrArg Fin.val hj
  change 6 + j.val = 1 at hval
  omega

private theorem src_frontier (i : Fin 1) : src i ≠ reg 1 := by
  intro hi
  have hval := congrArg Fin.val hi
  change 0 = 1 at hval
  omega

private noncomputable def program : SubroutineCode .exact registers 0 where
  allocSpan := .seq (.op (.copy (reg 2) (reg 1))) (.op (.const (reg 1) 1))
  initSetup := .op (.copy (reg 2) (reg 2))
  code := realized.code (reg 1) src scratch
  frontierReg := reg 1
  baseReg := reg 2
  initParams := Fin.elim0
  curReg := reg 3
  zeroReg := reg 4
  oneReg := reg 5
  incCur := .exactBin .add (reg 3) (reg 3) (reg 5)
  input := fun i => decide (i = reg 0)
  output := scratch 0

private noncomputable def cellBase (w : ℕ) (h1 : Fits w 1) :
    SubroutineBase program cell.Result cell.valid w 0 Fin.elim0 0 where
  space := 1
  spanTime := 2
  setupTime := 1
  initPotential := 0
  charge _ _ := 2 * realized.factor
  rep s x := x.Bounded w ∧ x.mem 0 = s ∧ x.regs (reg 1) = 1
  potential _ := 0
  encode _ _ := 0
  argMatch _ regs := regs (reg 0) = 0
  decode _ regs := some (regs (scratch 0))
  bounded hr := hr.1
  arguments_fit _ _ _ _ := fits_zero w
  encode_matches _ _ := by simp [program]
  rep_supported := by
    intro s x x' hregs hmem hx' hr
    refine ⟨hx', ?_, ?_⟩
    · exact (hmem 0 (by simp [Block.mem_footprint, Block.Owns])).trans hr.2.1
    · exact (hregs (reg 1) (by simp [program, reg])).trans hr.2.2
  potential_supported _ _ _ := rfl
  clear_nodup := by simp [program, reg]
  params_not_clear j := Fin.elim0 j
  incCur_eval := by
    intro x ho hfit
    change x.regs (reg 5) = 1 at ho
    change Fits w (x.regs (reg 3) + 1) at hfit
    change (Op.exactBin .add (reg 3) (reg 3) (reg 5)).eval w x =
      some (x.set (reg 3) (x.regs (reg 3) + 1))
    rw [Op.eval_exactBin, ho]
    exact Data.put_of_fits hfit
  span_exec := by
    intro x hx hfront _
    change x.regs (reg 1) = 0 at hfront
    let a := x.set (reg 2) (x.regs (reg 1))
    let y := a.set (reg 1) 1
    have hcopy : ExecWithin (B := .exact) w (.op (.copy (reg 2) (reg 1))) x a 1 :=
      ExecWithin.copy
    have hconst : ExecWithin (B := .exact) w (.op (.const (reg 1) 1)) a y 1 :=
      ExecWithin.const h1
    refine ⟨y, hcopy.seq hconst, rfl, ?_, ?_, fun j => Fin.elim0 j⟩
    · simpa [program, y, a, Data.set, reg] using hfront
    · simp [program, y, Data.set]
  setup_exec := by
    intro x hx _ hfront _ hzero
    have he : ExecWithin (B := .exact) w (.op (.copy (reg 2) (reg 2))) x x 1 :=
      ExecWithin.copy_self
    exact ⟨x, he, hfront, ⟨hx, hzero 0 (by simp [Block.mem_footprint, Block.Owns]), hfront⟩,
      le_rfl, Modifies.refl _ _⟩

private noncomputable def implementation (w : ℕ) (h1 : Fits w 1) :
    DataStructure.WordRAM.StateTransitionImpl program cell w 0 Fin.elim0 0 := by
  refine Realizes.toStateTransitionImpl (cellModule w) realized (reg 1) src scratch
    scratch_injective src_scratch scratch_frontier src_frontier (cellBase w h1) rfl
    ?_ ?_ ?_ ?_ ?_
  · intro s x o hr _ ha
    refine ⟨?_, trivial, hr.2⟩
    funext i
    exact ha
  · intro o a regs hout
    have h0 := hout 0
    change regs (scratch 0) = a at h0
    exact congrArg some h0
  · intro s s' x y o a _ _ _ _ hrep hy _
    exact ⟨hy, hrep⟩
  · intro s e o _ _
    exact Modifies.refl _ _
  · intro s s' x y o a _ _ _ _ _ _ _
    change realized.factor * (1 + 0 + 1) + 0 ≤ 2 * realized.factor + 0
    omega

private noncomputable def fixture : Data registers :=
  ⟨fun i => if i = reg 1 then 1 else 0, fun a => if a = 0 then 7 else 9⟩

-- The resulting native ADT returns a nonzero stored word and preserves unowned dirty memory.
example :
    ∃ y n, Exec 4 program.code fixture y n ∧
      y.regs (scratch 0) = 7 ∧ y.mem 0 = 7 ∧ y.mem 100 = 9 ∧
      n ≤ 2 * realized.factor := by
  let I := implementation 4 (by norm_num [Fits])
  have hb : fixture.Bounded 4 := by
    constructor
    · intro i
      change Fits 4 (if i = reg 1 then 1 else 0)
      split_ifs <;> norm_num [Fits]
    · intro a
      change Fits 4 (if a = 0 then 7 else 9)
      split_ifs <;> norm_num [Fits]
  have hr : I.rep 7 fixture := by
    refine ⟨hb, rfl, ?_⟩
    simp [fixture]
  have ha : I.argMatch () fixture.regs := by
    change fixture.regs (reg 0) = 0
    simp [fixture, reg]
  obtain ⟨y, s', a, n, he, hs, hd, hy, hm, hn⟩ := I.step_exec () hr trivial ha
  have hstep := (cell.step_iff_stepFn 7 () s' a).mp hs
  change (s', a) = (7, 7) at hstep
  have hstate : s' = 7 := congrArg Prod.fst hstep
  have hanswer : a = 7 := congrArg Prod.snd hstep
  subst s'
  subst a
  change some (y.regs (scratch 0)) = some 7 at hd
  change y.Bounded 4 ∧ y.mem 0 = 7 ∧ y.regs (reg 1) = 1 at hy
  change n + 0 ≤ 2 * realized.factor + 0 at hn
  have hout : y.regs (scratch 0) = 7 := Option.some.inj hd
  have houtside := hm 100 (by
    change 100 ∉ (Block.mk 0 1).footprint
    simp [Block.mem_footprint, Block.Owns])
  exact ⟨y, n, he, hout, hy.2.1, houtside, hn⟩

-- The full existing initialization API is inhabited, including clearing an initially dirty cell.
example :
    ∃ y, ExecWithin 4 program.initClear
      (⟨fun _ => 0, fun _ => 9⟩ : Data registers) y 13 ∧
      (implementation 4 (by norm_num [Fits])).rep 0 y ∧ y.mem 100 = 9 := by
  let I := implementation 4 (by norm_num [Fits])
  let x : Data registers := ⟨fun _ => 0, fun _ => 9⟩
  have hx : x.Bounded 4 := ⟨fun _ => fits_zero 4, fun _ => by norm_num [Fits]⟩
  obtain ⟨y, he, _, hr, _, hm⟩ := I.initClear_exec hx rfl (fun j => Fin.elim0 j)
  exact ⟨y, he, hr, hm 100 (by
    change 100 ∉ (Block.mk 0 1).footprint
    simp [Block.mem_footprint, Block.Owns])⟩

end CslibFrontierTests.WordRAMRealizationLocal

end WordRAMRealizationLocalSection
