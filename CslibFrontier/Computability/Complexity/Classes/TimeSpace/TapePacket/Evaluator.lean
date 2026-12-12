/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.TapePacket.Budget
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.TapePacket.Round
import CslibFrontier.Foundations.Data.Nat.CeilDiv

/-!
# Recursive simulation with a limited stack of calls

This original evaluator for writable tapes uses three registers. At epoch zero it queries
the initial tape. Later epochs reconstruct only the cell currently being requested.
A suspended call reserves `w` units and a pending packet additionally reserves `n`
units for its description. The guard skips a call that cannot reserve its charge.
`Kernel.simulate_eq` proves exact execution for every initial tape with a sufficient
allowance. The intermediate proofs apply even to dirty registers.

The charges normalize constant factors for the controller, tape count and dimension.
These are semantics of register operations with guarded recursive calls. The cost of
implementing the local finite functions on a binary multitape machine is separate.
-/

public section

namespace Cslib.TapePacket

namespace Kernel

variable {ι Q F : Type} [Field F] {d L n b w m k R e u : ℕ}
  (C : Kernel ι Q F d L n b w m k)

private abbrev Call (F : Type) (m : ℕ) := ℕ → F → Bank F m → Bank F m

private def direct (v : Fin m → F) : F → Bank F m → Bank F m :=
  fun c r => { r with dst := fun j => r.dst j + c * v j }

private def reserve (cost : ℕ) (child : Call F m) (credit : ℕ) :
    F → Bank F m → Bank F m :=
  if cost ≤ credit then child (credit - cost) else fun _ r => r

private def Fits (R w n e : ℕ) (v : Option ℕ) (u : ℕ) : Prop :=
  ∀ ⦃h g⦄, Descent R e v h g → h * w + g * n ≤ u

private theorem reserve_adds {v : Option ℕ} {cost : ℕ} {p : Call F m} {x : Fin m → F}
    (h : ∀ ⦃i j⦄, Descent R e v i j → i * w + j * n + cost ≤ u)
    (hp : ∀ t, Fits R w n e v t → Adds (p t) x) : Adds (reserve cost p u) x := by
  have hc : cost ≤ u := by simpa using h (.stop _ _)
  rw [reserve, ite_eq_left hc]
  exact hp _ fun _ _ q => Nat.le_sub_of_add_le (h q)

-- Each field is a query procedure. In particular, no array of earlier answers is an input.
private structure Queries (ι F : Type) (d m : ℕ) where
  start : Call F m
  cell : ι → (Fin d → ℤ) → Fin m → Call F m

private structure Correct (R e : ℕ) (A : Queries ι F d m) (s : Snapshot ι d Q) : Prop where
  start : ∀ u, Fits R w n e (some 0) u → Adds (A.start u) (C.word (History.start L s.state))
  cell : ∀ i x j u, Fits R w n e none u → Adds (A.cell i x j u) (bitAt j (s.tape i x))

variable [Fintype ι] [Fintype Q] [DecidableEq ι] [DecidableEq Q]

private noncomputable def history (A : Queries ι F d m) (cap : ℕ) : ℕ → Call F m
  | 0 => A.start
  | r + 1 => fun u => C.round cap (reserve w (history A cap r) u)
      (fun i x j => reserve (w + n) (A.cell i x j) u)

private def trace (s : Snapshot ι d Q) (cap r : ℕ) : History ι Q L :=
  run (fun v => C.machine.pos (C.machine.control v)) (C.machine.push cap)
    (History.start L s.state) s.tape (r * (n * b))

private theorem history_adds {A : Queries ι F d m} {s : Snapshot ι d Q}
    (h : C.Correct R e A s) (cap r u : ℕ) (hu : Fits R w n e (some r) u) :
    Adds (C.history A cap r u) (C.word (C.trace s cap r)) := by
  induction r generalizing u with
  | zero =>
    rw [history, trace, Nat.zero_mul, run]
    exact h.start _ hu
  | succ r ih =>
    have eq (t : ℕ) : run (fun v => C.machine.pos (C.machine.control v))
          (C.machine.push cap) (History.start L s.state) s.tape (r * (n * b) + t) =
        run (fun v => C.machine.pos (C.machine.control v)) (C.machine.push cap)
          (C.trace s cap r) s.tape t := by
      induction t with
      | zero => rfl
      | succ t hi => rw [← Nat.add_assoc, run, run, hi]
    rw [history, trace, Nat.succ_mul r, eq]
    apply C.round_adds
    · refine reserve_adds (fun i j p => ?_) ih
      have := hu (.previous p)
      rw [Nat.succ_mul] at this
      omega
    · intro i x j
      refine reserve_adds (fun a c p => ?_) (h.cell i x j)
      have := hu (.fetch p)
      rw [Nat.succ_mul, Nat.succ_mul] at this
      omega

-- A new history and a new cell have a common dependency on the completed epoch.
private noncomputable def advance (R cap : ℕ) (A : Queries ι F d m) : Queries ι F d m where
  start u := C.checkpoint (fun h _ => C.word (History.start L (C.machine.control h)))
    (reserve w (C.history A cap R) u) (fun j => direct (bitAt j false))
  cell i x j u := C.checkpoint (fun h a => bitAt j (C.machine.patch h i x a))
    (reserve w (C.history A cap R) u) (fun l => reserve w (A.cell i x l) u)

private theorem advance_correct {A : Queries ι F d m} {s : Snapshot ι d Q}
    (h : C.Correct R e A s) (cap : ℕ) (hR : L ≤ R * (n * b)) :
    C.Correct R (e + 1) (C.advance R cap A) (C.machine.step^[min cap L] s) := by
  have eq : Snapshot.mk (C.machine.control (C.trace s cap R))
      (fun i x => C.machine.patch (C.trace s cap R) i x (s.tape i x)) =
      C.machine.step^[min cap L] s := by
    have ht := C.machine.run_start cap L s (R * (n * b))
    rw [min_eq_right ((min_le_right cap L).trans hR)] at ht
    exact ht
  rw [← eq]
  constructor
  · intro u hu
    refine C.checkpoint_adds (fun a _ => C.word (History.start L (C.machine.control a)))
      (prev := reserve w (C.history A cap R) u) (old := fun j => direct (bitAt j false))
      (a := C.trace s cap R) (x := false) ?_ (fun _ _ _ => rfl)
    refine reserve_adds (fun i j p => ?_) (C.history_adds h cap R)
    have := hu (.start p)
    rw [Nat.succ_mul] at this
    omega
  · intro i x j u hu
    refine C.checkpoint_adds (fun a b => bitAt j (C.machine.patch a i x b))
      (prev := reserve w (C.history A cap R) u) (old := fun l => reserve w (A.cell i x l) u)
      (a := C.trace s cap R) (x := s.tape i x) ?_ ?_
    · refine reserve_adds (fun a c p => ?_) (C.history_adds h cap R)
      have := hu (.replay p)
      rw [Nat.succ_mul] at this
      omega
    · intro l
      refine reserve_adds (fun a c p => ?_) (h.cell i x l)
      have := hu (.carry p)
      rw [Nat.succ_mul] at this
      omega

private noncomputable def epochs (R T : ℕ) (s : Snapshot ι d Q) : ℕ → Queries ι F d m
  | 0 => ⟨fun _ => direct (C.word (History.start L s.state)),
      fun i x j _ => direct (bitAt j (s.tape i x))⟩
  | e + 1 => C.advance R (T - e * L) (epochs R T s e)

private theorem epochs_correct (R T : ℕ) (s : Snapshot ι d Q) (e : ℕ)
    (hR : L ≤ R * (n * b)) :
    C.Correct R e (C.epochs R T s e) (C.machine.step^[min T (e * L)] s) := by
  induction e with
  | zero =>
    rw [Nat.zero_mul, Nat.min_zero, Function.iterate_zero_apply, epochs]
    exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  | succ e ih =>
    rw [epochs, Nat.succ_mul, show min T (e * L + L) = min (T - e * L) L + min T (e * L)
      by omega, Function.iterate_add_apply]
    exact C.advance_correct ih _ hR

-- Observe just one clean destination at a time. The other registers may be reused.
private def extract (f : F → Bank F m → Bank F m) : Fin m → F :=
  (f 1 ⟨0, 0, 0⟩).dst

private theorem extract_eq {f : F → Bank F m → Bank F m} {v : Fin m → F}
    (h : Adds f v) : extract f = v := by
  simp [extract, h _ _]

private def initialCode : Q ↪ (Fin m → F) :=
  ⟨fun q => C.word (History.start L q), fun x y h => by
      have eq : History.start (ι := ι) L x = History.start L y :=
        C.code.injective (funext fun j => C.layout.grid.injective (congrFun h j))
      exact congrArg History.initial eq⟩

/-- Recover the final control and provide random access to any bit of the final tapes.
The control and each cell are independent top-level calls, never a materialized tape.
The fallback is only used on malformed output if the stack allowance is too small. -/
noncomputable def simulate (R T e u : ℕ) (s : Snapshot ι d Q) : Snapshot ι d Q :=
  open Classical in
  let A := C.epochs R T s e
  ⟨Function.extend C.initialCode id (fun _ => s.state) (extract (A.start u)),
    fun i x => decide (extract (A.cell i x C.single.1 u) C.single.1 = 1)⟩

private theorem fits_boundary {v : Option ℕ} (hv : v.getD 0 = 0)
    (hu : e * (R + 1) * w + e * n ≤ u) : Fits R w n e v u := by
  intro i j p
  obtain ⟨hi, hj⟩ := p.bounds
  rw [hv] at hi hj
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ (show i ≤ e * (R + 1) by omega))
    (Nat.mul_le_mul_right _ (show j ≤ e by omega))).trans hu

/-- Pointwise execution theorem for the guarded register program. The epoch and
round counts may overshoot. Even if the final epoch is partial the result is at the
specified step, including every tape cell, for every possible initial input. -/
theorem simulate_eq (R T e u : ℕ) (s : Snapshot ι d Q) (hR : L ≤ R * (n * b))
    (he : T ≤ e * L) (hu : e * (R + 1) * w + e * n ≤ u) :
    C.simulate R T e u s = C.machine.step^[T] s := by
  have h := C.epochs_correct R T s e hR
  rw [min_eq_left he] at h
  let a := C.machine.step^[T] s
  have hs : extract ((C.epochs R T s e).start u) = C.initialCode a.state :=
    extract_eq (h.start u (fits_boundary rfl hu))
  have hb := fun i x => extract_eq (h.cell i x C.single.1 u (fits_boundary rfl hu))
  unfold simulate
  dsimp only
  rw [hs, C.initialCode.injective.extend_apply]
  classical
  suffices (fun i x => decide
      (extract ((C.epochs R T s e).cell i x C.single.1 u) C.single.1 = 1)) = a.tape by
    rw [this]
    rfl
  funext i x
  rw [hb]
  dsimp only [a]
  cases (C.machine.step^[T] s).tape i x <;> simp [bitAt]

end Kernel

end Cslib.TapePacket
