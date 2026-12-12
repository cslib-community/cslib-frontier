/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.FreshPair.Programs
public import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.OuterCell
import CslibFrontier.Probability.PMF.Expect

/-!
# Table-local oracle machines and the fresh-pair bound

`CslibFrontier.Crypto.Protocols.UC.Quantum.FreshPair.Programs` proves the fresh-pair bound
(eq. (4)) for a table-local family of closed programs (`TableLocal`), one per table of a uniform
oracle, run from a pure state (`expect_score_le`). This module derives it for whole runs of a
program against a closed machine that holds such a table, from a property of the machine's
activations alone, as `CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling` does for coupled
oracles.

**Gate-level table-locality.** `GatesTableLocal Val P q Y` is the open version of `TableLocal`: a
family `Y T` of closed programs, one per table, whose steps are the same for every table except
local queries and classical reads, at most `q` of them along every branch, and whose leaves form a
family of values satisfying `P`. A query applies a gate `U T` that is a local Kraus family at the
level of the gate (`IsLocalKraus` on its own wires), so renaming the wires keeps the relation
(`GatesTableLocal.simulate_wireMap`). It is closed under sequencing (`GatesTableLocal.bind`).
Placing a local gate on the register of a closed program, next to a reference, keeps it local
(`isLocalKraus_placed`, through the placement `placed` of a general matrix), so a family whose
leaves do not depend on the table is `TableLocal` (`GatesTableLocal.toTableLocal`).

**Table-local machines.** A closed machine is table-local (`QMachine.HandlerTableLocal`) when its
state is a table and a rest, its initial law draws the table uniformly and independently of the
rest, and each activation, from every table and rest, is gate-level table-local with at most
`cost q` queries and reads, returns a reply and a rest that do not depend on the table, and leaves
the table unchanged. A program run against such a machine never changes the table
(`QMachine.runFrom_table`), and its runs, with the table forgotten, are table-local
(`QMachine.tableLocal_runFrom`). So eq. (4) holds for the joint law of the program's output and the
machine's final state (`QMachine.runState_score_le`), from every state of the program's wires: a
mixed state is a mixture of pure ones (`expect_score_le_deviceState`).

**The outer cell.** The split bound of eq. (4) follows from the outer-cell test of
`CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.OuterCell` on the admissible
pairs of addresses, with the pair score `0` off them (`splitBound_of_outerCell`). This gives the
headline in the form used by the batch OT freshness bound
(`QMachine.runState_score_le_of_outerCell`).

## Main definitions

* `placed`: a matrix on some wires, placed on the register of a closed program next to a
  reference.
* `GatesTableLocal`: gate-level table-locality of a family of programs, one per table.
* `QMachine.HandlerTableLocal`: every activation of a closed machine holding a uniform table is
  gate-level table-local.

## Main results

* `isLocalKraus_placed`, `isLocalKraus_placedGate`: placement keeps a local Kraus family local.
* `GatesTableLocal.bind`, `GatesTableLocal.map`, `GatesTableLocal.mono_post`,
  `GatesTableLocal.simulate_wireMap`, `GatesTableLocal.toTableLocal`: the API of gate-level
  table-locality.
* `QMachine.gatesTableLocal_runFrom`, `QMachine.tableLocal_runFrom`: a program run against a
  table-local machine is table-local.
* `QMachine.runFrom_table`: a table-local machine never changes its table.
* `expect_score_le_deviceState`: eq. (4) for table-local families from every device state.
* `QMachine.runState_score_le`: eq. (4) for a program run against a table-local machine.
* `splitBound_of_outerCell`: the split bound from the outer-cell test on admissible pairs.
* `QMachine.runState_score_le_of_outerCell`: the headline, with the outer-cell hypotheses.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019]
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.FreshPair

open Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle Matrix Finset
open scoped ENNReal Kronecker

/-! ### Placing a matrix on the register of a closed program -/

section Placement

variable {V : Type} [Wires V] (Ref : Type) [DecidableEq Ref] {k : ℕ} (w : Fin k ↪ V)

/-- The matrix `M` on the wires `w`, placed on the register of a closed program as `place` places
a unitary, and extended by the identity on the reference. For a unitary it is `placedGate`. -/
noncomputable def placed (M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  ((M ⊗ₖ (1 : Matrix ({j // ¬∃ i, w.trans (Wires.equiv (W := V)).toEmbedding i = j} → Bool) _ ℂ)
    ).submatrix (splitEquiv (w.trans (Wires.equiv (W := V)).toEmbedding))
      (splitEquiv (w.trans (Wires.equiv (W := V)).toEmbedding))) ⊗ₖ (1 : Matrix Ref Ref ℂ)

/-- A placed unitary is the placed matrix of the unitary. -/
theorem placedGate_eq_placed (U : Gate k) :
    placedGate Ref w U = placed Ref w (U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) := by
  unfold placedGate placed
  rfl

theorem placed_mul [Fintype Ref] (M N : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    placed Ref w (M * N) = placed Ref w M * placed Ref w N := by
  simp only [placed, ← mul_kronecker_mul, submatrix_mul_equiv, Matrix.mul_one]

@[simp] theorem placed_one : placed Ref w (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) = 1 := by
  simp only [placed, one_kronecker_one, submatrix_one_equiv]

@[simp] theorem placed_zero : placed Ref w (0 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) = 0 := by
  unfold placed
  rw [zero_kronecker]
  exact zero_kronecker _

theorem placed_add (M N : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    placed Ref w (M + N) = placed Ref w M + placed Ref w N := by
  unfold placed
  rw [add_kronecker]
  exact add_kronecker _ _ _

theorem placed_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    placed Ref w (∑ i ∈ s, M i) = ∑ i ∈ s, placed Ref w (M i) :=
  map_sum (AddMonoidHom.mk' (placed Ref w) (placed_add Ref w)) M s

theorem conjTranspose_placed (M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    (placed Ref w M)ᴴ = placed Ref w Mᴴ := by
  simp only [placed, conjTranspose_kronecker, conjTranspose_submatrix, conjTranspose_one]

variable {X : Type} [Fintype X] {Val : X → Type}

/-- **Placement keeps locality**: a local Kraus family on the `k` wires of a gate, placed on the
wires `w` of a closed program's register next to a reference, is a local Kraus family there, with
the placed projectors. -/
theorem isLocalKraus_placed [Fintype Ref] {Rep : Type} [Fintype Rep]
    {Q : Rep → Table Val → Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    {A : Option X → Matrix (Fin k → Bool) (Fin k → Bool) ℂ} (h : IsLocalKraus Q A) :
    IsLocalKraus (fun r T => placed Ref w (Q r T)) fun a => placed Ref w (A a) where
  complete T := by
    simp only [conjTranspose_placed, ← placed_mul]
    rw [← placed_sum, h.complete T, placed_one]
  isHermitian a := by
    change (placed Ref w (A a))ᴴ = placed Ref w (A a)
    rw [conjTranspose_placed, (h.isHermitian a).eq]
  mul_self a := by rw [← placed_mul, h.mul_self]
  mul_of_ne a b hab := by rw [← placed_mul, h.mul_of_ne a b hab, placed_zero]
  sum_eq_one := by rw [← placed_sum, h.sum_eq_one, placed_one]
  commute r T a := by
    change placed Ref w (Q r T) * placed Ref w (A a) = placed Ref w (A a) * placed Ref w (Q r T)
    rw [← placed_mul, ← placed_mul, (h.commute r T a).eq]
  local_some r x T T' hT := by rw [← placed_mul, ← placed_mul, h.local_some r x T T' hT]
  local_none r T T' := by rw [← placed_mul, ← placed_mul, h.local_none r T T']

/-- **Placement keeps a local gate local**: the form of `isLocalKraus_placed` that
`TableLocal.query` asks for. -/
theorem isLocalKraus_placedGate [Fintype Ref] {U : Table Val → Gate k}
    {A : Option X → Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (h : IsLocalKraus (fun (_ : Unit) T => (U T : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) A) :
    IsLocalKraus (fun (_ : Unit) T => placedGate Ref w (U T)) fun a => placed Ref w (A a) :=
  isLocalKraus_placed Ref w h

end Placement

/-! ### Gate-level table-locality -/

section Gates

variable {X : Type} [Fintype X] {Val : X → Type}

variable (Val) in
/-- **Gate-level table-locality** of a family of programs, one per table, with a postcondition
`P` on the family of results: the analogue of `GatesCoupled` for `TableLocal`. The steps are the
same for every table, except local queries and classical reads of the table, at most `q` of them
along every branch; only the continuations are families. A query is local at the level of the gate
(`IsLocalKraus` on its own `k` wires), so renaming wires keeps the relation; `TableLocal` asks it
of the placed gates (`GatesTableLocal.toTableLocal`). -/
inductive GatesTableLocal {W β : Type} (P : (Table Val → β) → Prop) :
    ℕ → (Table Val → ProbOracleComp (ClosedPorts W) β) → Prop
  /-- The programs return at once, with a family of values that satisfies `P`. -/
  | ret {q : ℕ} (b : Table Val → β) (h : P b) :
      GatesTableLocal P q fun T => PFunctor.FreeM.pure (b T)
  /-- At most `q` queries and reads are at most `q'`, for `q ≤ q'`. -/
  | mono {q q' : ℕ} {Y : Table Val → ProbOracleComp (ClosedPorts W) β} (hq : q ≤ q')
      (h : GatesTableLocal P q Y) : GatesTableLocal P q' Y
  /-- A uniform sample of `Fin (k + 1)`, the same for every table. -/
  | sample {q : ℕ} (k : ℕ) (cont : Table Val → Fin (k + 1) → ProbOracleComp (ClosedPorts W) β)
      (h : ∀ i, GatesTableLocal P q fun T => cont T i) :
      GatesTableLocal P q fun T => PFunctor.FreeM.liftBind (Sum.inl k) (cont T)
  /-- A measurement of the wires `w`, the same for every table. -/
  | measure {q k : ℕ} (w : Fin k ↪ W)
      (cont : Table Val → (Fin k → Bool) → ProbOracleComp (ClosedPorts W) β)
      (h : ∀ x, GatesTableLocal P q fun T => cont T x) :
      GatesTableLocal P q fun T =>
        PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) (cont T)
  /-- A unitary `U` on the wires `w`, the same for every table. -/
  | same {q k : ℕ} (w : Fin k ↪ W) (U : Gate k)
      (cont : Table Val → Unit → ProbOracleComp (ClosedPorts W) β)
      (h : GatesTableLocal P q fun T => cont T ()) :
      GatesTableLocal P q fun T =>
        PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) (cont T)
  /-- A local query, of cost 1: the gate `U T` on the wires `w`, a local Kraus family on its own
  wires. -/
  | query {q k : ℕ} (w : Fin k ↪ W) (U : Table Val → Gate k)
      (A : Option X → Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
      (hU : IsLocalKraus (fun (_ : Unit) T => (U T : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) A)
      (cont : Table Val → Unit → ProbOracleComp (ClosedPorts W) β)
      (h : GatesTableLocal P q fun T => cont T ()) :
      GatesTableLocal P (q + 1) fun T =>
        PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary (U T)⟩)) (cont T)
  /-- A classical read of the table at `x`, of cost 1. -/
  | read {q : ℕ} (x : X) (cont : Val x → Table Val → ProbOracleComp (ClosedPorts W) β)
      (h : ∀ v, GatesTableLocal P q (cont v)) : GatesTableLocal P (q + 1) fun T => cont (T x) T

namespace GatesTableLocal

variable {W W' β γ : Type}

/-- **Sequencing**: a gate-level table-local family followed by one continuation `g T` per table,
which is gate-level table-local from every family of leaves satisfying `P`, is gate-level
table-local; the budgets add. -/
theorem bind {P : (Table Val → β) → Prop} {P' : (Table Val → γ) → Prop} {q₁ q₂ : ℕ}
    {Y : Table Val → ProbOracleComp (ClosedPorts W) β} (h : GatesTableLocal Val P q₁ Y)
    {g : Table Val → β → ProbOracleComp (ClosedPorts W) γ}
    (hg : ∀ b, P b → GatesTableLocal Val P' q₂ fun T => g T (b T)) :
    GatesTableLocal Val P' (q₁ + q₂) fun T => Y T >>= g T := by
  induction h with
  | ret b h => exact .mono (Nat.le_add_left q₂ _) (hg b h)
  | mono hq _ ih => exact .mono (Nat.add_le_add_right hq q₂) ih
  | sample k cont _ ih => exact .sample k (fun T i => cont T i >>= g T) ih
  | measure w cont _ ih => exact .measure w (fun T x => cont T x >>= g T) ih
  | same w U cont _ ih => exact .same w U (fun T x => cont T x >>= g T) ih
  | query w U A hU cont _ ih =>
    rw [Nat.add_right_comm]
    exact .query w U A hU (fun T x => cont T x >>= g T) ih
  | read x cont _ ih =>
    rw [Nat.add_right_comm]
    exact .read x (fun v T => cont v T >>= g T) ih

/-- **Postprocessing** the results with one function. -/
theorem map {P : (Table Val → β) → Prop} {P' : (Table Val → γ) → Prop} {q : ℕ}
    {Y : Table Val → ProbOracleComp (ClosedPorts W) β} (h : GatesTableLocal Val P q Y) (f : β → γ)
    (hf : ∀ b, P b → P' fun T => f (b T)) :
    GatesTableLocal Val P' q fun T => f <$> Y T := by
  have hmap : (fun T => f <$> Y T) = fun T => Y T >>= fun a => pure (f a) :=
    funext fun T => map_eq_bind_pure_comp _ f (Y T)
  rw [hmap, ← Nat.add_zero q]
  exact h.bind fun b hb => .ret _ (hf b hb)

/-- **A weaker postcondition.** The budget is weakened by the constructor `mono`. -/
theorem mono_post {P P' : (Table Val → β) → Prop} {q : ℕ}
    {Y : Table Val → ProbOracleComp (ClosedPorts W) β} (h : GatesTableLocal Val P q Y)
    (hP : ∀ b, P b → P' b) : GatesTableLocal Val P' q Y := by
  induction h with
  | ret b h => exact .ret b (hP b h)
  | mono hq _ ih => exact .mono hq ih
  | sample k cont _ ih => exact .sample k cont ih
  | measure w cont _ ih => exact .measure w cont ih
  | same w U cont _ ih => exact .same w U cont ih
  | query w U A hU cont _ ih => exact .query w U A hU cont ih
  | read x cont _ ih => exact .read x cont ih

/-- **Renaming wires keeps the relation**, with the same budget and postcondition: the gates and
their local projectors are unchanged, only the wires they act on move. -/
theorem simulate_wireMap {P : (Table Val → β) → Prop} {q : ℕ}
    {Y : Table Val → ProbOracleComp (ClosedPorts W) β} (h : GatesTableLocal Val P q Y)
    (f : W ↪ W') :
    GatesTableLocal Val P q fun T => ProbOracleComp.simulate (wireMap f) (Y T) := by
  induction h with
  | ret b h => exact .ret b h
  | mono hq _ ih => exact .mono hq ih
  | sample k cont _ ih =>
    simp only [simulate_wireMap_sample]
    exact .sample k _ ih
  | measure w cont _ ih =>
    simp only [simulate_wireMap_op]
    exact .measure (w.trans f) _ ih
  | same w U cont _ ih =>
    simp only [simulate_wireMap_op]
    exact .same (w.trans f) U _ ih
  | query w U A hU cont _ ih =>
    simp only [simulate_wireMap_op]
    exact .query (w.trans f) U A hU _ ih
  | read x cont _ ih =>
    exact .read x (fun v T => ProbOracleComp.simulate (wireMap f) (cont v T)) ih

/-- **Gate-level table-locality with table-free leaves is table-locality.** If every family of
leaves satisfying `P` is constant, the family is `TableLocal` on the register of a closed program
next to any reference: the gate-level locality of each query gives that of the placed gate
(`isLocalKraus_placedGate`). -/
theorem toTableLocal [Wires W] (Ref : Type) [Fintype Ref] [DecidableEq Ref]
    {P : (Table Val → β) → Prop} {q : ℕ} {Y : Table Val → ProbOracleComp (ClosedPorts W) β}
    (h : GatesTableLocal Val P q Y) (hP : ∀ b, P b → ∃ a, ∀ T, b T = a) :
    TableLocal Ref q Y := by
  induction h with
  | ret b h =>
    obtain ⟨a, ha⟩ := hP b h
    have hb : (fun T => (PFunctor.FreeM.pure (b T) : ProbOracleComp (ClosedPorts W) β)) =
        fun _ => PFunctor.FreeM.pure a := funext fun T => by rw [ha T]
    rw [hb]
    exact .pure a
  | mono hq _ ih => exact .mono hq ih
  | sample k cont _ ih => exact .sample k cont ih
  | measure w cont _ ih => exact .measure w cont ih
  | same w U cont _ ih => exact .same w U cont ih
  | query w U A hU cont _ ih => exact .query w U _ (isLocalKraus_placedGate Ref w hU) cont ih
  | read x cont _ ih => exact .read x cont ih

/-- **The leaves bound the continuation.** If every family of leaves satisfying `P` takes, at the
table `T`, values satisfying `R T`, then two continuations that agree on those values give the
same program after `Y T`. -/
theorem bind_congr {P : (Table Val → β) → Prop} {q : ℕ}
    {Y : Table Val → ProbOracleComp (ClosedPorts W) β} (h : GatesTableLocal Val P q Y)
    {R : Table Val → β → Prop} (hR : ∀ b, P b → ∀ T, R T (b T)) (T : Table Val)
    {g g' : β → ProbOracleComp (ClosedPorts W) γ} (hg : ∀ x, R T x → g x = g' x) :
    Y T >>= g = Y T >>= g' := by
  induction h with
  | ret b h => exact hg _ (hR b h T)
  | mono _ _ ih => exact ih
  | sample k cont _ ih => exact congrArg (PFunctor.FreeM.liftBind _) (funext ih)
  | measure w cont _ ih => exact congrArg (PFunctor.FreeM.liftBind _) (funext ih)
  | same w U cont _ ih => exact congrArg (PFunctor.FreeM.liftBind _) (funext fun _ => ih)
  | query w U A hU cont _ ih => exact congrArg (PFunctor.FreeM.liftBind _) (funext fun _ => ih)
  | read x cont _ ih => exact ih (T x)

end GatesTableLocal

end Gates

/-! ### Table-local machines -/

section Machine

open QMachine (host_runFrom_sample_bind host_runFrom_op_bind host_runFrom_port_bind)

variable {X : Type} [Fintype X] [DecidableEq X] {Val : X → Type} [∀ x, Fintype (Val x)]

variable {O ιE : Type} {LE : ιE → Type} {Rp : ιE → Type}

/-- **Table-local handlers**: the machine's state is a table and a rest (through `e`); the table
is uniform and independent of the rest, whose law is `μ`; from every state, each activation `q`
is gate-level table-local with at most `cost q` queries and reads, and returns a reply and a rest
that do not depend on the table, with the table unchanged. -/
structure _root_.Cslib.Crypto.Protocols.UC.Quantum.QMachine.HandlerTableLocal
    [∀ x, Nonempty (Val x)]
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE Rp) (Rest : Type)
    (e : M.State ≃ Table Val × Rest) (μ : PMF Rest) (cost : ιE → ℕ) : Prop where
  init : M.init.eval =
    (Cslib.Probability.PMF.uniformOfFintype (Table Val)).bind fun T => μ.map fun r => e.symm (T, r)
  handle : ∀ (q : ιE) (r : Rest),
    GatesTableLocal Val (fun b => ∃ y r', ∀ T, b T = (y, e.symm (T, r'))) (cost q)
      fun T => (M.handle q).run (e.symm (T, r))

variable [∀ x, Nonempty (Val x)] {M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE Rp}
  {Rest : Type} {e : M.State ≃ Table Val × Rest} {μ : PMF Rest} {cost : ιE → ℕ}
  {WZ : Type} {β : Type}

/-- **A program run against a table-local machine is gate-level table-local**, from the states
`(T, r)` for a fixed rest `r`, with at most as many queries and reads as its calls cost; its
results are a value and a rest that do not depend on the table, next to the table. -/
theorem _root_.Cslib.Crypto.Protocols.UC.Quantum.QMachine.gatesTableLocal_runFrom
    (hM : M.HandlerTableLocal Rest e μ cost) {Z : ProbOracleComp (QPorts WZ LE Rp) β} {Q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost cost) Z Q) (r : Rest) :
    GatesTableLocal Val (fun b => ∃ y r', ∀ T, b T = (y, e.symm (T, r'))) Q
      fun T => (M.host WZ).runFrom Z (e.symm (T, r)) := by
  induction hZ generalizing r with
  | pure a Q => exact .ret (fun T => (a, e.symm (T, r))) ⟨a, r, fun _ => rfl⟩
  | liftBind qq cont Q _ ih =>
    rcases qq with k | (⟨k, w, U | _⟩ | ⟨q, l⟩)
    · have h := funext fun T => host_runFrom_sample_bind (M := M) k cont (e.symm (T, r))
      refine (congrArg (GatesTableLocal Val _ _) h).mpr ?_
      exact .sample k _ fun i => ih i r
    · have h := funext fun T =>
        host_runFrom_op_bind (M := M) ⟨k, w, .unitary U⟩ cont (e.symm (T, r))
      refine (congrArg (GatesTableLocal Val _ _) h).mpr ?_
      exact .same (w.trans Function.Embedding.inl) U _ (ih () r)
    · have h := funext fun T => host_runFrom_op_bind (M := M) ⟨k, w, .measure⟩ cont (e.symm (T, r))
      refine (congrArg (GatesTableLocal Val _ _) h).mpr ?_
      exact .measure (w.trans Function.Embedding.inl) _ fun x => ih x r
    · have h := funext fun T => host_runFrom_port_bind (M := M) q l cont (e.symm (T, r))
      refine (congrArg (GatesTableLocal Val _ _) h).mpr ?_
      refine .mono (le_of_eq (Nat.add_comm _ _))
        (((hM.handle q r).simulate_wireMap (resolve l)).bind
          (g := fun _ x => (M.host WZ).runFrom (cont x.1) x.2) ?_)
      rintro b ⟨y, r', hb⟩
      have hc : (fun T => (M.host WZ).runFrom (cont (b T).1) (b T).2) =
          fun T => (M.host WZ).runFrom (cont y) (e.symm (T, r')) :=
        funext fun T => by rw [hb T]
      exact (congrArg (GatesTableLocal Val _ Q) hc).mpr (ih y r')

/-- **A program run against a table-local machine is table-local** (`TableLocal`), on the joint
register of the program and the machine next to any reference, once the table is forgotten from
the machine's final state: from `(T, r)`, the family of runs that return the program's output and
the final rest, with at most as many queries and reads as the program's calls cost. -/
theorem _root_.Cslib.Crypto.Protocols.UC.Quantum.QMachine.tableLocal_runFrom
    [Wires WZ] [Wires O] (Ref : Type) [Fintype Ref] [DecidableEq Ref]
    (hM : M.HandlerTableLocal Rest e μ cost) (Z : ProbOracleComp (QPorts WZ LE Rp) β) {Q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost cost) Z Q) (r : Rest) :
    TableLocal Ref Q fun T =>
      (fun x => (x.1, (e x.2).2)) <$> (M.host WZ).runFrom Z (e.symm (T, r)) := by
  refine ((QMachine.gatesTableLocal_runFrom hM hZ r).map (fun x => (x.1, (e x.2).2))
    (P' := fun b => ∃ a, ∀ T, b T = a) ?_).toTableLocal Ref fun _ hb => hb
  rintro b ⟨y, r', hb⟩
  exact ⟨(y, r'), fun T => by simp only [hb T, Equiv.apply_symm_apply]⟩

/-- **A table-local machine never changes its table**: a program run from `(T, r)` ends in a
state whose table is `T`. No budget is needed. -/
theorem _root_.Cslib.Crypto.Protocols.UC.Quantum.QMachine.runFrom_table
    (hM : M.HandlerTableLocal Rest e μ cost)
    (Z : ProbOracleComp (QPorts WZ LE Rp) β) (T : Table Val) (r : Rest) :
    (M.host WZ).runFrom Z (e.symm (T, r)) =
      (fun x => (x.1, e.symm (T, (e x.2).2))) <$> (M.host WZ).runFrom Z (e.symm (T, r)) := by
  induction Z using PFunctor.FreeM.rec generalizing r with
  | pure a =>
    change (pure (a, e.symm (T, r)) : ProbOracleComp (ClosedPorts (WZ ⊕ O)) _) =
      pure (a, e.symm (T, (e (e.symm (T, r))).2))
    rw [Equiv.apply_symm_apply]
  | liftBind qq cont ih =>
    rcases qq with k | (⟨k, w, U | _⟩ | ⟨q, l⟩)
    · exact (host_runFrom_sample_bind (M := M) k cont _).trans
        (congrArg (PFunctor.FreeM.liftBind _) (funext fun i => ih i r))
    · exact (host_runFrom_op_bind (M := M) ⟨k, w, .unitary U⟩ cont _).trans
        (congrArg (PFunctor.FreeM.liftBind _) (funext fun x => ih x r))
    · exact (host_runFrom_op_bind (M := M) ⟨k, w, .measure⟩ cont _).trans
        (congrArg (PFunctor.FreeM.liftBind _) (funext fun x => ih x r))
    · have h := host_runFrom_port_bind (M := M) q l cont (e.symm (T, r))
      change (M.host WZ).runFrom (OracleComp.query (spec := probOracleSpec (QPorts WZ LE Rp))
          (Sum.inr (Sum.inr ⟨q, l⟩)) >>= cont) (e.symm (T, r)) =
        _ <$> (M.host WZ).runFrom (OracleComp.query (spec := probOracleSpec (QPorts WZ LE Rp))
          (Sum.inr (Sum.inr ⟨q, l⟩)) >>= cont) (e.symm (T, r))
      rw [h, map_bind]
      refine ((hM.handle q r).simulate_wireMap (resolve l)).bind_congr
        (R := fun T x => ∃ r', x.2 = e.symm (T, r')) ?_ T ?_
      · rintro b ⟨y, r', hb⟩ T
        exact ⟨r', by rw [hb T]⟩
      · rintro x ⟨r', hx⟩
        simp only [hx]
        exact ih x.1 r'

end Machine

/-! ### Eq. (4) from every device state -/

section Mixture

/-- A bound for each component of a mixture is a bound for the mixture. -/
private theorem mul_sum_sum_mul_le {ι τ : Type*} [Fintype ι] [Fintype τ] {w : ι → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (c : ℝ) (F : ι → τ → ℝ) {B : ℝ}
    (hF : ∀ i, c * ∑ T, F i T ≤ B) : c * ∑ T, ∑ i, w i * F i T ≤ B :=
  calc c * ∑ T, ∑ i, w i * F i T = ∑ i, w i * (c * ∑ T, F i T) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun T _ => by ring
    _ ≤ ∑ i, w i * B := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hF i) (hw0 i)
    _ = B := by rw [← Finset.sum_mul, hw1, one_mul]

variable {X : Type} [Fintype X] [DecidableEq X] {Val : X → Type} [∀ x, Fintype (Val x)]
  [∀ x, DecidableEq (Val x)] [∀ x, Nonempty (Val x)]
variable {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
  {Sp : ℕ → EuclideanSpace ℂ (ClosedDev V Ref × Table Val) → Prop} {K : ℕ} {t : α → X × X}
  {G : α → Table Val → ℝ} {Γ : X → X → Table Val → ℝ} {β : ℝ}

/-- **Eq. (4) for the runs, from every device state**: `expect_score_le` holds from a mixed state,
which is a mixture of pure states. -/
theorem expect_score_le_deviceState [Fintype α] (hS : Eq4Setup Sp K t G Γ β) {Q : ℕ}
    {Y : Table Val → ProbOracleComp (ClosedPorts V) α} (h : TableLocal Ref Q Y) (hQK : Q ≤ K)
    (hSp : ∀ ψ : EuclideanSpace ℂ (ClosedDev V Ref), Sp 0 (allPlus ψ))
    (s : DeviceState (Wires.card V) Ref Unit) :
    (Fintype.card (Table Val) : ℝ)⁻¹ * ∑ T, ∑ b, G b T *
      ((ProbOracleComp.runWith (closedHandler V) (Y T) s).map Prod.fst b).toReal ≤
        freshLoss Q * β ^ 2 := by
  classical
  obtain ⟨p, φ, hφ, hp⟩ := map_fst_runWith_closedHandler_eq_bind_pure (V := V) s
  have key : ∀ T, ∑ b, G b T *
      ((ProbOracleComp.runWith (closedHandler V) (Y T) s).map Prod.fst b).toReal =
      ∑ i, (p i).toReal * ∑ b, G b T * ((ProbOracleComp.runWith (closedHandler V) (Y T)
        (pureDeviceState (φ i) (hφ i))).map Prod.fst b).toReal := by
    intro T
    simp only [hp, Cslib.Probability.PMF.bind_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [key]
  exact mul_sum_sum_mul_le (fun i => ENNReal.toReal_nonneg)
    (Cslib.Probability.PMF.sum_toReal p) _ _
    fun i => expect_score_le hS h hQK (φ i) (hφ i) (hSp (φ i))

end Mixture

/-! ### The split bound from the outer cell -/

section OuterCell

variable {X : Type} [Fintype X] [DecidableEq X] {Val : X → Type} [∀ x, Fintype (Val x)]
  [∀ x, DecidableEq (Val x)] [∀ x, Nonempty (Val x)]

/-- **The split bound from the outer cell** (decision D1). The pair score `Γ z w`, with
`0 ≤ Γ ≤ 1`, vanishes off the admissible pairs `adm z w`. On them, the outer map `o z w` is
injective in the value `y` of the register `z`, its cells differ from `z`, re-sampling the outer
cell `o z w (T z)` of any table makes the score at most `ε` on average (H2), and `κ ≤ |Val z|`.
Then the `K`-sparse vectors that pass `E z` satisfy the split bound with
`β = √ε + √(K / κ)`. -/
theorem splitBound_of_outerCell (adm : X → X → Prop) (o : (z w : X) → Val z → X)
    (Γ : X → X → Table Val → ℝ) {ε : ℝ} {κ : ℕ} (K : ℕ)
    (hΓ0 : ∀ z w T, 0 ≤ Γ z w T) (hΓ1 : ∀ z w T, Γ z w T ≤ 1) (hκ : 0 < κ)
    (hadm : ∀ z w T, ¬ adm z w → Γ z w T = 0)
    (hinj : ∀ z w, adm z w → Function.Injective (o z w))
    (hne : ∀ z w, adm z w → ∀ y, o z w y ≠ z)
    (hH2 : ∀ z w, adm z w → ∀ T : Table Val, (Fintype.card (Val (o z w (T z))) : ℝ)⁻¹ *
      ∑ v : Val (o z w (T z)), Γ z w (Function.update T (o z w (T z)) v) ≤ ε)
    (hκV : ∀ z w, adm z w → κ ≤ Fintype.card (Val z)) :
    SplitBound Γ (√ε + √((K : ℝ) / κ)) K := by
  intro D _ _ z w ξ _ hξ hE
  by_cases h : adm z w
  · exact sum_mul_norm_sq_slice_le_of_outerCell (hinj z w h) (hne z w h) (hΓ0 z w) (hΓ1 z w)
      (by exact_mod_cast hκ) (by exact_mod_cast hκV z w h) (hH2 z w h) hE (sum_norm_sq_R_le hξ)
  · simp only [hadm z w _ h, zero_mul, Finset.sum_const_zero]
    positivity

end OuterCell

/-! ### The headline -/

section Headline

variable {X : Type} [Fintype X] [DecidableEq X] {Val : X → Type} [∀ x, Fintype (Val x)]
  [∀ x, DecidableEq (Val x)] [∀ x, Nonempty (Val x)]
variable {O ιE : Type} {LE : ιE → Type} {Rp : ιE → Type}
  {M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE Rp}
  {Rest : Type} {e : M.State ≃ Table Val × Rest} {μ : PMF Rest} {cost : ιE → ℕ}
  {WZ : Type} [Wires WZ] [Wires O] {β : Type}

/-- **The headline**: for a program whose calls cost at most `Q`, run against a table-local
machine from any state `ρ` of its wires, the expected final score of its output and the machine's
final table is at most `L_Q (√ε + √(Q / κ))²`, given the split bound. The score `G` is below the
pair score `Γ` of the output's target pair `t b`, in both orders. -/
theorem _root_.Cslib.Crypto.Protocols.UC.Quantum.QMachine.runState_score_le
    [Fintype β] [Fintype M.State] {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] (hM : M.HandlerTableLocal Rest e μ cost)
    {Z : ProbOracleComp (QPorts WZ LE Rp) β} {Q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost cost) Z Q) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (t : β → X × X) (G : β → Table Val → ℝ) (Γ : X → X → Table Val → ℝ) (ε : ℝ) (κ : ℕ)
    (ht : ∀ b, (t b).1 ≠ (t b).2) (hG : ∀ b T, 0 ≤ G b T) (hΓ : ∀ z w T, 0 ≤ Γ z w T)
    (hGΓ : ∀ b T, G b T ≤ Γ (t b).1 (t b).2 T ∧ G b T ≤ Γ (t b).2 (t b).1 T)
    (hsplit : SplitBound Γ (√ε + √((Q : ℝ) / κ)) Q) :
    ∑ x, (M.runState Z ρ x).toReal * G x.1 (e x.2).1 ≤
      freshLoss Q * (√ε + √((Q : ℝ) / κ)) ^ 2 := by
  classical
  let : Fintype (Table Val × Rest) := Fintype.ofEquiv M.State e
  let : Fintype Rest := Fintype.prodRight (α := Table Val)
  -- the run, split by the initial law
  have hA : M.runState Z ρ = (Cslib.Probability.PMF.uniformOfFintype (Table Val)).bind fun T =>
      μ.bind fun r => (ProbOracleComp.runWith (closedHandler (WZ ⊕ O))
        ((M.host WZ).runFrom Z (e.symm (T, r))) (zeroExtend ρ (Wires.card O))).map Prod.fst := by
    rw [QMachine.runState, ProbOracleComp.runWith_sample_bind, PMF.map_bind, hM.init,
      PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun T => ?_)
    rw [PMF.bind_map]
    rfl
  -- the data of eq. (4), for the outputs `(y, r')` of the table-local runs
  have hS : Eq4Setup (V := WZ ⊕ O) (Ref := Ref) Sparse Q (fun b : β × Rest => t b.1)
      (fun b T => G b.1 T) Γ (√ε + √((Q : ℝ) / κ)) :=
    { sparsity := sparsityModel_sparse
      pair_ne := fun b => ht b.1
      G_nonneg := fun b T => hG b.1 T
      Γ_nonneg := hΓ
      G_le := fun b T => (hGΓ b.1 T).1
      G_le_swap := fun b T => (hGΓ b.1 T).2
      split := fun z w ξ hzw hξ hE => hsplit _ z w ξ hzw hξ hE }
  -- moving the final table out of the run
  have hmap : ∀ {γ : Type} (g : β × M.State → γ)
      (P : ProbOracleComp (ClosedPorts (WZ ⊕ O)) (β × M.State)),
      (ProbOracleComp.runWith (closedHandler (WZ ⊕ O)) (g <$> P)
        (zeroExtend ρ (Wires.card O))).map Prod.fst =
      ((ProbOracleComp.runWith (closedHandler (WZ ⊕ O)) P
        (zeroExtend ρ (Wires.card O))).map Prod.fst).map g := by
    intro γ g P
    rw [ProbOracleComp.runWith_map, PMF.map_comp, PMF.map_comp]
    rfl
  -- eq. (4) for each rest
  have hr : ∀ r, (Fintype.card (Table Val) : ℝ)⁻¹ * ∑ T, ∑ x,
      (((ProbOracleComp.runWith (closedHandler (WZ ⊕ O)) ((M.host WZ).runFrom Z (e.symm (T, r)))
        (zeroExtend ρ (Wires.card O))).map Prod.fst) x).toReal * G x.1 (e x.2).1 ≤
      freshLoss Q * (√ε + √((Q : ℝ) / κ)) ^ 2 := by
    intro r
    refine le_of_eq_of_le ?_ (expect_score_le_deviceState hS
      (QMachine.tableLocal_runFrom Ref hM Z hZ r) le_rfl (fun ψ => sparse_allPlus ψ)
      (zeroExtend ρ (Wires.card O)))
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    simp_rw [mul_comm (G _ T)]
    conv_lhs => rw [QMachine.runFrom_table hM Z T r]
    rw [hmap, hmap,
      Cslib.Probability.PMF.sum_map_mul _ fun x : β × M.State => (x.1, e.symm (T, (e x.2).2)),
      Cslib.Probability.PMF.sum_map_mul _ fun x : β × M.State => (x.1, (e x.2).2)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.apply_symm_apply]
  have hu : ∀ T, ((Cslib.Probability.PMF.uniformOfFintype (Table Val)) T).toReal =
      (Fintype.card (Table Val) : ℝ)⁻¹ := fun T => by
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [hA, Cslib.Probability.PMF.sum_bind_mul]
  simp only [hu, Cslib.Probability.PMF.sum_bind_mul, ← Finset.mul_sum]
  exact mul_sum_sum_mul_le (fun r => ENNReal.toReal_nonneg)
    (Cslib.Probability.PMF.sum_toReal μ) _ _ hr

omit [∀ x, DecidableEq (Val x)] in
/-- **The headline in outer-cell form** (decision D1): `QMachine.runState_score_le`, with the split
bound given by the outer-cell test on the admissible pairs (`splitBound_of_outerCell`). -/
theorem _root_.Cslib.Crypto.Protocols.UC.Quantum.QMachine.runState_score_le_of_outerCell
    [Fintype β] [Fintype M.State] {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] (hM : M.HandlerTableLocal Rest e μ cost)
    {Z : ProbOracleComp (QPorts WZ LE Rp) β} {Q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost cost) Z Q) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (t : β → X × X) (G : β → Table Val → ℝ) (adm : X → X → Prop) (o : (z w : X) → Val z → X)
    (Γ : X → X → Table Val → ℝ) (ε : ℝ) (κ : ℕ)
    (ht : ∀ b, (t b).1 ≠ (t b).2) (hG : ∀ b T, 0 ≤ G b T)
    (hGΓ : ∀ b T, G b T ≤ Γ (t b).1 (t b).2 T ∧ G b T ≤ Γ (t b).2 (t b).1 T)
    (hΓ0 : ∀ z w T, 0 ≤ Γ z w T) (hΓ1 : ∀ z w T, Γ z w T ≤ 1) (hκ : 0 < κ)
    (hadm : ∀ z w T, ¬ adm z w → Γ z w T = 0)
    (hinj : ∀ z w, adm z w → Function.Injective (o z w))
    (hne : ∀ z w, adm z w → ∀ y, o z w y ≠ z)
    (hH2 : ∀ z w, adm z w → ∀ T : Table Val, (Fintype.card (Val (o z w (T z))) : ℝ)⁻¹ *
      ∑ v : Val (o z w (T z)), Γ z w (Function.update T (o z w (T z)) v) ≤ ε)
    (hκV : ∀ z w, adm z w → κ ≤ Fintype.card (Val z)) :
    ∑ x, (M.runState Z ρ x).toReal * G x.1 (e x.2).1 ≤
      freshLoss Q * (√ε + √((Q : ℝ) / κ)) ^ 2 := by
  classical
  exact QMachine.runState_score_le hM hZ ρ t G Γ ε κ ht hG hΓ0 hGΓ
    (splitBound_of_outerCell adm o Γ Q hΓ0 hΓ1 hκ hadm hinj hne hH2 hκV)

end Headline

end Cslib.Crypto.Protocols.UC.Quantum.FreshPair
