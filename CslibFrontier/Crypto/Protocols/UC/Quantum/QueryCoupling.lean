/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryHybrid
public import CslibFrontier.Computability.QueryComplexity.Quantum.XorOracle

/-!
# Coupled oracle handlers and the gates of whole runs

`CslibFrontier.Crypto.Protocols.UC.Quantum.QueryHybrid` bounds the gap of two families of closed
programs `YA n` and `YB n`, indexed by a nonce `n : N`, whose gates differ until a point
(`GatesDifferUntil`). This module derives that relation for whole runs of a program against a
closed machine from a property of the machine's activations alone, so the author of an oracle
never reasons about whole runs.

**Coupled programs.** `GatesCoupled c P q YA YB` is the open, lockstep version of
`GatesDifferUntil`: the two families have the same shape until they either reach `pure` leaves at
once, for every `n`, whose values satisfy the postcondition `P`, or become equal. Before that they
differ only in at most `q` queries, at which side A applies `UA n` and side B one gate `UB`. The
energy bound `∑ n, ‖(UA n - UB) v‖² ≤ c² ‖v‖²` is stated on the gates themselves
(`Cslib.Quantum.SumSqBound`), not on the gates placed in a register, so renaming the wires keeps
the relation (`GatesCoupled.simulate_wireMap`). It is closed under sequencing with one continuation
for both sides (`GatesCoupled.bind`). With a postcondition that forces equal leaves it gives
`GatesDifferUntil` (`GatesCoupled.toGatesDifferUntil`).

**Coupled handlers.** A closed machine `M` is coupled (`QMachine.HandlerCoupled`) along a relation
`R` of state families when each activation `q`, started from related families `sA` and `sB`, is
coupled with at most `cost q` queries and the postcondition `HandlerCoupled.Post R`: either the
reply is the same for every `n` and the states are related again, or the two families of replies
and states are equal. A program `Z` run against the hosted machine, which charges `cost q` for a
call of the port `q` and nothing for device operations and samples (`portCost`), then runs the
coupled activations one after the other: the continuation of `Z` receives one reply for all `n`
while the states stay related, and the same replies and states on both sides once they are equal.
So the runs from `sA` and `sB` have gates that differ, in at most `Q` queries, until a point
(`QMachine.gatesDifferUntil_runFrom`), and runs of two machines whose initial laws mix a uniform
nonce into `sA` and `sB` differ by at most `Q c / √|N|` (`QMachine.abs_sub_run_withInit_le`).

## Main definitions

* `GatesCoupled`: two families of closed programs that run in lockstep, with at most `q` coupled
  queries, until equal `pure` leaves related by a postcondition, or until they agree.
* `HandlerCoupled.Post`: the postcondition of a coupled activation.
* `QMachine.HandlerCoupled`: every activation of a closed machine is coupled along a relation of
  state families.
* `portCost`: the cost of a program's calls to a machine: `cost q` for a call of the port `q`.

## Main results

* `GatesCoupled.bind`, `GatesCoupled.map`: sequencing with one continuation for both sides.
* `GatesCoupled.simulate_wireMap`: renaming the wires keeps the relation.
* `GatesCoupled.toGatesDifferUntil`: coupled programs with equal leaves have gates that differ until
  a point.
* `QMachine.gatesCoupled_runFrom`, `QMachine.gatesDifferUntil_runFrom`: a program run against a
  coupled machine, from related states.
* `QMachine.abs_sub_run_withInit_le`: the gap of the runs of two machines with coupled activations
  whose initial laws draw a uniform nonce.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Matrix
open scoped ENNReal Kronecker

variable {V V' : Type} {N : Type} [Fintype N] {α β : Type}

/-! ### Coupled programs -/

/-- `GatesCoupled c P q YA YB`: the closed programs `YA n` and `YB n`, for `n : N`, run in
lockstep, with at most `q` queries along every branch, until they either reach `pure` leaves at
once, for every `n`, whose families of values satisfy `P`, or become equal. A query applies a gate
`UA n` on side A and one gate `UB` on side B, with the gate-level energy bound
`∑ n, ‖(UA n - UB) v‖² ≤ c² ‖v‖²`; every other operation is the same on both sides and for every
`n`. Only the continuations are families.

The energy bound does not mention where the gates act, so renaming wires keeps the relation
(`GatesCoupled.simulate_wireMap`). The postcondition `P` is a parameter: sequencing
(`GatesCoupled.bind`) changes it only at the leaves. -/
inductive GatesCoupled (c : ℝ) (P : (N → α) → (N → α) → Prop) :
    ℕ → (N → ProbOracleComp (ClosedPorts V) α) → (N → ProbOracleComp (ClosedPorts V) α) → Prop
  /-- Both sides return at once, for every `n`, values related by `P`. -/
  | ret {q : ℕ} (a b : N → α) (h : P a b) :
      GatesCoupled c P q (fun n => pure (a n)) (fun n => pure (b n))
  /-- From here on, both sides run the same program; `P` holds on equal families. -/
  | done {q : ℕ} {YA YB : N → ProbOracleComp (ClosedPorts V) α} (h : ∀ n, YA n = YB n)
      (hP : ∀ a, P a a) : GatesCoupled c P q YA YB
  /-- At most `q` queries are at most `q'` queries, for `q ≤ q'`. -/
  | mono {q q' : ℕ} {YA YB : N → ProbOracleComp (ClosedPorts V) α} (hq : q ≤ q')
      (h : GatesCoupled c P q YA YB) : GatesCoupled c P q' YA YB
  /-- Both sides sample uniformly from `Fin (k + 1)`, and continue coupled for every outcome. -/
  | sample {q : ℕ} (k : ℕ) (contA contB : N → Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ i, GatesCoupled c P q (fun n => contA n i) (fun n => contB n i)) :
      GatesCoupled c P q (fun n => PFunctor.FreeM.liftBind (Sum.inl k) (contA n))
        (fun n => PFunctor.FreeM.liftBind (Sum.inl k) (contB n))
  /-- Both sides measure the wires `w`, and continue coupled for every outcome. -/
  | measure {q k : ℕ} (w : Fin k ↪ V)
      (contA contB : N → (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ x, GatesCoupled c P q (fun n => contA n x) (fun n => contB n x)) :
      GatesCoupled c P q
        (fun n => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) (contA n))
        (fun n => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) (contB n))
  /-- Both sides apply the same unitary `U` to the wires `w`. -/
  | same {q k : ℕ} (w : Fin k ↪ V) (U : Gate k)
      (contA contB : N → Unit → ProbOracleComp (ClosedPorts V) α)
      (h : GatesCoupled c P q (fun n => contA n ()) (fun n => contB n ())) :
      GatesCoupled c P q
        (fun n => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) (contA n))
        (fun n => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) (contB n))
  /-- A query: side A applies `UA n` to the wires `w`, side B applies `UB`, and the gates satisfy
  the energy bound with constant `c`. -/
  | query {q k : ℕ} (w : Fin k ↪ V) (UA : N → Gate k) (UB : Gate k)
      (contA contB : N → Unit → ProbOracleComp (ClosedPorts V) α)
      (hU : SumSqBound (fun n => (UA n : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) -
        (UB : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) c)
      (h : GatesCoupled c P q (fun n => contA n ()) (fun n => contB n ())) :
      GatesCoupled c P (q + 1)
        (fun n => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary (UA n)⟩)) (contA n))
        (fun n => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary UB⟩)) (contB n))

namespace GatesCoupled

variable {c : ℝ}

/-- **Sequencing**: coupled programs followed by one continuation `g` for both sides, which is
coupled from every pair of leaves related by `P`, are coupled; the query budgets add. -/
theorem bind {P : (N → α) → (N → α) → Prop} {P' : (N → β) → (N → β) → Prop} {q₁ q₂ : ℕ}
    {YA YB : N → ProbOracleComp (ClosedPorts V) α} (h : GatesCoupled c P q₁ YA YB)
    {g : N → α → ProbOracleComp (ClosedPorts V) β}
    (hg : ∀ a b, P a b → GatesCoupled c P' q₂ (fun n => g n (a n)) (fun n => g n (b n)))
    (hP' : ∀ x, P' x x) :
    GatesCoupled c P' (q₁ + q₂) (fun n => YA n >>= g n) (fun n => YB n >>= g n) := by
  induction h with
  | ret a b h => exact .mono (Nat.le_add_left q₂ _) (hg a b h)
  | done h _ => exact .done (fun n => by rw [h n]) hP'
  | mono hq _ ih => exact .mono (Nat.add_le_add_right hq q₂) ih
  | sample k contA contB _ ih =>
    exact .sample k (fun n i => contA n i >>= g n) (fun n i => contB n i >>= g n) ih
  | measure w contA contB _ ih =>
    exact .measure w (fun n x => contA n x >>= g n) (fun n x => contB n x >>= g n) ih
  | same w U contA contB _ ih =>
    exact .same w U (fun n x => contA n x >>= g n) (fun n x => contB n x >>= g n) ih
  | query w UA UB contA contB hU _ ih =>
    rw [Nat.add_right_comm]
    exact .query w UA UB (fun n x => contA n x >>= g n) (fun n x => contB n x >>= g n) hU ih

/-- **Postprocessing** the outputs of both sides with one function. -/
theorem map {P : (N → α) → (N → α) → Prop} {P' : (N → β) → (N → β) → Prop} {q : ℕ}
    {YA YB : N → ProbOracleComp (ClosedPorts V) α} (h : GatesCoupled c P q YA YB) (f : α → β)
    (hf : ∀ a b, P a b → P' (fun n => f (a n)) (fun n => f (b n))) (hP' : ∀ x, P' x x) :
    GatesCoupled c P' q (fun n => f <$> YA n) (fun n => f <$> YB n) := by
  have hmap : ∀ Y : N → ProbOracleComp (ClosedPorts V) α,
      (fun n => f <$> Y n) = fun n => Y n >>= fun a => pure (f a) :=
    fun Y => funext fun n => map_eq_bind_pure_comp _ f (Y n)
  rw [hmap YA, hmap YB, ← Nat.add_zero q]
  exact h.bind (fun a b hab => .ret _ _ (hf a b hab)) hP'

/-- Renaming the wires of a sample. -/
private theorem simulate_wireMap_sample (f : V ↪ V') (k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α) :
    ProbOracleComp.simulate (wireMap f)
        (PFunctor.FreeM.liftBind (Sum.inl k) cont : ProbOracleComp (ClosedPorts V) α) =
      PFunctor.FreeM.liftBind (Sum.inl k) fun i => ProbOracleComp.simulate (wireMap f) (cont i) :=
  rfl

/-- Renaming the wires of a device operation. -/
private theorem simulate_wireMap_op (f : V ↪ V') (op : QOp V)
    (cont : ClosedPorts V (.inl op) → ProbOracleComp (ClosedPorts V) α) :
    ProbOracleComp.simulate (wireMap f)
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl op)) cont : ProbOracleComp (ClosedPorts V) α) =
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl (op.map f))) fun x =>
        ProbOracleComp.simulate (wireMap f) (cont x) :=
  rfl

/-- **Renaming wires keeps the relation**, with the same budget and postcondition: the gates are
unchanged, only the wires they act on move. -/
theorem simulate_wireMap {P : (N → α) → (N → α) → Prop} {q : ℕ}
    {YA YB : N → ProbOracleComp (ClosedPorts V) α} (h : GatesCoupled c P q YA YB) (f : V ↪ V') :
    GatesCoupled c P q (fun n => ProbOracleComp.simulate (wireMap f) (YA n))
      (fun n => ProbOracleComp.simulate (wireMap f) (YB n)) := by
  induction h with
  | ret a b h => exact .ret a b h
  | done h hP => exact .done (fun n => by rw [h n]) hP
  | mono hq _ ih => exact .mono hq ih
  | sample k contA contB _ ih =>
    simp only [simulate_wireMap_sample]
    exact .sample k _ _ ih
  | measure w contA contB _ ih =>
    simp only [simulate_wireMap_op]
    exact .measure (w.trans f) _ _ ih
  | same w U contA contB _ ih =>
    simp only [simulate_wireMap_op]
    exact .same (w.trans f) U _ _ ih
  | query w UA UB contA contB hU _ ih =>
    simp only [simulate_wireMap_op]
    exact .query (w.trans f) UA UB _ _ hU ih

/-- **Coupled programs with equal leaves have gates that differ until a point.** The gate-level
energy bound gives the placed one of `GatesDifferUntil.query`, for every reference `Ref`, by
`sum_norm_sq_place_sub_kronecker_le`. -/
theorem toGatesDifferUntil [Wires V] (Ref : Type) [Fintype Ref] [DecidableEq Ref]
    {P : (N → α) → (N → α) → Prop} {q : ℕ} {YA YB : N → ProbOracleComp (ClosedPorts V) α}
    (h : GatesCoupled c P q YA YB) (hP : ∀ a b, P a b → a = b) :
    GatesDifferUntil Ref c q YA YB := by
  induction h with
  | ret a b h =>
    obtain rfl := hP a b h
    exact .done fun _ => rfl
  | done h _ => exact .done h
  | mono hq _ ih => exact .mono hq ih
  | sample k contA contB _ ih => exact .sample k contA contB ih
  | measure w contA contB _ ih => exact .measure w contA contB ih
  | same w U contA contB _ ih => exact .same w U contA contB ih
  | query w UA UB contA contB hU _ ih =>
    exact .query w UA UB contA contB
      (sum_norm_sq_place_sub_kronecker_le hU (w.trans (Wires.equiv (W := V)).toEmbedding) Ref) ih

end GatesCoupled

/-! ### Coupled handlers -/

omit [Fintype N] in
/-- The postcondition of a coupled activation, on families of replies and states: either the reply
is one `x` for every `n` and the states are related by `R` again (the untriggered case), or the
two families are equal, so the replies may depend on `n` but both sides go on from the same states
(the triggered case). -/
@[expose] def HandlerCoupled.Post {σ ρ : Type} (R : (N → σ) → (N → σ) → Prop)
    (a b : N → ρ × σ) : Prop :=
  ((∃ x, ∀ n, (a n).1 = x ∧ (b n).1 = x) ∧ R (fun n => (a n).2) (fun n => (b n).2)) ∨ a = b

omit [Fintype N] in
/-- The postcondition holds on equal families. -/
theorem HandlerCoupled.post_refl {σ ρ : Type} (R : (N → σ) → (N → σ) → Prop) (a : N → ρ × σ) :
    HandlerCoupled.Post R a a :=
  Or.inr rfl

variable {O : Type} {ιE : Type} {LE : ιE → Type} {E : ιE → Type}

/-- **Coupled handlers**: from state families related by `R`, every activation `q` of the closed
machine `M` is coupled, with at most `cost q` queries, with the postcondition
`HandlerCoupled.Post R`. The coupling is stated per activation; the runs follow
(`QMachine.gatesCoupled_runFrom`). -/
@[expose] def QMachine.HandlerCoupled
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (c : ℝ) (R : (N → M.State) → (N → M.State) → Prop) (cost : ιE → ℕ) : Prop :=
  ∀ (q : ιE) (sA sB : N → M.State), R sA sB →
    GatesCoupled c (HandlerCoupled.Post R) (cost q) (fun n => (M.handle q).run (sA n))
      (fun n => (M.handle q).run (sB n))

/-- The cost of a program's calls to a machine whose port `q` costs `cost q`: device operations
and private samples cost nothing. -/
@[expose] def portCost {WZ : Type} (cost : ιE → ℕ) : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιE, LE q ↪ WZ)) → ℕ
  | .inr (.inr ⟨q, _⟩) => cost q
  | _ => 0

namespace QMachine

variable {M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E} {WZ : Type}

/-- A private sample of the program stays a sample of the hosted run. -/
private theorem host_runFrom_sample_bind (k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp (QPorts WZ LE E) α)
    (s : M.State) :
    (M.host WZ).runFrom (OracleComp.query (spec := probOracleSpec (QPorts WZ LE E)) (Sum.inl k) >>=
        cont) s =
      PFunctor.FreeM.liftBind (Sum.inl k) fun i => (M.host WZ).runFrom (cont i) s :=
  rfl

/-- A device operation of the program passes through, on the left of the joint register. -/
private theorem host_runFrom_op_bind (op : QOp WZ)
    (cont : QDevice WZ op → ProbOracleComp (QPorts WZ LE E) α) (s : M.State) :
    (M.host WZ).runFrom (OracleComp.query (spec := probOracleSpec (QPorts WZ LE E))
        (Sum.inr (Sum.inl op)) >>= cont) s =
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl (op.map Function.Embedding.inl))) fun x =>
        (M.host WZ).runFrom (cont x) s :=
  rfl

/-- A port call of the program runs the activation with its wires resolved, then the rest. -/
private theorem host_runFrom_port_bind (q : ιE) (e : LE q ↪ WZ)
    (cont : E q → ProbOracleComp (QPorts WZ LE E) α) (s : M.State) :
    (M.host WZ).runFrom (OracleComp.query (spec := probOracleSpec (QPorts WZ LE E))
        (Sum.inr (Sum.inr ⟨q, e⟩)) >>= cont) s =
      ProbOracleComp.simulate (wireMap (resolve e)) ((M.handle q).run s) >>= fun x =>
        (M.host WZ).runFrom (cont x.1) x.2 := by
  rw [Machine.runFrom_bind]
  exact congrArg (· >>= fun x => (M.host WZ).runFrom (cont x.1) x.2)
    ((M.host WZ).runFrom_query (.inr ⟨q, e⟩) s)

variable {c : ℝ} {R : (N → M.State) → (N → M.State) → Prop} {cost : ιE → ℕ}

/-- **A program run against a coupled machine**, from related state families, is coupled with the
postcondition `HandlerCoupled.Post R` on its results and final states, with at most as many queries
as the program's calls cost. -/
theorem gatesCoupled_runFrom (hM : M.HandlerCoupled c R cost)
    {Z : ProbOracleComp (QPorts WZ LE E) α}
    {Q : ℕ} (hZ : OracleComp.IsCostBounded (portCost cost) Z Q) {sA sB : N → M.State}
    (hR : R sA sB) :
    GatesCoupled c (HandlerCoupled.Post R) Q (fun n => (M.host WZ).runFrom Z (sA n))
      (fun n => (M.host WZ).runFrom Z (sB n)) := by
  induction hZ generalizing sA sB with
  | pure a Q =>
    exact .ret (fun n => (a, sA n)) (fun n => (a, sB n)) (Or.inl ⟨⟨a, fun _ => ⟨rfl, rfl⟩⟩, hR⟩)
  | liftBind qq cont Q _ ih =>
    rcases qq with k | (⟨k, w, U | _⟩ | ⟨q, e⟩)
    · have hA := funext fun n => host_runFrom_sample_bind (M := M) k cont (sA n)
      have hB := funext fun n => host_runFrom_sample_bind (M := M) k cont (sB n)
      refine (congrArg₂ (GatesCoupled c (HandlerCoupled.Post R) _) hA hB).mpr ?_
      exact .sample k _ _ fun i => ih i hR
    · have hA := funext fun n => host_runFrom_op_bind (M := M) ⟨k, w, .unitary U⟩ cont (sA n)
      have hB := funext fun n => host_runFrom_op_bind (M := M) ⟨k, w, .unitary U⟩ cont (sB n)
      refine (congrArg₂ (GatesCoupled c (HandlerCoupled.Post R) _) hA hB).mpr ?_
      exact .same (w.trans Function.Embedding.inl) U _ _ (ih () hR)
    · have hA := funext fun n => host_runFrom_op_bind (M := M) ⟨k, w, .measure⟩ cont (sA n)
      have hB := funext fun n => host_runFrom_op_bind (M := M) ⟨k, w, .measure⟩ cont (sB n)
      refine (congrArg₂ (GatesCoupled c (HandlerCoupled.Post R) _) hA hB).mpr ?_
      exact .measure (w.trans Function.Embedding.inl) _ _ fun x => ih x hR
    · have hA := funext fun n => host_runFrom_port_bind (M := M) q e cont (sA n)
      have hB := funext fun n => host_runFrom_port_bind (M := M) q e cont (sB n)
      refine (congrArg₂ (GatesCoupled c (HandlerCoupled.Post R) _) hA hB).mpr ?_
      refine .mono (le_of_eq (Nat.add_comm _ _))
        (((hM q sA sB hR).simulate_wireMap (resolve e)).bind
          (g := fun _ x => (M.host WZ).runFrom (cont x.1) x.2) ?_ (HandlerCoupled.post_refl R))
      rintro a b (⟨⟨x, hx⟩, hab⟩ | rfl)
      · have ha : (fun n => (M.host WZ).runFrom (cont (a n).1) (a n).2) =
            fun n => (M.host WZ).runFrom (cont x) (a n).2 :=
          funext fun n => by rw [(hx n).1]
        have hb : (fun n => (M.host WZ).runFrom (cont (b n).1) (b n).2) =
            fun n => (M.host WZ).runFrom (cont x) (b n).2 :=
          funext fun n => by rw [(hx n).2]
        rw [ha, hb]
        exact ih x hab
      · exact .done (fun _ => rfl) (HandlerCoupled.post_refl R)

/-- **The run theorem**: a program `Z` whose calls cost at most `Q`, run against a coupled machine
from related state families `sA` and `sB`, gives two families of closed programs whose gates differ,
in at most `Q` queries, until a point. `GatesDifferUntil.abs_mean_le` then bounds the mean gap of
their outputs by `Q c / √|N|`. -/
theorem gatesDifferUntil_runFrom [Wires WZ] [Wires O] (Ref : Type) [Fintype Ref] [DecidableEq Ref]
    (hM : M.HandlerCoupled c R cost) (Z : ProbOracleComp (QPorts WZ LE E) α) {Q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost cost) Z Q) {sA sB : N → M.State} (hR : R sA sB) :
    GatesDifferUntil Ref c Q (fun n => Prod.fst <$> (M.host WZ).runFrom Z (sA n))
      (fun n => Prod.fst <$> (M.host WZ).runFrom Z (sB n)) := by
  refine ((gatesCoupled_runFrom hM hZ hR).map Prod.fst (P' := fun a b => a = b) ?_
    (fun _ => rfl)).toGatesDifferUntil Ref fun _ _ h => h
  rintro a b (⟨⟨x, hx⟩, -⟩ | rfl)
  · exact funext fun n => (hx n).1.trans (hx n).2.symm
  · rfl

end QMachine

/-! ### Machines whose initial laws draw a uniform nonce -/

section Mixture

/-- Two values within `δ` of each other, in either order, have real parts within `δ`. -/
private theorem abs_toReal_sub_le {a b : ℝ≥0∞} {δ : ℝ} (hδ : 0 ≤ δ) (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (hab : a ≤ b + ENNReal.ofReal δ) (hba : b ≤ a + ENNReal.ofReal δ) :
    |a.toReal - b.toReal| ≤ δ := by
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb, ENNReal.ofReal_ne_top⟩) hab
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha, ENNReal.ofReal_ne_top⟩) hba
  rw [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ] at h1
  rw [ENNReal.toReal_add ha ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- A value whose real part is within `δ` of another's is at most the other plus `δ`. -/
private theorem le_add_ofReal_of_abs_toReal_sub_le {a b : ℝ≥0∞} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : |a.toReal - b.toReal| ≤ δ) : a ≤ b + ENNReal.ofReal δ := by
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hδ]
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_sub_le_iff.mp h).1])

/-- Every event has finite probability. -/
private theorem pmf_toOuterMeasure_ne_top (p : PMF α) (S : Set α) : p.toOuterMeasure S ≠ ⊤ := by
  rw [PMF.toOuterMeasure_apply]
  exact p.tsum_coe_indicator_ne_top S

/-- The probability of an event under a uniform mixture is the mean over the mixture. -/
private theorem toReal_toOuterMeasure_uniform_bind [Nonempty N] (G : N → PMF α) (S : Set α) :
    (((PMF.uniformOfFintype N).bind G).toOuterMeasure S).toReal =
      (∑ n, ((G n).toOuterMeasure S).toReal) / Fintype.card N := by
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype, ENNReal.toReal_sum fun n _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ n) (pmf_toOuterMeasure_ne_top _ _)]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← Finset.mul_sum]
  rw [div_eq_inv_mul]

variable {WZ : Type} [Wires WZ] [Wires O]
  {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **Two worlds that draw a uniform nonce.** The machines `{ M with init := initA }` and
`{ M with init := initB }` have the activations of `M`, which are coupled along `R`; their initial
laws draw `x` from `μ`, a uniform nonce `n`, and start in `sA x n` (respectively `sB x n`), with
`R (sA x) (sB x)` for every `x`. A program whose calls cost at most `Q`, run against them from any
state `ρ`, puts probabilities within `Q c / √|N|` on every event. -/
theorem QMachine.abs_sub_run_withInit_le [Nonempty N]
    {M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E} {c : ℝ}
    {R : (N → M.State) → (N → M.State) → Prop} {cost : ιE → ℕ} (hM : M.HandlerCoupled c R cost)
    (hc : 0 ≤ c) (Z : ProbOracleComp (QPorts WZ LE E) α) {Q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost cost) Z Q) {Ξ : Type} (μ : PMF Ξ)
    (sA sB : Ξ → N → M.State) (hR : ∀ x, R (sA x) (sB x)) (initA initB : ProbComp M.State)
    (hA : initA.eval = μ.bind fun x => (PMF.uniformOfFintype N).map (sA x))
    (hB : initB.eval = μ.bind fun x => (PMF.uniformOfFintype N).map (sB x))
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |((({ M with init := initA } : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E).run
        Z ρ).toOuterMeasure S).toReal -
      ((({ M with init := initB } : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E).run
        Z ρ).toOuterMeasure S).toReal| ≤ Q * c / √(Fintype.card N) := by
  set δ : ℝ := Q * c / √(Fintype.card N) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set F : M.State → PMF α := fun s => (ProbOracleComp.runWith (closedHandler (WZ ⊕ O))
    (Prod.fst <$> (M.host WZ).runFrom Z s) (zeroExtend ρ (Wires.card O))).map Prod.fst with hF
  -- The probability of `S` in each world, as a mixture over `x`.
  have hrun : ∀ (init : ProbComp M.State) (s : Ξ → N → M.State),
      init.eval = (μ.bind fun x => (PMF.uniformOfFintype N).map (s x)) →
      (({ M with init := init } : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E).run
        Z ρ).toOuterMeasure S =
        ∑' x, μ x * ((PMF.uniformOfFintype N).bind (fun n => F (s x n))).toOuterMeasure S := by
    intro init s hinit
    rw [run_eq_bind]
    change (init.eval.bind F).toOuterMeasure S = _
    rw [hinit, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun x => ?_
    rw [PMF.bind_map]
    rfl
  -- For each `x`, the mean gap over the nonce.
  have hx : ∀ x, |(((PMF.uniformOfFintype N).bind (fun n => F (sA x n))).toOuterMeasure S).toReal -
      (((PMF.uniformOfFintype N).bind (fun n => F (sB x n))).toOuterMeasure S).toReal| ≤ δ := by
    intro x
    rw [toReal_toOuterMeasure_uniform_bind, toReal_toOuterMeasure_uniform_bind, ← sub_div]
    exact ((gatesDifferUntil_runFrom Ref hM Z hZ (hR x)).abs_mean_le hc S
      (zeroExtend ρ (Wires.card O)))
  have hle : ∀ (sA sB : Ξ → N → M.State),
      (∀ x, |(((PMF.uniformOfFintype N).bind (fun n => F (sA x n))).toOuterMeasure S).toReal -
        (((PMF.uniformOfFintype N).bind (fun n => F (sB x n))).toOuterMeasure S).toReal| ≤ δ) →
      ∑' x, μ x * ((PMF.uniformOfFintype N).bind (fun n => F (sA x n))).toOuterMeasure S ≤
        (∑' x, μ x * ((PMF.uniformOfFintype N).bind (fun n => F (sB x n))).toOuterMeasure S) +
          ENNReal.ofReal δ := by
    intro sA sB h
    calc ∑' x, μ x * ((PMF.uniformOfFintype N).bind (fun n => F (sA x n))).toOuterMeasure S
        ≤ ∑' x, μ x * (((PMF.uniformOfFintype N).bind (fun n => F (sB x n))).toOuterMeasure S +
            ENNReal.ofReal δ) :=
          tsum_le_tsum fun x => mul_le_mul' le_rfl
            (le_add_ofReal_of_abs_toReal_sub_le hδ0 (pmf_toOuterMeasure_ne_top _ _)
              (pmf_toOuterMeasure_ne_top _ _) (h x))
      _ = (∑' x, μ x * ((PMF.uniformOfFintype N).bind (fun n => F (sB x n))).toOuterMeasure S) +
            ENNReal.ofReal δ := by
          simp only [mul_add]
          rw [tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  refine abs_toReal_sub_le hδ0 (pmf_toOuterMeasure_ne_top _ _) (pmf_toOuterMeasure_ne_top _ _)
    ?_ ?_
  · rw [hrun initA sA hA, hrun initB sB hB]
    exact hle sA sB hx
  · rw [hrun initA sA hA, hrun initB sB hB]
    exact hle sB sA fun x => by rw [abs_sub_comm]; exact hx x

end Mixture

end Cslib.Crypto.Protocols.UC.Quantum
