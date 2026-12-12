/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.FreshPair.TableOracle
public import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.LocalQuery

import CslibFrontier.Probability.PMF.Expect

/-!
# Tests for table-local oracle machines

A closed random-oracle machine with no register. Its state is a table `T : Fin 3 → Bool`, drawn
uniformly, and a trivial rest. It has three ports.

* The coherent port `query` lends three wires, two address wires and a value wire, and applies the
  XOR oracle gate of `T ∘ decode` to them, where `decode` reads the address wires as a point of
  `Fin 3` (the fourth pattern is answered by `0`).
* The classical port `read a` lends nothing and returns `T a`.
* The port `free` lends nothing and returns at once.

The handlers are table-local (`handlerTableLocal`), with cost `1` for `query` and `read` and `0`
for `free`: a query is a local Kraus family by `isLocalKraus_xorGate_decode`, a read is a read, and
no port changes the table.

The pair score `Γ z w T` asks the cell `outer z w (T z)` to hold `true`, on the admissible pairs
`(0, 1)` and `(1, 0)`; re-sampling that cell makes it `1 / 2` on average (H2). The headline
`QMachine.runState_score_le_of_outerCell` then bounds the score `Γ 0 1 · Γ 1 0` of the final table,
for every program of cost at most `Q`. For one query followed by a read,
`score_eq` computes
the exact expected score.
The pair `(0, 1)` is not available at two addresses: no injective map from the two
values of a register to the one other address exists, so the outer-cell test needs three.
-/

public section

namespace CslibFrontierTests.Crypto.UCQuantumFreshPair

open Cslib Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.FreshPair

/-- The values of the table: one bit per address. -/
abbrev Val : Fin 3 → Type := fun _ => Bool

/-- The ports of the oracle. -/
inductive Port
  /-- The coherent query. -/
  | query
  /-- The classical read at an address. -/
  | read (a : Fin 3)
  /-- A port that does not touch the table. -/
  | free

/-- The wires lent by each port: three for the coherent query, none otherwise. -/
abbrev lend : Port → Type
  | .query => Fin 3
  | _ => Empty

/-- The reply of each port: the read returns the bit, the others nothing. -/
abbrev reply : Port → Type
  | .read _ => Bool
  | _ => Unit

/-- The address wires as a point of `Fin 3`; the pattern `(true, true)` is no address. -/
def decode (s : Fin 2 → Bool) : Option (Fin 3) :=
  if s 0 then (if s 1 then none else some 2) else (if s 1 then some 1 else some 0)

/-- The function of the coherent query: the table at the decoded address, `0` off the addresses. -/
def queryFn (T : Table Val) (s : Fin 2 → Bool) : Fin 1 → Bool :=
  match decode s with
  | some x => fun _ => T x
  | none => fun _ => false

/-- The oracle: a uniform table, a coherent query, a classical read and a table-free port. -/
@[expose]
noncomputable def oracle : QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty lend reply where
  State := Table Val × Unit
  init := (fun T => (T, ())) <$> ProbComp.uniform (Table Val)
  handle
    | .query => fun s => do
        let _ ← ProbOracleComp.query (spec := ClosedPorts (Empty ⊕ Fin 3))
          (.inl ⟨2 + 1, Function.Embedding.inr, .unitary (xorGate (queryFn s.1))⟩)
        return ((), s)
    | .read a => fun s => pure (s.1 a, s)
    | .free => fun s => pure ((), s)

instance : Fintype oracle.State := inferInstanceAs (Fintype (Table Val × Unit))

/-- The state is the table and the trivial rest. -/
def e : oracle.State ≃ Table Val × Unit := Equiv.refl _

/-- A query and a read cost one; the free port costs nothing. -/
def cost : Port → ℕ
  | .query => 1
  | .read _ => 1
  | .free => 0

/-- The coherent query is a local Kraus family, with the address projectors of `decode`. -/
theorem isLocalKraus_query :
    IsLocalKraus (fun (_ : Unit) T =>
      (xorGate (queryFn T) : Matrix (Fin (2 + 1) → Bool) (Fin (2 + 1) → Bool) ℂ))
      (addrProj (b := 1) decode) :=
  isLocalKraus_xorGate_decode decode (fun _ v _ => v) (fun _ _ => false) queryFn
    fun T s => by unfold queryFn; cases decode s <;> rfl

/-- **The handlers are table-local**, with cost `1` for a query and a read and `0` otherwise. -/
theorem handlerTableLocal : oracle.HandlerTableLocal Unit e (PMF.pure ()) cost where
  init := by
    change ((fun T => (T, ())) <$> ProbComp.uniform (Table Val)).eval = _
    rw [ProbComp.eval_map, ProbComp.eval_uniform]
    simp only [PMF.pure_map]
    rfl
  handle := by
    rintro (_ | a | _) r
    · exact .query (q := 0) Function.Embedding.inr (fun T => xorGate (queryFn T))
        (addrProj (b := 1) decode) isLocalKraus_query (fun T _ => pure ((), (T, r)))
        (.ret (fun T => ((), (T, r))) ⟨(), r, fun _ => rfl⟩)
    · exact .read (q := 0) a (fun v T => pure (v, (T, r)))
        fun v => .ret (fun T => (v, (T, r))) ⟨v, r, fun _ => rfl⟩
    · exact .ret (fun T => ((), (T, r))) ⟨(), r, fun _ => rfl⟩

/-! ### The pair score -/

/-- The admissible pairs. -/
@[expose] def adm (z w : Fin 3) : Prop := (z = 0 ∧ w = 1) ∨ (z = 1 ∧ w = 0)

instance (z w : Fin 3) : Decidable (adm z w) := by unfold adm; infer_instance

/-- The outer cell of the pair `(z, w)` for the value `y` of register `z`: an address other than
`z`, different for the two values. -/
@[expose] def outer (z _w : Fin 3) (y : Bool) : Fin 3 :=
  if z = 0 then (if y then 2 else 1) else (if y then 2 else 0)

/-- The pair score: an admissible pair whose outer cell holds `true`. -/
noncomputable def Γ (z w : Fin 3) (T : Table Val) : ℝ :=
  if adm z w ∧ T (outer z w (T z)) = true then 1 else 0

theorem outer_ne : ∀ z w, adm z w → ∀ y, outer z w y ≠ z := by decide

theorem outer_injective : ∀ z w, adm z w → Function.Injective (outer z w) := by
  intro z w h a b hab
  have key : ∀ z w, adm z w → ∀ a b : Bool, outer z w a = outer z w b → a = b := by decide
  exact key z w h a b hab

theorem Γ_nonneg (z w : Fin 3) (T : Table Val) : 0 ≤ Γ z w T := by
  unfold Γ; split_ifs <;> norm_num

theorem Γ_le_one (z w : Fin 3) (T : Table Val) : Γ z w T ≤ 1 := by
  unfold Γ; split_ifs <;> norm_num

theorem Γ_of_not_adm (z w : Fin 3) (T : Table Val) (h : ¬ adm z w) : Γ z w T = 0 := by
  simp [Γ, h]

/-- **(H2)**: re-sampling the outer cell makes the pair score `1 / 2` on average. -/
theorem Γ_resample (z w : Fin 3) (h : adm z w) (T : Table Val) :
    (Fintype.card (Val (outer z w (T z))) : ℝ)⁻¹ *
      ∑ v : Val (outer z w (T z)), Γ z w (Function.update T (outer z w (T z)) v) ≤ 1 / 2 := by
  have hval : ∀ v : Bool, Γ z w (Function.update T (outer z w (T z)) v) = if v then 1 else 0 := by
    intro v
    have h0 : Function.update T (outer z w (T z)) v z = T z :=
      Function.update_of_ne (outer_ne z w h (T z)).symm _ _
    unfold Γ
    rw [h0, Function.update_self]
    cases v <;> simp [h]
  change (Fintype.card Bool : ℝ)⁻¹ * ∑ v : Bool, Γ z w (Function.update T (outer z w (T z)) v) ≤ _
  simp only [hval, Fintype.sum_bool, Fintype.card_bool]
  norm_num

/-- The score of the final table: both pairs of `(0, 1)` hit. -/
noncomputable def G (_b : Bool) (T : Table Val) : ℝ := Γ 0 1 T * Γ 1 0 T

theorem G_le (b : Bool) (T : Table Val) : G b T ≤ Γ 0 1 T ∧ G b T ≤ Γ 1 0 T :=
  ⟨mul_le_of_le_one_right (Γ_nonneg 0 1 T) (Γ_le_one 1 0 T),
    mul_le_of_le_one_left (Γ_nonneg 1 0 T) (Γ_le_one 0 1 T)⟩

/-! ### The headline -/

/-- **The headline applied**: for every program of cost at most `Q`, from every state of its wires,
the score of the final table is at most `L_Q (√(1/2) + √(Q / 2))²`. -/
theorem score_le_of_costBounded {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] {Z : ProbOracleComp (QPorts WZ lend reply) Bool} {Q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost cost) Z Q)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ∑ x, (oracle.runState Z ρ x).toReal * G x.1 (e x.2).1 ≤
      freshLoss Q * (√(1 / 2) + √((Q : ℝ) / (2 : ℕ))) ^ 2 :=
  QMachine.runState_score_le_of_outerCell handlerTableLocal hZ ρ (fun _ => (0, 1)) G adm outer Γ
    (1 / 2) 2 (fun _ => by change (0 : Fin 3) ≠ 1; decide)
    (fun _ T => mul_nonneg (Γ_nonneg 0 1 T) (Γ_nonneg 1 0 T)) G_le Γ_nonneg Γ_le_one
    (by norm_num) Γ_of_not_adm outer_injective outer_ne Γ_resample
    fun _ _ _ => Fintype.card_bool.ge

/-- Without a charged query, even an adaptive client scores at most one half. -/
theorem zero_query_score_le {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    {Z : ProbOracleComp (QPorts WZ lend reply) Bool}
    (hZ : OracleComp.IsCostBounded (portCost cost) Z 0) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ∑ x, (oracle.runState Z ρ x).toReal * G x.1 (e x.2).1 ≤ 1 / 2 := by
  simpa [freshLoss_eq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
    score_le_of_costBounded hZ ρ

/-- The program: one coherent query on its three wires, then a read of the table at `0`. -/
noncomputable def adversary : ProbOracleComp (QPorts (Fin 3) lend reply) Bool := do
  let _ ← ProbOracleComp.query (spec := QPorts (Fin 3) lend reply)
    (.inr ⟨.query, Function.Embedding.refl _⟩)
  let b ← ProbOracleComp.query (spec := QPorts (Fin 3) lend reply)
    (.inr ⟨.read 0, Function.Embedding.ofIsEmpty⟩)
  return b

/-- The program costs two: a query and a read. -/
theorem adversary_cost : OracleComp.IsCostBounded (portCost cost) adversary 2 :=
  (OracleComp.IsCostBounded.query (cost := portCost cost)
      (spec := probOracleSpec (QPorts (Fin 3) lend reply))
      (Sum.inr (Sum.inr ⟨.query, Function.Embedding.refl _⟩))).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := portCost cost)
      (spec := probOracleSpec (QPorts (Fin 3) lend reply))
      (Sum.inr (Sum.inr ⟨.read 0, Function.Embedding.ofIsEmpty⟩))).bind fun (b : Bool) =>
        .pure b 0

/-- The query preserves the sampled table and the read returns its entry at zero. -/
private theorem finalLaw {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ρ : DeviceState (Wires.card (Fin 3)) Ref Unit) :
    oracle.runState adversary ρ =
      (Cslib.Probability.PMF.uniformOfFintype (Table Val)).map (fun T => (T 0, (T, ()))) := by
  have step (T : Table Val) :
      (oracle.host (Fin 3)).runFrom adversary (T, ()) = (do
        let _ ← ProbOracleComp.query (spec := ClosedPorts (Fin 3 ⊕ Empty))
          (.inl ⟨3, Function.Embedding.inl, .unitary (xorGate (queryFn T))⟩)
        pure (T 0, (T, ()))) := by rfl
  rw [QMachine.runState, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
  change (((fun T : Table Val => (T, ())) <$> ProbComp.uniform _).eval.bind _) = _
  rw [ProbComp.eval_map, ProbComp.eval_uniform]
  erw [PMF.bind_map]
  change _ = (Cslib.Probability.PMF.uniformOfFintype (Table Val)).bind _
  congr 1
  funext T
  change (ProbOracleComp.runWith (closedHandler (Fin 3 ⊕ Empty))
    ((oracle.host (Fin 3)).runFrom adversary (T, ())) _).map Prod.fst = _
  rw [step]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, closedHandler_unitary,
    PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  rfl

/-- Three of the eight tables satisfy both outer-cell checks after the query and read. -/
theorem score_eq {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ρ : DeviceState (Wires.card (Fin 3)) Ref Unit) :
    ∑ x, (oracle.runState adversary ρ x).toReal * G x.1 (e x.2).1 = 3 / 8 := by
  rw [finalLaw]
  let μ := Cslib.Probability.PMF.uniformOfFintype (Table Val)
  let out (T : Table Val) : Bool × oracle.State := (T 0, (T, ()))
  let sc (x : Bool × oracle.State) := G x.1 (e x.2).1
  refine (Cslib.Probability.PMF.sum_map_mul μ out sc).trans ?_
  let wins (T : Table Val) : Bool := T (outer 0 1 (T 0)) && T (outer 1 0 (T 1))
  have score (T : Table Val) : G (T 0) T = if wins T then 1 else 0 := by
    simp [G, Γ, adm, wins]
    split_ifs <;> simp_all
  change ∑ T : Table Val, ((Cslib.Probability.PMF.uniformOfFintype (Table Val)) T).toReal *
    G (T 0) T = _
  simp_rw [score, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  rw [← Finset.mul_sum]
  have count : (Finset.univ.filter (fun T : Table Val => wins T = true)).card = 3 := by decide
  norm_num [Finset.sum_boole, count, show Fintype.card (Table Val) = 8 by decide]

end CslibFrontierTests.Crypto.UCQuantumFreshPair
