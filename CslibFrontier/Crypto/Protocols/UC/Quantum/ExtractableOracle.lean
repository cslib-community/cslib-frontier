/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Extraction.Bridge
public import CslibFrontier.Crypto.Protocols.UC.Quantum.MapReply
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Extraction.Final

/-! # The table oracle and the extractable oracle as machines

The random oracle with online extraction of [DonFehrMajenzSchaffner2022], as `QMachine`s with
three ports: a coherent `query` on lent wires, a classical `read x`, and `extract t`, which
returns an address whose value is `t`. The compressed database is the one of [Zhandry2019].
This file runs the machines as closed programs and puts their runs in the forms that
`Bridge.lean`, `Final.lean` and `Swap.lean` take.

* **Bookkeeping** (`Book`): the cut `(t, x̂)`, set by the first `extract`; the log of the
  addresses read after the cut with reply `t`; and the flag `bad`, raised when a logged address is
  not `x̂`. `Book.Inv` is its invariant.
* **The machines.** `TableOracle` keeps a uniform table, `RecordingOracle` (the hybrid `G1`) runs
  the compressed database on its register `OracleWires` and only records `extract`, and
  `ExtractableOracle` runs the extraction gate on the database and an ancilla, measures the
  ancilla and resets it. The ancilla has one wire per value of `Option X` (`optCode`).
* **Blind programs.** `QMachine.mapReply` maps the replies of a machine, and `forget` drops the
  reply of `extract`. A program against the mapped machine is the program with its replies mapped
  (`liftReply`) against the machine (`run_mapReply`).
* **Runs as closed programs.** The table oracle's runs and the recording oracle's run satisfy
  `Couples`. The recording oracle's run is `Logged`, with the target and the log read
  from the final bookkeeping. The extractable oracle's run of a blind program is the recording
  oracle's run with the extraction step inserted at the cut (`CutForm`). Before the cut
  nothing touches the ancilla, and at the cut the extraction step acts as the first-hit
  measurement (`extractStep_optCode`), so the path functional of the extractable oracle is the
  mass of the recording oracle measured at the cut, and `Swap.lean` moves that measurement to the
  end.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.OraclePort`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.Book`: the ports and the bookkeeping.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.TableOracle`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.RecordingOracle`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.ExtractableOracle`: the machines.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.forget`: the machine seen by a blind caller.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.extractGate`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.cutStep`: the extraction gate and step.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.CutForm`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.cutMass`: a program with a cut, and the mass
  measured at the end at the target of the output.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.extractKraus_optCode`: the extraction's Kraus
  operator on a vector with the ancilla at `0` is the first-hit projector, then `|code ξ⟩⟨0|`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.couples_runFrom`: the table oracle and the
  recording oracle are coupled.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.logged_runFrom`: the recording oracle's run is
  logged.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.CutForm.abs_histMass_sub_cutMass_le`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.cutForm_runFrom`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.abs_histMass_extractable_sub_cutMass_le`: the cut
  form.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.abs_sum_run_forget_sub_le`: `forget` of the
  extractable oracle and of the recording oracle are `8 q √(2 / 2ⁿ)`-close.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.histMass_bad_le`: `bad` has mass at most
  `8 q √(2 / 2ⁿ) + 2 r / 2ⁿ + 32/9 q³ / 2ⁿ` from `|0⟩`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.zeroExtend_pureDeviceState_zeroVec`: the start
  state of `QMachine.run` from `|0⟩` is `|0⟩` on the joint register.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019]
* [J. Don, S. Fehr, C. Majenz, C. Schaffner, *Online-Extractability in the Quantum Random-Oracle
  Model*][DonFehrMajenzSchaffner2022]
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum.Extraction

open Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC.Quantum.FreshPair
  Matrix Finset
open Cslib.Quantum.TableRegister hiding valueProj
open QMachine (host_runFrom_sample_bind host_runFrom_op_bind host_runFrom_port_bind)
open scoped Kronecker

/-! ### The ports -/

section Ports

variable (X : Type) (n : ℕ)

/-- **The ports of the oracles**: a coherent `query`, a classical `read x` of the value at `x`, and
the extraction `extract t` of an address whose value is `t`. -/
inductive OraclePort : Type
  /-- A coherent query, on the lent address and output wires. -/
  | query
  /-- A classical read of the value at `x`. -/
  | read (x : X)
  /-- The extraction of an address whose value is `t`. -/
  | extract (t : Fin n → Bool)

variable {X n}

/-- The wires a call lends: the `a` address wires and then the `n` output wires of a query, and
nothing for the classical ports. -/
abbrev OraclePort.Lend (a : ℕ) : OraclePort X n → Type
  | .query => Fin (a + n)
  | .read _ => Empty
  | .extract _ => Empty

/-- The replies: nothing for a query, the value for a read, and the extracted address for
`extract`. -/
abbrev OraclePort.Reply : OraclePort X n → Type
  | .query => Unit
  | .read _ => Fin n → Bool
  | .extract _ => Option X

/-- The replies a blind program sees: `extract` replies nothing. -/
abbrev OraclePort.BlindReply : OraclePort X n → Type
  | .query => Unit
  | .read _ => Fin n → Bool
  | .extract _ => Unit

/-- Forget the reply of `extract`. -/
def OraclePort.forgetReply : (q : OraclePort X n) → q.Reply → q.BlindReply
  | .query, y => y
  | .read _, y => y
  | .extract _, _ => ()

/-- The cost of a call: `1` for a query or a read, and `0` for `extract`. -/
def OraclePort.cost : OraclePort X n → ℕ
  | .query => 1
  | .read _ => 1
  | .extract _ => 0

/-- The read cost of a call: `1` for a read, and `0` otherwise. -/
def OraclePort.readCost : OraclePort X n → ℕ
  | .query => 0
  | .read _ => 1
  | .extract _ => 0

theorem OraclePort.readCost_le_cost (q : OraclePort X n) : q.readCost ≤ q.cost := by
  cases q <;> simp [OraclePort.readCost, OraclePort.cost]

end Ports

/-! ### The bookkeeping -/

/-- **The bookkeeping of the oracles**: the cut `(t, x̂)`, set by the first `extract t` with the
extracted address `x̂`; the log, the addresses read after the cut whose value was `t`; and the flag
`bad`, raised when such an address is not `x̂`. -/
structure Book (X : Type) (n : ℕ) where
  /-- The target `t` and the extracted address `x̂`, once `extract` was called. -/
  cut : Option ((Fin n → Bool) × Option X)
  /-- The addresses read after the cut whose value was the target. -/
  log : Finset X
  /-- Some logged address is not the extracted one. -/
  bad : Bool

namespace Book

variable {X : Type} [DecidableEq X] {n : ℕ}

/-- The empty bookkeeping. -/
def init : Book X n :=
  ⟨none, ∅, false⟩

/-- The extracted address, `none` before the cut. -/
def xhat (b : Book X n) : Option X :=
  b.cut.bind Prod.snd

/-- **The rule of `extract t`**, with the extracted address `xh`: the first call sets the cut, a
later one changes nothing. -/
def extract (b : Book X n) (t : Fin n → Bool) (xh : Option X) : Book X n :=
  match b.cut with
  | none => ⟨some (t, xh), b.log, b.bad⟩
  | some _ => b

/-- **The rule of a read** of `x` with the value `v`: after the cut `(t, x̂)`, if `v = t`, log `x`,
and raise `bad` when `x̂ ≠ some x`. -/
def read (b : Book X n) (x : X) (v : Fin n → Bool) : Book X n :=
  match b.cut with
  | none => b
  | some (t, xh) => if v = t then ⟨b.cut, insert x b.log, b.bad || decide (xh ≠ some x)⟩ else b

/-- **The bookkeeping with the extracted address set to `ξ`** after the cut, and `bad` recomputed
from the log. Before the cut it changes nothing. -/
def fix (ξ : Option X) (b : Book X n) : Book X n :=
  match b.cut with
  | none => b
  | some (t, _) => ⟨some (t, ξ), b.log, decide (∃ x ∈ b.log, ξ ≠ some x)⟩

/-- **The invariant**: nothing is logged before the cut, and `bad` holds exactly when some logged
address is not the extracted one. -/
def Inv (b : Book X n) : Prop :=
  (b.cut = none → b.log = ∅) ∧ (b.bad = true ↔ ∃ x ∈ b.log, b.xhat ≠ some x)

omit [DecidableEq X] in
theorem inv_init : (init : Book X n).Inv :=
  ⟨fun _ => rfl, by simp [init]⟩

omit [DecidableEq X] in
theorem Inv.extract {b : Book X n} (hb : b.Inv) (t : Fin n → Bool) (xh : Option X) :
    (b.extract t xh).Inv := by
  obtain ⟨cut, log, bad⟩ := b
  rcases cut with _ | c
  · obtain ⟨h1, h2⟩ := hb
    have hl : log = ∅ := h1 rfl
    subst hl
    refine ⟨(fun h => nomatch h), ?_⟩
    simpa [Book.extract] using h2
  · exact hb

theorem Inv.read {b : Book X n} (hb : b.Inv) (x : X) (v : Fin n → Bool) : (b.read x v).Inv := by
  obtain ⟨cut, log, bad⟩ := b
  rcases cut with _ | ⟨t, xh⟩
  · exact hb
  · by_cases hv : v = t
    · obtain ⟨_, h2⟩ := hb
      simp only [Book.read, hv, ite_true]
      refine ⟨(fun h => nomatch h), ?_⟩
      simp only [xhat, Option.bind_some] at h2 ⊢
      rw [Bool.or_eq_true, h2, decide_eq_true_iff, Finset.exists_mem_insert, or_comm]
    · simp only [Book.read, hv, ite_false]
      exact hb

theorem Inv.fix {b : Book X n} (hb : b.Inv) (ξ : Option X) : (b.fix ξ).Inv := by
  obtain ⟨cut, log, bad⟩ := b
  rcases cut with _ | ⟨t, xh⟩
  · exact hb
  · exact ⟨(fun h => nomatch h), by simp [Book.fix, xhat]⟩

/-- The cut is set at most once. -/
@[simp] theorem read_cut (b : Book X n) (x : X) (v : Fin n → Bool) : (b.read x v).cut = b.cut := by
  obtain ⟨cut, log, bad⟩ := b
  rcases cut with _ | ⟨t, xh⟩
  · rfl
  · by_cases hv : v = t <;> simp [Book.read, hv]

/-- A read logs `x` exactly when it returns the target. -/
theorem read_log (b : Book X n) (x : X) (v : Fin n → Bool) :
    (b.read x v).log = if b.cut.map Prod.fst = some v then insert x b.log else b.log := by
  obtain ⟨cut, log, bad⟩ := b
  rcases cut with _ | ⟨t, xh⟩
  · rfl
  · by_cases hv : v = t
    · subst hv
      simp [Book.read]
    · simp [Book.read, hv, Ne.symm hv]

/-- **Fixing the extracted address commutes with a read.** -/
theorem fix_read (ξ : Option X) (b : Book X n) (x : X) (v : Fin n → Bool) :
    (b.fix ξ).read x v = (b.read x v).fix ξ := by
  obtain ⟨cut, log, bad⟩ := b
  rcases cut with _ | ⟨t, xh⟩
  · rfl
  · by_cases hv : v = t
    · subst hv
      simp only [Book.fix, Book.read, ite_true, Book.mk.injEq, true_and]
      rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff,
        decide_eq_true_iff, Finset.exists_mem_insert, or_comm]
    · simp [Book.fix, Book.read, hv]

omit [DecidableEq X] in
/-- After the cut, `extract` changes nothing. -/
theorem extract_of_cut {b : Book X n} {c : (Fin n → Bool) × Option X} (hb : b.cut = some c)
    (t : Fin n → Bool) (xh : Option X) : b.extract t xh = b := by
  obtain ⟨cut, log, bad⟩ := b
  subst hb
  rfl

/-- After the cut, fixing the extracted address commutes with a later `extract`. -/
theorem fix_extract_of_cut {b : Book X n} {c : (Fin n → Bool) × Option X} (hb : b.cut = some c)
    (ξ : Option X) (t : Fin n → Bool) (xh : Option X) :
    (b.fix ξ).extract t xh = (b.extract t xh).fix ξ := by
  obtain ⟨cut, log, bad⟩ := b
  subst hb
  rfl

/-- **The first `extract` with the extracted address `ξ`** is the recording `extract`, with the
extracted address then fixed to `ξ`, from the empty bookkeeping. -/
theorem init_extract (t : Fin n → Bool) (ξ : Option X) :
    (init : Book X n).extract t ξ = ((init : Book X n).extract t none).fix ξ := by
  simp [init, Book.extract, Book.fix]

/-- **`bad` after fixing the extracted address to `ξ`**, for a bookkeeping with the invariant:
some logged address is not `ξ`. -/
theorem Inv.fix_bad {b : Book X n} (hb : b.Inv) (ξ : Option X) :
    (b.fix ξ).bad = decide (∃ x ∈ b.log, ξ ≠ some x) := by
  obtain ⟨cut, log, bad⟩ := b
  rcases cut with _ | ⟨t, xh⟩
  · obtain ⟨h1, h2⟩ := hb
    have hl : log = ∅ := h1 rfl
    subst hl
    simpa [Book.fix] using h2
  · rfl

end Book

/-! ### The register of the extractable oracle -/

section Register

variable (X : Type) [Fintype X] (n : ℕ)

/-- **The register of the extractable oracle**: the database wires `X × Fin (n + 1)` (the flag of
register `x`, then its value), the `n` wires of the read scratch, and the extraction ancilla, one
wire per possible extracted address. -/
def OracleWires : Type :=
  (X × Fin (n + 1)) ⊕ (Fin n ⊕ Fin (Fintype.card (Option X)))

/-- The positions of the register's wires: the database in the order of `finProdFinEquiv`, then
the scratch, then the ancilla. -/
noncomputable instance : Wires (OracleWires X n) where
  card := Fintype.card X * (n + 1) + (n + Fintype.card (Option X))
  equiv := (Equiv.sumCongr (((Fintype.equivFin X).prodCongr (Equiv.refl _)).trans finProdFinEquiv)
    finSumFinEquiv).trans finSumFinEquiv

variable {X n}

/-- **The layout of the database** on the register: the database wires and the scratch. -/
def oracleLayout : DBLayout (OracleWires X n) X n where
  db := Function.Embedding.inl
  scr := Function.Embedding.inl.trans Function.Embedding.inr
  db_ne_scr _ _ := Sum.inl_ne_inr

/-- **The extraction ancilla** of the register. -/
def ancWires : Fin (Fintype.card (Option X)) ↪ OracleWires X n :=
  Function.Embedding.inr.trans Function.Embedding.inr

theorem oracleLayout_db_ne_ancWires (p : X × Fin (n + 1)) (j : Fin (Fintype.card (Option X))) :
    oracleLayout.db p ≠ ancWires (n := n) j :=
  Sum.inl_ne_inr

theorem oracleLayout_scr_ne_ancWires (i : Fin n) (j : Fin (Fintype.card (Option X))) :
    oracleLayout.scr i ≠ ancWires (n := n) j :=
  fun h => Sum.inl_ne_inr (Sum.inr_injective h)

end Register

/-! ### The extraction gate -/

section Extraction

variable {X : Type} [Fintype X] {n : ℕ}

/-- **The code of an extracted address**: one-hot, one ancilla wire per value of `Option X`. -/
noncomputable def optCode (ξ : Option X) : Fin (Fintype.card (Option X)) → Bool :=
  fun i => decide (Fintype.equivFin (Option X) ξ = i)

theorem optCode_injective : Function.Injective (optCode (X := X)) := by
  intro ξ ξ' h
  have h' := congrFun h (Fintype.equivFin (Option X) ξ)
  simp only [optCode, decide_true] at h'
  exact (Fintype.equivFin (Option X)).injective (of_decide_eq_true h'.symm).symm

/-- The decoding of the ancilla: the address of a code word, and `none` off the code. -/
noncomputable def optDecode (c : Fin (Fintype.card (Option X)) → Bool) : Option X :=
  Function.invFun optCode c

@[simp] theorem optDecode_optCode (ξ : Option X) : optDecode (optCode ξ) = ξ :=
  Function.leftInverse_invFun optCode_injective ξ

/-- The database wires in the order of `dbEnum`, read as the registers. -/
noncomputable def dbDecode (y : Fin (Fintype.card X * (n + 1)) → Bool) : DenseWires X n :=
  fun x i => y (finProdFinEquiv (Fintype.equivFin X x, i))

variable [LinearOrder X]

/-- **The extraction gate** of the target `t` on the database wires, in the order of `dbEnum`,
and the ancilla: `|y⟩|c⟩ ↦ |y⟩|c ⊕ code (firstHit_t y)⟩`, junk read as `⊥`, as in
`DBLayout.firstHitMeas`. -/
noncomputable def extractGate (t : Fin n → Bool) :
    Gate (Fintype.card X * (n + 1) + Fintype.card (Option X)) :=
  xorGate fun y => optCode (firstHit (valueHit t) (dbDecode y))

end Extraction

/-! ### The activations and the machines -/

section Machines

variable {X : Type} [Fintype X] [LinearOrder X] {n a : ℕ}

/-- The wires of the query gate in an activation: the lent address and output wires, then the
database in the order of `dbEnum`, the order of `DBLayout.queryEmb`. -/
noncomputable def queryActWires :
    Fin (a + n + Fintype.card X * (n + 1)) ↪ OracleWires X n ⊕ Fin (a + n) :=
  appendEmb Function.Embedding.inr (oracleLayout.dbEnum.trans Function.Embedding.inl)
    fun _ _ => Sum.inr_ne_inl

/-- **A query activation**: the query gate `queryGate n addr` on the lent wires and the
database. -/
noncomputable def queryAct (addr : (Fin a → Bool) → Option X) (b : Book X n) :
    ProbOracleComp (ClosedPorts (OracleWires X n ⊕ Fin (a + n))) (Unit × Book X n) :=
  PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨a + n + Fintype.card X * (n + 1), queryActWires,
    .unitary (queryGate n addr)⟩)) fun _ => pure ((), b)

/-- **A read activation** of `x`: the read step of the layout, replying the measured value `v`,
with the bookkeeping updated by the read. -/
noncomputable def readAct (x : X) (b : Book X n) :
    ProbOracleComp (ClosedPorts (OracleWires X n ⊕ Empty)) ((Fin n → Bool) × Book X n) :=
  (oracleLayout.map Function.Embedding.inl).readStep x fun v => pure (v, b.read x v)

/-- The wires of the extraction gate in an activation: the database in the order of `dbEnum`, then
the ancilla. -/
noncomputable def extractActWires :
    Fin (Fintype.card X * (n + 1) + Fintype.card (Option X)) ↪ OracleWires X n ⊕ Empty :=
  (appendEmb oracleLayout.dbEnum ancWires fun _ _ => Sum.inl_ne_inr).trans
    Function.Embedding.inl

/-- **The extraction activation** of the target `t`: the extraction gate, a measurement of the
ancilla with the outcome `c`, the reset of the ancilla by `xorConstGate c`, and the reply
`x̂ = decode c`, recorded in the bookkeeping. -/
noncomputable def extractAct (t : Fin n → Bool) (b : Book X n) :
    ProbOracleComp (ClosedPorts (OracleWires X n ⊕ Empty)) (Option X × Book X n) :=
  PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨_, extractActWires, .unitary (extractGate t)⟩))
    fun _ => PFunctor.FreeM.liftBind
      (Sum.inr (Sum.inl ⟨_, ancWires.trans Function.Embedding.inl, .measure⟩)) fun c =>
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨_, ancWires.trans Function.Embedding.inl,
        .unitary (xorConstGate c)⟩)) fun _ => pure (optDecode c, b.extract t (optDecode c))

variable (n) (addr : (Fin a → Bool) → Option X)

/-- **The table oracle**: a uniform table `T` and the bookkeeping. A query applies the table
query gate `tableQueryGate addr T` to the lent wires, a read of `x` replies `T x`, and `extract`
records the cut with `x̂ = none` and replies `none`. -/
noncomputable abbrev TableOracle : QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty
    (OraclePort.Lend (X := X) (n := n) a) OraclePort.Reply where
  State := Table (fun _ : X => Fin n → Bool) × Book X n
  init := (fun T => (T, Book.init)) <$> ProbComp.uniform _
  handle
    | .query => fun s => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨a + n, Function.Embedding.inr,
        .unitary (tableQueryGate addr s.1)⟩)) fun _ => pure ((), s)
    | .read x => fun s => pure (s.1 x, (s.1, s.2.read x (s.1 x)))
    | .extract t => fun s => pure (none, (s.1, s.2.extract t none))

/-- **The recording oracle** (the hybrid `G1`): the extractable oracle's queries and reads, with
an `extract` that only records the target, with `x̂ = none`, and replies `none`. -/
noncomputable abbrev RecordingOracle : QMachine (OracleWires X n) (fun _ : Empty => Empty)
    OracleSpec.empty (OraclePort.Lend (X := X) (n := n) a) OraclePort.Reply where
  State := Book X n
  init := pure Book.init
  handle
    | .query => fun b => queryAct addr b
    | .read x => fun b => readAct x b
    | .extract t => fun b => pure (none, b.extract t none)

/-- **The extractable oracle**: the compressed database, a query is the query gate on the lent
wires and the database, a read is the read step, and the first `extract t` runs the extraction
activation and replies the extracted address. A later `extract` changes nothing and replies
`none`. -/
noncomputable abbrev ExtractableOracle : QMachine (OracleWires X n) (fun _ : Empty => Empty)
    OracleSpec.empty (OraclePort.Lend (X := X) (n := n) a) OraclePort.Reply where
  State := Book X n
  init := pure Book.init
  handle
    | .query => fun b => queryAct addr b
    | .read x => fun b => readAct x b
    | .extract t => fun b =>
      match b.cut with
      | none => extractAct t b
      | some _ => pure (none, b)

end Machines

/-- **`forget`**: the machine whose `extract` replies nothing. -/
def forget {X : Type} {n a : ℕ} {O : Type} (M : QMachine O (fun _ : Empty => Empty)
    OracleSpec.empty (OraclePort.Lend (X := X) (n := n) a) OraclePort.Reply) :
    QMachine O (fun _ : Empty => Empty) OracleSpec.empty (OraclePort.Lend (X := X) (n := n) a)
      OraclePort.BlindReply :=
  M.mapReply OraclePort.forgetReply

section LiftReply

variable {ιE : Type} {LE : ιE → Type} {E E' : ιE → Type} {WZ β : Type}
  (f : (q : ιE) → E q → E' q)

private theorem liftReply_sample_bind (k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp (QPorts WZ LE E') β) :
    liftReply f (OracleComp.query (spec := probOracleSpec (QPorts WZ LE E')) (Sum.inl k) >>=
        cont) =
      OracleComp.query (spec := probOracleSpec (QPorts WZ LE E)) (Sum.inl k) >>= fun i =>
        liftReply f (cont i) :=
  rfl

private theorem liftReply_op_bind (op : QOp WZ)
    (cont : QDevice WZ op → ProbOracleComp (QPorts WZ LE E') β) :
    liftReply f (OracleComp.query (spec := probOracleSpec (QPorts WZ LE E'))
        (Sum.inr (Sum.inl op)) >>= cont) =
      OracleComp.query (spec := probOracleSpec (QPorts WZ LE E)) (Sum.inr (Sum.inl op)) >>=
        fun x => liftReply f (cont x) :=
  rfl

private theorem liftReply_port_bind (q : ιE) (l : LE q ↪ WZ)
    (cont : E' q → ProbOracleComp (QPorts WZ LE E') β) :
    liftReply f (OracleComp.query (spec := probOracleSpec (QPorts WZ LE E'))
        (Sum.inr (Sum.inr ⟨q, l⟩)) >>= cont) =
      OracleComp.query (spec := probOracleSpec (QPorts WZ LE E)) (Sum.inr (Sum.inr ⟨q, l⟩)) >>=
        fun x => liftReply f (cont (f q x)) :=
  rfl

end LiftReply

/-! ### The joint register -/

section Joint

variable {X : Type} [Fintype X] [LinearOrder X] {n a : ℕ} (WZ : Type) [Wires WZ]

/-- The ports of the oracles, for a program with wires `WZ`. -/
abbrev OraclePorts (X : Type) (n a : ℕ) (WZ : Type) :=
  QPorts WZ (OraclePort.Lend (X := X) (n := n) a) OraclePort.Reply

/-- The ports of the oracles as a blind program sees them. -/
abbrev BlindPorts (X : Type) (n a : ℕ) (WZ : Type) :=
  QPorts WZ (OraclePort.Lend (X := X) (n := n) a) OraclePort.BlindReply

/-- **The layout of the joint register** of a program with wires `WZ` and the extractable oracle:
the oracle's database and scratch, on the right. -/
noncomputable def jointLayout : DBLayout (WZ ⊕ OracleWires X n) X n :=
  oracleLayout.map Function.Embedding.inr

/-- **The program's wires**, in the table oracle's joint register `WZ ⊕ Empty`, into the
extractable oracle's. -/
def progEmb : WZ ⊕ Empty ↪ WZ ⊕ OracleWires X n :=
  Function.Embedding.sumMap (Function.Embedding.refl WZ) Function.Embedding.ofIsEmpty

omit [LinearOrder X] in
/-- The program's wires are not the oracle's. -/
theorem avoids_progEmb : (jointLayout (X := X) (n := n) WZ).Avoids (progEmb WZ) := by
  rintro (w | e)
  · exact ⟨fun _ => Sum.inl_ne_inr, fun _ => Sum.inl_ne_inr⟩
  · exact e.elim

/-- The extraction ancilla in the joint register. -/
def jointAnc : Fin (Fintype.card (Option X)) ↪ WZ ⊕ OracleWires X n :=
  ancWires.trans Function.Embedding.inr

/-- The wires of the extraction gate in the joint register: the database in the order of `dbEnum`,
then the ancilla. -/
noncomputable def jointExtractWires :
    Fin (Fintype.card X * (n + 1) + Fintype.card (Option X)) ↪ WZ ⊕ OracleWires X n :=
  appendEmb (jointLayout WZ).dbEnum (jointAnc WZ) fun _ _ h =>
    Sum.inl_ne_inr (Sum.inr_injective h)

variable {WZ}

/-- The address wires of a query lending `l`. -/
def lentAddr (l : Fin (a + n) ↪ WZ) : Fin a ↪ WZ ⊕ OracleWires X n :=
  (Fin.castAddEmb n).trans (l.trans Function.Embedding.inl)

/-- The output wires of a query lending `l`. -/
def lentOut (l : Fin (a + n) ↪ WZ) : Fin n ↪ WZ ⊕ OracleWires X n :=
  (Fin.natAddEmb a).trans (l.trans Function.Embedding.inl)

omit [LinearOrder X] in
theorem queryWires_lent (l : Fin (a + n) ↪ WZ) :
    (jointLayout (X := X) WZ).QueryWires (lentAddr l) (lentOut l) := by
  refine ⟨⟨fun _ _ => Sum.inl_ne_inr, fun _ _ => Sum.inl_ne_inr⟩,
    ⟨fun _ _ => Sum.inl_ne_inr, fun _ _ => Sum.inl_ne_inr⟩, fun i j h => ?_⟩
  have h' := l.injective (Sum.inl_injective h)
  have h2 : (i : ℕ) = a + j := by simpa using congrArg Fin.val h'
  omega

omit [LinearOrder X] in
/-- The program's wires are not the oracle's. -/
theorem ownsNot_inl {k : ℕ} (w : Fin k ↪ WZ) :
    (jointLayout (X := X) (n := n) WZ).OwnsNot (w.trans Function.Embedding.inl) :=
  ⟨fun _ _ => Sum.inl_ne_inr, fun _ _ => Sum.inl_ne_inr⟩

omit [LinearOrder X] in
theorem queryActWires_castAdd (i : Fin (a + n)) :
    queryActWires (X := X) (Fin.castAdd _ i) = Sum.inr i :=
  appendEmb_castAdd _ _ _ i

omit [LinearOrder X] in
theorem queryActWires_natAdd (k : Fin (Fintype.card X * (n + 1))) :
    queryActWires (X := X) (a := a) (Fin.natAdd _ k) = Sum.inl (oracleLayout.dbEnum k) :=
  appendEmb_natAdd _ _ _ k

omit [LinearOrder X] in
theorem extractActWires_castAdd (k : Fin (Fintype.card X * (n + 1))) :
    extractActWires (X := X) (n := n) (Fin.castAdd _ k) = Sum.inl (oracleLayout.dbEnum k) :=
  congrArg Sum.inl (appendEmb_castAdd _ _ _ k)

omit [LinearOrder X] in
theorem extractActWires_natAdd (j : Fin (Fintype.card (Option X))) :
    extractActWires (X := X) (n := n) (Fin.natAdd _ j) = Sum.inl (ancWires j) :=
  congrArg Sum.inl (appendEmb_natAdd _ _ _ j)

omit [LinearOrder X] in
/-- **The resolved query wires are the layout's**: the lent address and output wires, then the
database in the order of `dbEnum`. -/
theorem queryEmb_lent (l : Fin (a + n) ↪ WZ) {aw : Fin a ↪ WZ ⊕ OracleWires X n}
    {ow : Fin n ↪ WZ ⊕ OracleWires X n} (haw : ∀ i, aw i = lentAddr l i)
    (how : ∀ j, ow j = lentOut l j) (hq : (jointLayout WZ).QueryWires aw ow) :
    (jointLayout WZ).queryEmb aw ow hq = queryActWires.trans (resolve l) := by
  ext i
  induction i using Fin.addCases with
  | left i =>
    rw [Function.Embedding.trans_apply, queryActWires_castAdd]
    induction i using Fin.addCases with
    | left i =>
      simp only [DBLayout.queryEmb, appendEmb_castAdd, haw]
      rfl
    | right i =>
      simp only [DBLayout.queryEmb, appendEmb_castAdd, appendEmb_natAdd, how]
      rfl
  | right i =>
    rw [Function.Embedding.trans_apply, queryActWires_natAdd]
    simp only [DBLayout.queryEmb, appendEmb_natAdd]
    rfl

omit [LinearOrder X] in
/-- The resolved wires of the extraction gate. -/
theorem extractActWires_resolve (l : Empty ↪ WZ) :
    (extractActWires (X := X) (n := n)).trans (resolve l) = jointExtractWires WZ := by
  ext i
  induction i using Fin.addCases with
  | left i =>
    rw [Function.Embedding.trans_apply, extractActWires_castAdd, jointExtractWires,
      appendEmb_castAdd]
    rfl
  | right i =>
    rw [Function.Embedding.trans_apply, extractActWires_natAdd, jointExtractWires,
      appendEmb_natAdd]
    rfl

/-- **The resolved read activation** is the read step of the joint layout. -/
theorem simulate_readAct (l : Empty ↪ WZ) (x : X) (b : Book X n) :
    ProbOracleComp.simulate (wireMap (resolve l)) (readAct x b) =
      (jointLayout WZ).readStep x fun v => pure (v, b.read x v) :=
  (oracleLayout.map Function.Embedding.inl).simulate_wireMap_readStep (resolve l) x _

end Joint

/-! ### The runs of the oracles as closed programs -/

section Runs

variable {X : Type} [Fintype X] [LinearOrder X] {n a : ℕ} (addr : (Fin a → Bool) → Option X)
  {WZ : Type} [Wires WZ] {β : Type}

/-! #### One port call -/

omit [Wires WZ] in
private theorem table_runFrom_query (l : Fin (a + n) ↪ WZ)
    (cont : Unit → ProbOracleComp (OraclePorts X n a WZ) β)
    (T : Table fun _ : X => Fin n → Bool) (b : Book X n) :
    ((TableOracle n addr).host WZ).runFrom (OracleComp.query
        (spec := probOracleSpec (OraclePorts X n a WZ)) (Sum.inr (Sum.inr ⟨.query, l⟩)) >>= cont)
        (T, b) =
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨a + n, Function.Embedding.inr.trans (resolve l),
        .unitary (tableQueryGate addr T)⟩)) fun _ =>
          ((TableOracle n addr).host WZ).runFrom (cont ()) (T, b) := by
  rw [host_runFrom_port_bind]
  rfl

omit [Wires WZ] in
private theorem table_runFrom_read (x : X) (l : Empty ↪ WZ)
    (cont : (Fin n → Bool) → ProbOracleComp (OraclePorts X n a WZ) β)
    (T : Table fun _ : X => Fin n → Bool) (b : Book X n) :
    ((TableOracle n addr).host WZ).runFrom (OracleComp.query
        (spec := probOracleSpec (OraclePorts X n a WZ)) (Sum.inr (Sum.inr ⟨.read x, l⟩)) >>= cont)
        (T, b) =
      ((TableOracle n addr).host WZ).runFrom (cont (T x)) (T, b.read x (T x)) := by
  rw [host_runFrom_port_bind]
  rfl

omit [Wires WZ] in
private theorem table_runFrom_extract (t : Fin n → Bool) (l : Empty ↪ WZ)
    (cont : Option X → ProbOracleComp (OraclePorts X n a WZ) β)
    (T : Table fun _ : X => Fin n → Bool) (b : Book X n) :
    ((TableOracle n addr).host WZ).runFrom (OracleComp.query
        (spec := probOracleSpec (OraclePorts X n a WZ)) (Sum.inr (Sum.inr ⟨.extract t, l⟩)) >>=
        cont) (T, b) =
      ((TableOracle n addr).host WZ).runFrom (cont none) (T, b.extract t none) := by
  rw [host_runFrom_port_bind]
  rfl

omit [Wires WZ] in
private theorem recording_runFrom_query (l : Fin (a + n) ↪ WZ)
    (cont : Unit → ProbOracleComp (OraclePorts X n a WZ) β) (b : Book X n) :
    ((RecordingOracle n addr).host WZ).runFrom (OracleComp.query
        (spec := probOracleSpec (OraclePorts X n a WZ)) (Sum.inr (Sum.inr ⟨.query, l⟩)) >>= cont)
        b =
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨a + n + Fintype.card X * (n + 1),
        queryActWires.trans (resolve l), .unitary (queryGate n addr)⟩)) fun _ =>
          ((RecordingOracle n addr).host WZ).runFrom (cont ()) b := by
  rw [host_runFrom_port_bind]
  rfl

private theorem recording_runFrom_read (x : X) (l : Empty ↪ WZ)
    (cont : (Fin n → Bool) → ProbOracleComp (OraclePorts X n a WZ) β) (b : Book X n) :
    ((RecordingOracle n addr).host WZ).runFrom (OracleComp.query
        (spec := probOracleSpec (OraclePorts X n a WZ)) (Sum.inr (Sum.inr ⟨.read x, l⟩)) >>= cont)
        b =
      (jointLayout WZ).readStep x fun v =>
        ((RecordingOracle n addr).host WZ).runFrom (cont v) (b.read x v) := by
  rw [host_runFrom_port_bind]
  change ProbOracleComp.simulate (wireMap (resolve l)) (readAct x b) >>= _ = _
  rw [simulate_readAct]
  rfl

omit [Wires WZ] in
private theorem recording_runFrom_extract (t : Fin n → Bool) (l : Empty ↪ WZ)
    (cont : Option X → ProbOracleComp (OraclePorts X n a WZ) β) (b : Book X n) :
    ((RecordingOracle n addr).host WZ).runFrom (OracleComp.query
        (spec := probOracleSpec (OraclePorts X n a WZ)) (Sum.inr (Sum.inr ⟨.extract t, l⟩)) >>=
        cont) b =
      ((RecordingOracle n addr).host WZ).runFrom (cont none) (b.extract t none) := by
  rw [host_runFrom_port_bind]
  rfl

omit [Wires WZ] in
private theorem extractable_runFrom_query (l : Fin (a + n) ↪ WZ)
    (cont : Unit → ProbOracleComp (OraclePorts X n a WZ) β) (b : Book X n) :
    ((ExtractableOracle n addr).host WZ).runFrom (OracleComp.query
        (spec := probOracleSpec (OraclePorts X n a WZ)) (Sum.inr (Sum.inr ⟨.query, l⟩)) >>= cont)
        b =
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨a + n + Fintype.card X * (n + 1),
        queryActWires.trans (resolve l), .unitary (queryGate n addr)⟩)) fun _ =>
          ((ExtractableOracle n addr).host WZ).runFrom (cont ()) b := by
  rw [host_runFrom_port_bind]
  rfl

private theorem extractable_runFrom_read (x : X) (l : Empty ↪ WZ)
    (cont : (Fin n → Bool) → ProbOracleComp (OraclePorts X n a WZ) β) (b : Book X n) :
    ((ExtractableOracle n addr).host WZ).runFrom (OracleComp.query
        (spec := probOracleSpec (OraclePorts X n a WZ)) (Sum.inr (Sum.inr ⟨.read x, l⟩)) >>= cont)
        b =
      (jointLayout WZ).readStep x fun v =>
        ((ExtractableOracle n addr).host WZ).runFrom (cont v) (b.read x v) := by
  rw [host_runFrom_port_bind]
  change ProbOracleComp.simulate (wireMap (resolve l)) (readAct x b) >>= _ = _
  rw [simulate_readAct]
  rfl

omit [Wires WZ] in
private theorem extractable_runFrom_extract_of_cut (t : Fin n → Bool) (l : Empty ↪ WZ)
    (cont : Option X → ProbOracleComp (OraclePorts X n a WZ) β) {b : Book X n}
    {c : (Fin n → Bool) × Option X} (hb : b.cut = some c) :
    ((ExtractableOracle n addr).host WZ).runFrom (OracleComp.query
        (spec := probOracleSpec (OraclePorts X n a WZ)) (Sum.inr (Sum.inr ⟨.extract t, l⟩)) >>=
        cont) b =
      ((ExtractableOracle n addr).host WZ).runFrom (cont none) b := by
  rw [host_runFrom_port_bind]
  obtain ⟨cut, log, bad⟩ := b
  subst hb
  rfl

/-! #### The bridge form -/

/-- A map passes into the continuation of a step. -/
private theorem map_liftBind {P : PFunctor} {γ δ : Type _} (f : γ → δ) (qq : P.A)
    (cont : P.B qq → P.FreeM γ) :
    f <$> PFunctor.FreeM.liftBind qq cont = PFunctor.FreeM.liftBind qq fun i => f <$> cont i :=
  rfl

/-- Runs of the table oracle that are equal for every table are coupled alike. -/
private theorem couples_congr_left {α : Type} {q r : ℕ}
    {Y₁ Y₂ : Table (fun _ : X => Fin n → Bool) → ProbOracleComp (ClosedPorts (WZ ⊕ Empty)) α}
    {Y' : ProbOracleComp (ClosedPorts (WZ ⊕ OracleWires X n)) α} (h : ∀ T, Y₁ T = Y₂ T)
    (hc : Couples (jointLayout WZ) (progEmb WZ) q r Y₂ Y') :
    Couples (jointLayout WZ) (progEmb WZ) q r Y₁ Y' := by
  rw [funext h]
  exact hc

/-- **The table oracle's runs and the recording oracle's run are coupled** (the handler transfer):
for a program `Z` with at most `q` queries and reads, `r` of them reads, the runs of `Z` against
the table oracle, one per table `T`, with the table dropped from the final state, and the run of
`Z` against the recording oracle, from the same bookkeeping `b`, satisfy `Couples` along the
program's wires `progEmb`. -/
theorem couples_runFrom {Z : ProbOracleComp (OraclePorts X n a WZ) β} {q r : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost OraclePort.cost) Z q)
    (hZr : OracleComp.IsCostBounded (portCost OraclePort.readCost) Z r) (b : Book X n) :
    Couples (jointLayout WZ) (progEmb WZ) q r
      (fun T => (fun ⟨out, _, book⟩ => (out, book)) <$>
        ((TableOracle n addr).host WZ).runFrom Z (T, b))
      (((RecordingOracle n addr).host WZ).runFrom Z b) := by
  induction Z using PFunctor.FreeM.rec generalizing q r b with
  | pure z => exact .pure (z, b)
  | liftBind qq cont ih =>
    obtain ⟨hq1, hq⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hZ
    obtain ⟨hr1, hr⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hZr
    change Couples _ _ q r (fun T => (fun ⟨out, _, book⟩ => (out, book)) <$>
        ((TableOracle n addr).host WZ).runFrom (OracleComp.query
          (spec := probOracleSpec (OraclePorts X n a WZ)) qq >>= cont) (T, b))
      (((RecordingOracle n addr).host WZ).runFrom (OracleComp.query
        (spec := probOracleSpec (OraclePorts X n a WZ)) qq >>= cont) b)
    rcases qq with k | (⟨k, w, U | _⟩ | ⟨p, l⟩)
    · rw [host_runFrom_sample_bind]
      refine couples_congr_left (fun T => by
          rw [host_runFrom_sample_bind]
          exact map_liftBind _ _ _)
        (.mono (Nat.sub_le _ _) (Nat.sub_le _ _) (.sample k
          (fun T i => (fun ⟨out, _, book⟩ => (out, book)) <$>
            ((TableOracle n addr).host WZ).runFrom (cont i) (T, b)) _
          fun i => ih i (hZ := hq i) (hZr := hr i) (b := b)))
    · rw [host_runFrom_op_bind]
      refine couples_congr_left (fun T => by
          rw [host_runFrom_op_bind]
          exact map_liftBind _ _ _)
        (.mono (Nat.sub_le _ _) (Nat.sub_le _ _) (.same (w.trans Function.Embedding.inl) U
          (fun T _ => (fun ⟨out, _, book⟩ => (out, book)) <$>
            ((TableOracle n addr).host WZ).runFrom (cont ()) (T, b)) _
          (ih () (hZ := hq ()) (hZr := hr ()) (b := b))))
    · rw [host_runFrom_op_bind]
      refine couples_congr_left (fun T => by
          rw [host_runFrom_op_bind]
          exact map_liftBind _ _ _)
        (.mono (Nat.sub_le _ _) (Nat.sub_le _ _) (.measure (w.trans Function.Embedding.inl)
          (fun T x => (fun ⟨out, _, book⟩ => (out, book)) <$>
            ((TableOracle n addr).host WZ).runFrom (cont x) (T, b)) _
          fun x => ih x (hZ := hq x) (hZr := hr x) (b := b)))
    · cases p with
      | query =>
        rw [recording_runFrom_query]
        have hqw : (jointLayout (X := X) (n := n) WZ).QueryWires
            (((Fin.castAddEmb n).trans (l.trans Function.Embedding.inl)).trans (progEmb WZ))
            (((Fin.natAddEmb a).trans (l.trans Function.Embedding.inl)).trans (progEmb WZ)) :=
          queryWires_lent l
        have h := Couples.query (L := jointLayout WZ) (ι := progEmb WZ)
          ((Fin.castAddEmb n).trans (l.trans Function.Embedding.inl))
          ((Fin.natAddEmb a).trans (l.trans Function.Embedding.inl)) hqw addr
          (fun T _ => (fun ⟨out, _, book⟩ => (out, book)) <$>
            ((TableOracle n addr).host WZ).runFrom (cont ()) (T, b))
          (fun _ => ((RecordingOracle n addr).host WZ).runFrom (cont ()) b)
          (ih () (hZ := hq ()) (hZr := hr ()) (b := b))
        rw [appendEmb_lent, queryEmb_lent l
          (aw := ((Fin.castAddEmb n).trans (l.trans Function.Embedding.inl)).trans (progEmb WZ))
          (ow := ((Fin.natAddEmb a).trans (l.trans Function.Embedding.inl)).trans (progEmb WZ))
          (fun _ => rfl) (fun _ => rfl)] at h
        refine couples_congr_left (fun T => by
            rw [table_runFrom_query]
            exact map_liftBind _ _ _)
          (.mono ?_ (Nat.sub_le _ _) h)
        change 1 ≤ q at hq1
        change q - 1 + 1 ≤ q
        omega
      | read x =>
        rw [recording_runFrom_read]
        have h := Couples.read (L := jointLayout WZ) (ι := progEmb WZ) x
          (fun v T => (fun ⟨out, _, book⟩ => (out, book)) <$>
            ((TableOracle n addr).host WZ).runFrom (cont v) (T, b.read x v))
          (fun v => ((RecordingOracle n addr).host WZ).runFrom (cont v) (b.read x v))
          fun v => ih v (hZ := hq v) (hZr := hr v) (b := b.read x v)
        refine couples_congr_left (fun T => by rw [table_runFrom_read]) (.mono ?_ ?_ h)
        · change 1 ≤ q at hq1
          change q - 1 + 1 ≤ q
          omega
        · change 1 ≤ r at hr1
          change r - 1 + 1 ≤ r
          omega
      | extract t =>
        rw [recording_runFrom_extract]
        exact couples_congr_left (fun T => by rw [table_runFrom_extract])
          (.mono (Nat.sub_le _ _) (Nat.sub_le _ _)
            (ih none (hZ := hq none) (hZr := hr none) (b := b.extract t none)))

/-- **The recording oracle's run is local to the database**, with the program's counts. -/
theorem dbLocal_runFrom {Z : ProbOracleComp (OraclePorts X n a WZ) β} {q r : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost OraclePort.cost) Z q)
    (hZr : OracleComp.IsCostBounded (portCost OraclePort.readCost) Z r) (b : Book X n) :
    DBLocal (jointLayout WZ) q r (((RecordingOracle n addr).host WZ).runFrom Z b) :=
  (couples_runFrom addr hZ hZr b).dbLocal (avoids_progEmb WZ)

/-! #### The logged form -/

/-- **The recording oracle's run is logged** (`Logged`), with the target and the log read from the
final bookkeeping: from a bookkeeping with nothing logged before the cut, at its target and its
log. -/
theorem logged_runFrom {Z : ProbOracleComp (OraclePorts X n a WZ) β} {q r : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost OraclePort.cost) Z q)
    (hZr : OracleComp.IsCostBounded (portCost OraclePort.readCost) Z r) (b : Book X n)
    (hb : b.cut = none → b.log = ∅) :
    Logged (jointLayout WZ) (fun o : β × Book X n => o.2.cut.map Prod.fst) (fun o => o.2.log)
      (b.cut.map Prod.fst) b.log q r (((RecordingOracle n addr).host WZ).runFrom Z b) := by
  induction Z using PFunctor.FreeM.rec generalizing q r b with
  | pure z => exact .pure (z, b) rfl subset_rfl
  | liftBind qq cont ih =>
    obtain ⟨hq1, hq⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hZ
    obtain ⟨hr1, hr⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hZr
    change Logged _ _ _ _ _ q r (((RecordingOracle n addr).host WZ).runFrom (OracleComp.query
      (spec := probOracleSpec (OraclePorts X n a WZ)) qq >>= cont) b)
    rcases qq with k | (⟨k, w, U | _⟩ | ⟨p, l⟩)
    · rw [host_runFrom_sample_bind]
      exact .mono (Nat.sub_le _ _) (Nat.sub_le _ _)
        (.sample k _ fun i => ih i (hZ := hq i) (hZr := hr i) (b := b) (hb := hb))
    · rw [host_runFrom_op_bind]
      exact .mono (Nat.sub_le _ _) (Nat.sub_le _ _)
        (.same (w.trans Function.Embedding.inl) (ownsNot_inl w) U _
          (ih () (hZ := hq ()) (hZr := hr ()) (b := b) (hb := hb)))
    · rw [host_runFrom_op_bind]
      exact .mono (Nat.sub_le _ _) (Nat.sub_le _ _)
        (.measure (w.trans Function.Embedding.inl) (ownsNot_inl w) _ fun x =>
          ih x (hZ := hq x) (hZr := hr x) (b := b) (hb := hb))
    · cases p with
      | query =>
        rw [recording_runFrom_query]
        have h := Logged.query _ _ (queryWires_lent l) addr
          (fun _ => ((RecordingOracle n addr).host WZ).runFrom (cont ()) b)
          (ih () (hZ := hq ()) (hZr := hr ()) (b := b) (hb := hb))
        rw [queryEmb_lent l (fun _ => rfl) (fun _ => rfl)] at h
        refine .mono ?_ (Nat.sub_le _ _) h
        change 1 ≤ q at hq1
        change q - 1 + 1 ≤ q
        omega
      | read x =>
        rw [recording_runFrom_read]
        refine .mono ?_ ?_ (Logged.read (q := q - 1) (r := r - 1) x _ fun v => ?_)
        · change 1 ≤ q at hq1
          omega
        · change 1 ≤ r at hr1
          omega
        have h := ih v (hZ := hq v) (hZr := hr v) (b := b.read x v) (hb := fun hc => by
          rw [Book.read_cut] at hc
          simp [Book.read_log, hc, hb hc])
        rwa [Book.read_cut, Book.read_log] at h
      | extract t =>
        rw [recording_runFrom_extract]
        refine .mono (Nat.sub_le q 0) (Nat.sub_le r 0) ?_
        obtain ⟨cut, log, bad⟩ := b
        rcases cut with _ | c
        · obtain rfl : log = ∅ := hb rfl
          exact .cut t (ih none (hZ := hq none) (hZr := hr none)
            (b := Book.extract ⟨none, ∅, bad⟩ t none) (hb := fun h => nomatch h))
        · exact ih none (hZ := hq none) (hZr := hr none)
            (b := Book.extract ⟨some c, log, bad⟩ t none) (hb := fun h => nomatch h)

end Runs

/-! ### Measuring at the cut against measuring at the end -/

section CutForm

variable {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α β : Type} {p : ℕ}

/-- **The wires `w` are `0`**: the vector vanishes on the basis states whose bits on `w` are not
all `0`. -/
def WiresZero (w : Fin p ↪ V) (φ : EuclideanSpace ℂ (ClosedDev V Ref)) : Prop :=
  ∀ z : ClosedDev V Ref, z.1 ∘ (w.trans (Wires.equiv (W := V)).toEmbedding) ≠ (fun _ => false) →
    φ.ofLp z = 0

/-- An operator whose entries vanish between basis states with different bits on `w` keeps the
wires `w` at `0`. -/
theorem wiresZero_toEuclideanLin {w : Fin p ↪ V}
    {B : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ}
    (hB : ∀ z z', B z z' ≠ 0 → z.1 ∘ (w.trans (Wires.equiv (W := V)).toEmbedding) =
      z'.1 ∘ (w.trans (Wires.equiv (W := V)).toEmbedding))
    {φ : EuclideanSpace ℂ (ClosedDev V Ref)} (hφ : WiresZero w φ) :
    WiresZero w (B.toEuclideanLin φ) := by
  intro z hz
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
  refine Finset.sum_eq_zero fun z' _ => ?_
  by_cases h : B z z' = 0
  · rw [h, zero_mul]
  · rw [hφ z' fun h' => hz ((hB z z' h).trans h'), mul_zero]

omit [Fintype Ref] in
/-- A gate on wires that miss `w` never changes the bits on `w`. -/
theorem bits_eq_of_placedGate {w : Fin p ↪ V} {k : ℕ} {w' : Fin k ↪ V} (hw : ∀ i j, w' i ≠ w j)
    (U : Gate k) (z z' : ClosedDev V Ref) (h : placedGate Ref w' U z z' ≠ 0) :
    z.1 ∘ (w.trans (Wires.equiv (W := V)).toEmbedding) =
      z'.1 ∘ (w.trans (Wires.equiv (W := V)).toEmbedding) := by
  obtain ⟨z, r⟩ := z
  obtain ⟨z', r'⟩ := z'
  rw [placedGate, kronecker_apply, place_apply] at h
  by_cases hc : ∀ j, (¬∃ i, (w'.trans (Wires.equiv (W := V)).toEmbedding) i = j) → z j = z' j
  · funext i
    refine hc _ ?_
    rintro ⟨i', hi'⟩
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at hi'
    exact hw i' i ((Wires.equiv (W := V)).injective hi')
  · rw [ite_eq_right hc, zero_mul] at h
    exact absurd rfl h

omit [Fintype Ref] in
/-- A measurement outcome never changes the bits of any wires. -/
theorem bits_eq_of_placedOutcome (w : Fin p ↪ V) {k : ℕ} (w' : Fin k ↪ V) (v : Fin k → Bool)
    (z z' : ClosedDev V Ref) (h : placedOutcome Ref w' v z z' ≠ 0) :
    z.1 ∘ (w.trans (Wires.equiv (W := V)).toEmbedding) =
      z'.1 ∘ (w.trans (Wires.equiv (W := V)).toEmbedding) := by
  obtain ⟨z, r⟩ := z
  obtain ⟨z', r'⟩ := z'
  rw [placedOutcome, kronecker_apply, outcomeProjection_eq_diagonal] at h
  by_cases hzz : z = z'
  · subst hzz
    rfl
  · rw [diagonal_apply_ne _ hzz, zero_mul] at h
    exact absurd rfl h

/-- **Postprocessing the output** is scoring the composite. -/
theorem histMass_map (g : α → β) (Y : ProbOracleComp (ClosedPorts V) α)
    (u : EuclideanSpace ℂ (ClosedDev V Ref)) (s : β → ℝ) :
    histMass (g <$> Y) u s = histMass Y u (s ∘ g) := by
  induction Y using PFunctor.FreeM.rec generalizing u with
  | pure a =>
    rw [show g <$> (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) =
      PFunctor.FreeM.pure (g a) from rfl, histMass_pure, histMass_pure]
    rfl
  | liftBind qq cont ih =>
    rcases qq with k | (⟨k, w, U | _⟩ | ⟨⟨⟩, _⟩)
    · rw [show g <$> (PFunctor.FreeM.liftBind (Sum.inl k) cont : ProbOracleComp (ClosedPorts V) α)
        = PFunctor.FreeM.liftBind (Sum.inl k) fun i => g <$> cont i from rfl,
        histMass_sample, histMass_sample]
      simp only [ih]
    · rw [show g <$> (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont :
        ProbOracleComp (ClosedPorts V) α) = PFunctor.FreeM.liftBind
          (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) fun x => g <$> cont x from rfl,
        histMass_unitary, histMass_unitary, ih]
    · rw [show g <$> (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont :
        ProbOracleComp (ClosedPorts V) α) = PFunctor.FreeM.liftBind
          (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) fun x => g <$> cont x from rfl,
        histMass_measure, histMass_measure]
      simp only [ih]

/-- **Every output of the program satisfies `P`.** -/
def Leaves (P : α → Prop) (Y : ProbOracleComp (ClosedPorts V) α) : Prop :=
  ∀ h : History Y, P (History.output Y h)

namespace Leaves

variable {P : α → Prop}

omit [Wires V] in
theorem pure {a : α} (h : P a) :
    Leaves P (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) :=
  fun _ => h

omit [Wires V] in
theorem sample {k : ℕ} {cont : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α}
    (h : ∀ i, Leaves P (cont i)) :
    Leaves P (PFunctor.FreeM.liftBind (Sum.inl k) cont : ProbOracleComp (ClosedPorts V) α) :=
  fun ⟨i, hi⟩ => h i hi

omit [Wires V] in
theorem unitary {k : ℕ} {w : Fin k ↪ V} {U : Gate k}
    {cont : Unit → ProbOracleComp (ClosedPorts V) α} (h : Leaves P (cont ())) :
    Leaves P (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) :=
  fun hi => h hi

omit [Wires V] in
theorem measure {k : ℕ} {w : Fin k ↪ V}
    {cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α} (h : ∀ x, Leaves P (cont x)) :
    Leaves P (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) :=
  fun ⟨x, hi⟩ => h x hi

end Leaves

variable {T Ξ : Type} [Fintype Ξ]

/-- **The scored mass of measuring at the end, at the target of the output**:
`Σ_h weight h Σ_ξ f (output h) ξ ‖M (tOf (output h)) ξ (K_h φ)‖²`. With a target that is the same
on every output it is `massLast` (`cutMass_eq_massLast`). -/
noncomputable def cutMass (M : T → Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
    (tOf : α → T) (Y : ProbOracleComp (ClosedPorts V) α) (φ : EuclideanSpace ℂ (ClosedDev V Ref))
    (f : α → Ξ → ℝ) : ℝ :=
  ∑ h : History Y, History.weight Y h * ∑ ξ, f (History.output Y h) ξ *
    ‖(M (tOf (History.output Y h)) ξ).toEuclideanLin
      ((placedKraus Ref Y h).toEuclideanLin φ)‖ ^ 2

variable {M : T → Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ} {tOf : α → T}

theorem cutMass_pure (a : α) (φ : EuclideanSpace ℂ (ClosedDev V Ref)) (f : α → Ξ → ℝ) :
    cutMass M tOf (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) φ f =
      ∑ ξ, f a ξ * ‖(M (tOf a) ξ).toEuclideanLin φ‖ ^ 2 := by
  rw [cutMass, History.sum_pure, History.output_pure, History.weight_pure, placedKraus_pure,
    Matrix.toLpLin_one, LinearMap.id_apply, one_mul]

theorem cutMass_sample (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) (f : α → Ξ → ℝ) :
    cutMass M tOf (PFunctor.FreeM.liftBind (Sum.inl k) cont : ProbOracleComp (ClosedPorts V) α)
      φ f = ∑ i, ((k : ℝ) + 1)⁻¹ * cutMass M tOf (cont i) φ f := by
  rw [cutMass, History.sum_sample]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cutMass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.output_sample, History.weight_sample, placedKraus_sample]
  ring

theorem cutMass_unitary {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (cont : Unit → ProbOracleComp (ClosedPorts V) α) (φ : EuclideanSpace ℂ (ClosedDev V Ref))
    (f : α → Ξ → ℝ) :
    cutMass M tOf (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) φ f =
      cutMass M tOf (cont ()) ((placedGate Ref w U).toEuclideanLin φ) f := by
  rw [cutMass, History.sum_unitary, cutMass]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.output_unitary, History.weight_unitary, placedKraus_unitary,
    toEuclideanLin_mul_apply]

theorem cutMass_measure {k : ℕ} (w : Fin k ↪ V)
    (cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) (f : α → Ξ → ℝ) :
    cutMass M tOf (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) φ f =
      ∑ x, cutMass M tOf (cont x) ((placedOutcome Ref w x).toEuclideanLin φ) f := by
  rw [cutMass, History.sum_measure]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cutMass]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.output_measure, History.weight_measure, placedKraus_measure,
    toEuclideanLin_mul_apply]

/-- **With one target on every output, measuring at the end is `massLast`.** -/
theorem cutMass_eq_massLast {Y : ProbOracleComp (ClosedPorts V) α} {t : T}
    (hY : Leaves (fun a => tOf a = t) Y) (φ : EuclideanSpace ℂ (ClosedDev V Ref))
    (f : α → Ξ → ℝ) : cutMass M tOf Y φ f = massLast (M t) Y φ f := by
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [hY h]
  rfl

/-- **With a score blind to the outcome, measuring at the end is the path functional.** -/
theorem cutMass_const (hM : ∀ t, IsProjectiveMeas (M t)) (Y : ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) (s : α → ℝ) :
    cutMass M tOf Y φ (fun a _ => s a) = histMass Y φ s := by
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.mul_sum, (hM _).sum_norm_sq, placedKraus]
  ring

/-- Two scores that agree on every output have the same mass. -/
theorem cutMass_congr {Y : ProbOracleComp (ClosedPorts V) α} {f f' : α → Ξ → ℝ}
    (hY : Leaves (fun a => ∀ ξ, f a ξ = f' a ξ) Y) (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    cutMass M tOf Y φ f = cutMass M tOf Y φ f' := by
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [hY h]

/-- **A program and its version with a cut**. `CutForm w Pre Cut Y₀ Y₁`: the closed programs
`Y₀` and `Y₁` take the same steps, which do not touch the wires `w`, up to a point where they are
related by `Cut`. Leaves reached before such a point are the same on both sides and satisfy
`Pre`. -/
inductive CutForm (w : Fin p ↪ V) (Pre : α → Prop)
    (Cut : ProbOracleComp (ClosedPorts V) α → ProbOracleComp (ClosedPorts V) α → Prop) :
    ProbOracleComp (ClosedPorts V) α → ProbOracleComp (ClosedPorts V) α → Prop
  /-- The same value, before the cut. -/
  | pure (a : α) (ha : Pre a) :
      CutForm w Pre Cut (PFunctor.FreeM.pure a) (PFunctor.FreeM.pure a)
  /-- The same uniform sample. -/
  | sample (k : ℕ) (cont₀ cont₁ : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ i, CutForm w Pre Cut (cont₀ i) (cont₁ i)) :
      CutForm w Pre Cut (PFunctor.FreeM.liftBind (Sum.inl k) cont₀)
        (PFunctor.FreeM.liftBind (Sum.inl k) cont₁)
  /-- The same measurement, of wires that miss `w`. -/
  | measure {k : ℕ} (w' : Fin k ↪ V) (hw : ∀ i j, w' i ≠ w j)
      (cont₀ cont₁ : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ x, CutForm w Pre Cut (cont₀ x) (cont₁ x)) :
      CutForm w Pre Cut (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w', .measure⟩)) cont₀)
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w', .measure⟩)) cont₁)
  /-- The same gate, on wires that miss `w`. -/
  | same {k : ℕ} (w' : Fin k ↪ V) (hw : ∀ i j, w' i ≠ w j) (U : Gate k)
      (cont₀ cont₁ : Unit → ProbOracleComp (ClosedPorts V) α)
      (h : CutForm w Pre Cut (cont₀ ()) (cont₁ ())) :
      CutForm w Pre Cut (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w', .unitary U⟩)) cont₀)
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w', .unitary U⟩)) cont₁)
  /-- The cut. -/
  | cut {Y₀ Y₁ : ProbOracleComp (ClosedPorts V) α} (h : Cut Y₀ Y₁) : CutForm w Pre Cut Y₀ Y₁

/-- **The prefix up to the cut carries the bound**: if at every cut the
program `Y₀`'s path functional and the end-measured mass of `Y₁` differ by at most `B ‖φ‖²` from
every vector `φ` with the wires `w` at `0`, and the scores agree at the leaves before the cut, then
they differ by at most `B ‖φ‖²` for the whole programs. -/
theorem CutForm.abs_histMass_sub_cutMass_le {w : Fin p ↪ V} {Pre : α → Prop}
    {Cut : ProbOracleComp (ClosedPorts V) α → ProbOracleComp (ClosedPorts V) α → Prop}
    (hM : ∀ t, IsProjectiveMeas (M t)) {s : α → ℝ} {f : α → Ξ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hPre : ∀ a, Pre a → ∀ ξ, f a ξ = s a)
    (hCut : ∀ Y₀ Y₁, Cut Y₀ Y₁ → ∀ φ : EuclideanSpace ℂ (ClosedDev V Ref), WiresZero w φ →
      |histMass Y₀ φ s - cutMass M tOf Y₁ φ f| ≤ B * ‖φ‖ ^ 2)
    {Y₀ Y₁ : ProbOracleComp (ClosedPorts V) α} (h : CutForm w Pre Cut Y₀ Y₁)
    {φ : EuclideanSpace ℂ (ClosedDev V Ref)} (hφ : WiresZero w φ) :
    |histMass Y₀ φ s - cutMass M tOf Y₁ φ f| ≤ B * ‖φ‖ ^ 2 := by
  induction h generalizing φ with
  | pure a ha =>
    rw [histMass_pure, cutMass_pure]
    simp only [hPre a ha, ← Finset.mul_sum, (hM _).sum_norm_sq, sub_self, abs_zero]
    positivity
  | sample k cont₀ cont₁ _ ih =>
    rw [histMass_sample, cutMass_sample, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin (k + 1), |((k : ℝ) + 1)⁻¹ * histMass (cont₀ i) φ s -
          ((k : ℝ) + 1)⁻¹ * cutMass M tOf (cont₁ i) φ f|
        ≤ ∑ _i : Fin (k + 1), ((k : ℝ) + 1)⁻¹ * (B * ‖φ‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
          exact mul_le_mul_of_nonneg_left (ih i hφ) (by positivity)
      _ = B * ‖φ‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          field_simp
  | measure w' hw cont₀ cont₁ _ ih =>
    rw [histMass_measure, cutMass_measure, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x, |histMass (cont₀ x) ((placedOutcome Ref w' x).toEuclideanLin φ) s -
          cutMass M tOf (cont₁ x) ((placedOutcome Ref w' x).toEuclideanLin φ) f|
        ≤ ∑ x, B * ‖(placedOutcome Ref w' x).toEuclideanLin φ‖ ^ 2 :=
          Finset.sum_le_sum fun x _ =>
            ih x (wiresZero_toEuclideanLin (bits_eq_of_placedOutcome w w' x) hφ)
      _ = B * ‖φ‖ ^ 2 := by
          rw [← Finset.mul_sum, (isProjectiveMeas_placedOutcome w').sum_norm_sq]
  | same w' hw U cont₀ cont₁ _ ih =>
    rw [histMass_unitary, cutMass_unitary]
    have h := ih (wiresZero_toEuclideanLin (bits_eq_of_placedGate hw U) hφ)
    rwa [norm_placedGate] at h
  | cut h => exact hCut _ _ h φ hφ

end CutForm

/-! ### The extraction's Kraus operators -/

section Placed

variable {V : Type} [Wires V] (Ref : Type) [Fintype Ref] [DecidableEq Ref]

omit [Fintype Ref] in
/-- A placed permutation gate, next to the reference, has a single `1` in each row: in row
`(z, r)`, at the basis state that agrees with `z` off `A` and is `σ⁻¹ (z ∘ A)` on `A`. -/
private theorem place_kronecker_apply_of_perm {N k : ℕ} (A : Fin k ↪ Fin N) (U : Gate k)
    (σ : Equiv.Perm (Fin k → Bool))
    (hU : ∀ y x, (U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x = if y = σ x then 1 else 0)
    (z x : Fin N → Bool) (r r' : Ref) :
    ((place A U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)) (z, r) (x, r') =
      if (x, r') = ((splitEquiv A).symm (σ.symm (z ∘ A), (splitEquiv A z).2), r) then 1
      else 0 := by
  have key : x = (splitEquiv A).symm (σ.symm (z ∘ A), (splitEquiv A z).2) ↔
      (∀ j, (¬∃ i, A i = j) → z j = x j) ∧ z ∘ A = σ (x ∘ A) := by
    rw [Equiv.eq_symm_apply, Prod.ext_iff, splitEquiv_apply_fst, splitEquiv_apply_snd,
      splitEquiv_apply_snd, Equiv.eq_symm_apply,
      funext_iff (f := fun j : {j // ¬∃ i, A i = j} => x j)]
    simp only [Subtype.forall]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun j hj => (h2 j hj).symm, h1.symm⟩,
      fun ⟨h1, h2⟩ => ⟨h2.symm, fun j hj => (h1 j hj).symm⟩⟩
  rw [kronecker_apply, place_apply, hU, Matrix.one_apply]
  simp only [Prod.mk.injEq, key]
  by_cases h1 : ∀ j, (¬∃ i, A i = j) → z j = x j
  · by_cases h2 : z ∘ A = σ (x ∘ A)
    · by_cases h3 : r = r'
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3,
          ite_eq_left (show (_ ∧ _) ∧ r' = r from ⟨⟨h1, h2⟩, h3.symm⟩), one_mul]
      · rw [ite_eq_right h3, ite_eq_right (show ¬((_ ∧ _) ∧ r' = r) from fun h => h3 h.2.symm),
          mul_zero]
    · rw [ite_eq_left h1, ite_eq_right h2,
        ite_eq_right (show ¬((_ ∧ _) ∧ _) from fun h => h2 h.1.2), zero_mul]
  · rw [ite_eq_right h1, ite_eq_right (show ¬((_ ∧ _) ∧ _) from fun h => h1 h.1.1), zero_mul]

/-- **A placed permutation gate permutes the coordinates**: if `U` is the permutation matrix of
`σ`, the coordinate of `U φ` at `(z, r)` is that of `φ` at the basis state that agrees with `z` off
the wires and is `σ⁻¹ (z ∘ A)` on them. -/
theorem placedGate_apply_of_perm {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (σ : Equiv.Perm (Fin k → Bool))
    (hU : ∀ y x, (U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x = if y = σ x then 1 else 0)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) (z : Fin (Wires.card V) → Bool) (r : Ref) :
    ((placedGate Ref w U).toEuclideanLin φ).ofLp (z, r) =
      φ.ofLp ((splitEquiv (w.trans (Wires.equiv (W := V)).toEmbedding)).symm
        (σ.symm (z ∘ (w.trans (Wires.equiv (W := V)).toEmbedding)),
          (splitEquiv (w.trans (Wires.equiv (W := V)).toEmbedding) z).2), r) := by
  have hent : ∀ x : ClosedDev V Ref,
      placedGate Ref w U (z, r) x =
        if x = ((splitEquiv (w.trans (Wires.equiv (W := V)).toEmbedding)).symm
          (σ.symm (z ∘ (w.trans (Wires.equiv (W := V)).toEmbedding)),
            (splitEquiv (w.trans (Wires.equiv (W := V)).toEmbedding) z).2), r) then 1 else 0 :=
    fun ⟨x, r'⟩ => place_kronecker_apply_of_perm Ref _ U σ hU z x r r'
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
  simp only [hent, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A measurement outcome keeps the coordinates whose bits on the wires are the outcome. -/
theorem placedOutcome_apply {k : ℕ} (w : Fin k ↪ V) (c : Fin k → Bool)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) (z : Fin (Wires.card V) → Bool) (r : Ref) :
    ((placedOutcome Ref w c).toEuclideanLin φ).ofLp (z, r) =
      if z ∘ (w.trans (Wires.equiv (W := V)).toEmbedding) = c then φ.ofLp (z, r) else 0 := by
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, placedOutcome_eq, outcomeProjection_eq_diagonal,
    mulVec_diagonal]
  simp only [Function.comp_apply, ite_mul, one_mul, zero_mul]

/-- The reset `xorConstGate c` flips the bits of the wires by `c`. -/
theorem placedGate_xorConstGate_apply {k : ℕ} (w : Fin k ↪ V) (c : Fin k → Bool)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) (z : Fin (Wires.card V) → Bool) (r : Ref) :
    ((placedGate Ref w (xorConstGate c)).toEuclideanLin φ).ofLp (z, r) =
      φ.ofLp ((splitEquiv (w.trans (Wires.equiv (W := V)).toEmbedding)).symm
        (fun i => Bool.xor ((z ∘ (w.trans (Wires.equiv (W := V)).toEmbedding)) i) (c i),
          (splitEquiv (w.trans (Wires.equiv (W := V)).toEmbedding) z).2), r) := by
  have hinv : Function.Involutive fun (y : Fin k → Bool) i => Bool.xor (y i) (c i) :=
    fun y => funext fun i => by simp
  rw [placedGate_apply_of_perm Ref w _ (hinv.toPerm _) _ φ z r, Function.Involutive.toPerm_symm,
    Function.Involutive.coe_toPerm]
  intro y x
  rw [Function.Involutive.coe_toPerm]
  change xorMat c y x = _
  rw [xorMat_apply]
  exact if_congr hinv.eq_iff rfl rfl

/-- The reset `xorConstGate c` is its own inverse. -/
theorem placedGate_xorConstGate_twice {k : ℕ} (w : Fin k ↪ V) (c : Fin k → Bool)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    (placedGate Ref w (xorConstGate c)).toEuclideanLin
      ((placedGate Ref w (xorConstGate c)).toEuclideanLin φ) = φ := by
  rw [WithLp.ext_iff]
  funext ⟨z, r⟩
  rw [placedGate_xorConstGate_apply, placedGate_xorConstGate_apply]
  refine congrArg (fun p => φ.ofLp (p, r)) ?_
  set A := w.trans (Wires.equiv (W := V)).toEmbedding
  rw [Equiv.symm_apply_eq, Equiv.apply_symm_apply, Prod.ext_iff]
  refine ⟨?_, rfl⟩
  funext i
  simp only [Function.comp_apply, splitEquiv_apply_fst, splitEquiv_symm_apply_wire, Bool.xor_assoc,
    Bool.xor_self, Bool.xor_false]

end Placed

section ExtractKraus

variable {X : Type} [Fintype X] [LinearOrder X] {n : ℕ} {WZ : Type} [Wires WZ]
  (Ref : Type) [Fintype Ref] [DecidableEq Ref]

/-- The positions of the extraction gate's wires in the joint register. -/
noncomputable abbrev extractPos (WZ : Type) [Wires WZ] :
    Fin (Fintype.card X * (n + 1) + Fintype.card (Option X)) ↪
      Fin (Wires.card (WZ ⊕ OracleWires X n)) :=
  (jointExtractWires WZ).trans (Wires.equiv (W := WZ ⊕ OracleWires X n)).toEmbedding

/-- The positions of the ancilla in the joint register. -/
noncomputable abbrev ancPos (WZ : Type) [Wires WZ] :
    Fin (Fintype.card (Option X)) ↪ Fin (Wires.card (WZ ⊕ OracleWires X n)) :=
  (jointAnc WZ).trans (Wires.equiv (W := WZ ⊕ OracleWires X n)).toEmbedding

omit [LinearOrder X] in
theorem ancPos_eq (j : Fin (Fintype.card (Option X))) :
    ancPos (n := n) WZ j = extractPos WZ (Fin.natAdd _ j) := by
  simp [jointExtractWires]

omit [LinearOrder X] in
theorem extractPos_castAdd_ne_ancPos (k : Fin (Fintype.card X * (n + 1)))
    (j : Fin (Fintype.card (Option X))) :
    extractPos (n := n) WZ (Fin.castAdd _ k) ≠ ancPos WZ j := by
  rw [ancPos_eq]
  intro h
  have := congrArg Fin.val ((extractPos WZ).injective h)
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

omit [LinearOrder X] in
theorem not_ancPos_of_not_extractPos {j : Fin (Wires.card (WZ ⊕ OracleWires X n))}
    (hj : ¬∃ i, extractPos (n := n) WZ i = j) : ¬∃ i, ancPos (n := n) WZ i = j :=
  fun ⟨i, hi⟩ => hj ⟨Fin.natAdd _ i, (ancPos_eq i).symm.trans hi⟩

omit [LinearOrder X] in
/-- The database wires read through the extraction gate's positions are the layout's. -/
theorem dbDecode_extractPos (z : Fin (Wires.card (WZ ⊕ OracleWires X n)) → Bool) :
    dbDecode (fun k => z (extractPos WZ (Fin.castAdd _ k))) = (jointLayout WZ).dbWires z := by
  funext x i
  simp only [dbDecode, DBLayout.dbWires, DBLayout.dbPos_apply, jointExtractWires,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, appendEmb_castAdd,
    DBLayout.dbEnum_finProdFinEquiv]

/-- **The extraction step on a vector with the ancilla at `0`**: the extraction gate, the outcome
`c` of the ancilla and the reset keep the coordinates whose first hit has the code `c`, and kill
the others. -/
theorem extractStep_apply (t : Fin n → Bool) (c : Fin (Fintype.card (Option X)) → Bool)
    {φ : EuclideanSpace ℂ (ClosedDev (WZ ⊕ OracleWires X n) Ref)} (hφ : WiresZero (jointAnc WZ) φ)
    (z : Fin (Wires.card (WZ ⊕ OracleWires X n)) → Bool) (r : Ref) :
    ((placedGate Ref (jointAnc WZ) (xorConstGate c)).toEuclideanLin
      ((placedOutcome Ref (jointAnc WZ) c).toEuclideanLin
        ((placedGate Ref (jointExtractWires WZ) (extractGate t)).toEuclideanLin φ))).ofLp (z, r) =
      if optCode (firstHit (valueHit t) ((jointLayout WZ).dbWires z)) = c then φ.ofLp (z, r)
      else 0 := by
  set AE := extractPos (X := X) (n := n) WZ
  set AP := ancPos (X := X) (n := n) WZ
  set F : (Fin (Fintype.card X * (n + 1)) → Bool) → Fin (Fintype.card (Option X)) → Bool :=
    fun y => optCode (firstHit (valueHit t) (dbDecode y))
  set zR := (splitEquiv AP).symm (fun i => Bool.xor ((z ∘ AP) i) (c i), (splitEquiv AP z).2)
  have hzRP : ∀ i, zR (AP i) = Bool.xor (z (AP i)) (c i) := fun i =>
    splitEquiv_symm_apply_wire AP _ _ i
  have hzRoff : ∀ j, (¬∃ i, AP i = j) → zR j = z j := fun j hj =>
    splitEquiv_symm_apply_of_not AP (fun i => Bool.xor ((z ∘ AP) i) (c i)) (splitEquiv AP z).2 j hj
  have hzRdb : ∀ k, zR (AE (Fin.castAdd _ k)) = z (AE (Fin.castAdd _ k)) := fun k =>
    hzRoff _ fun ⟨i, hi⟩ => extractPos_castAdd_ne_ancPos k i hi.symm
  have hdec : dbDecode (BitString.fstBits (zR ∘ AE)) = (jointLayout WZ).dbWires z := by
    rw [← dbDecode_extractPos]
    congr 1
    funext k
    exact hzRdb k
  set zE := (splitEquiv AE).symm (xorPerm F (zR ∘ AE), (splitEquiv AE zR).2)
  have hzE : ∀ i, zE (AE i) = xorPerm F (zR ∘ AE) i := fun i =>
    splitEquiv_symm_apply_wire AE _ _ i
  have hzEoff : ∀ j, (¬∃ i, AE i = j) → zE j = zR j := fun j hj =>
    splitEquiv_symm_apply_of_not AE (xorPerm F (zR ∘ AE)) (splitEquiv AE zR).2 j hj
  have hzEP : ∀ i, zE (AP i) = Bool.xor (Bool.xor (z (AP i)) (c i))
      (optCode (firstHit (valueHit t) ((jointLayout WZ).dbWires z)) i) := fun i => by
    have h2 : zR (AE (Fin.natAdd _ i)) = Bool.xor (z (AP i)) (c i) := by
      rw [← hzRP i, ancPos_eq]
    calc zE (AP i) = zE (AE (Fin.natAdd _ i)) := congrArg zE (ancPos_eq i)
      _ = zR (AE (Fin.natAdd _ i)) +
          optCode (firstHit (valueHit t) (dbDecode (BitString.fstBits (zR ∘ AE)))) i := by
        rw [hzE, xorPerm_apply, Fin.append_right, Pi.add_apply]
        rfl
      _ = _ := by rw [h2, hdec, Bool.add_eq_xor]
  have hE : ((placedGate Ref (jointExtractWires WZ) (extractGate t)).toEuclideanLin φ).ofLp
      (zR, r) = φ.ofLp (zE, r) := by
    rw [placedGate_apply_of_perm Ref _ _ ((xorPerm_involutive F).toPerm _) (fun y x => by
      rw [Function.Involutive.coe_toPerm]; exact xorGate_apply F y x),
      Function.Involutive.toPerm_symm, Function.Involutive.coe_toPerm]
  rw [placedGate_xorConstGate_apply, placedOutcome_apply]
  change (if zR ∘ AP = c then _ else 0) = _
  by_cases hz0 : z ∘ AP = fun _ => false
  · have hc : zR ∘ AP = c := funext fun i => by
      rw [Function.comp_apply, hzRP, show z (AP i) = false from congrFun hz0 i, Bool.false_xor]
    rw [ite_eq_left hc, hE]
    by_cases hF : optCode (firstHit (valueHit t) ((jointLayout WZ).dbWires z)) = c
    · rw [ite_eq_left hF]
      refine congrArg (fun p => φ.ofLp (p, r)) (funext fun j => ?_)
      by_cases hj : ∃ i, AE i = j
      · obtain ⟨i, rfl⟩ := hj
        induction i using Fin.addCases with
        | left k =>
          rw [hzE, xorPerm_apply, Fin.append_left]
          exact hzRdb k
        | right k =>
          rw [← ancPos_eq, hzEP, hF, show z (AP k) = false from congrFun hz0 k, Bool.false_xor,
            Bool.xor_self]
      · rw [hzEoff j hj]
        exact hzRoff j (not_ancPos_of_not_extractPos hj)
    · rw [ite_eq_right hF]
      refine hφ _ fun h => hF (funext fun i => ?_)
      have h1 : zE (AP i) = false := congrFun h i
      have h2 := hzEP i
      rw [show z (AP i) = false from congrFun hz0 i, h1, Bool.false_xor] at h2
      exact Bool.xor_right_inj.mp (h2.symm.trans (Bool.xor_self (c i)).symm)
  · have hc : ¬zR ∘ AP = c := fun h => hz0 (funext fun i => by
      have h1 : Bool.xor (z (AP i)) (c i) = c i := (hzRP i).symm.trans (congrFun h i)
      exact Bool.xor_left_inj.mp (h1.trans (Bool.false_xor (c i)).symm))
    rw [ite_eq_right hc, hφ (z, r) hz0, ite_self]

/-- **The extraction's Kraus operator, with the reset** (the link to `Swap.lean`'s `M`): on a
vector with the ancilla at `0`, the extraction gate, the outcome `code ξ` and the reset act as the
first-hit projector `firstHitMeas t ξ`. -/
theorem extractStep_optCode (t : Fin n → Bool) (ξ : Option X)
    {φ : EuclideanSpace ℂ (ClosedDev (WZ ⊕ OracleWires X n) Ref)} (hφ : WiresZero (jointAnc WZ) φ) :
    (placedGate Ref (jointAnc WZ) (xorConstGate (optCode ξ))).toEuclideanLin
      ((placedOutcome Ref (jointAnc WZ) (optCode ξ)).toEuclideanLin
        ((placedGate Ref (jointExtractWires WZ) (extractGate t)).toEuclideanLin φ)) =
      ((jointLayout WZ).firstHitMeas Ref t ξ).toEuclideanLin φ := by
  rw [WithLp.ext_iff]
  funext ⟨z, r⟩
  rw [extractStep_apply Ref t _ hφ, DBLayout.firstHitMeas_eq_diagOp, DBLayout.diagOp]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal, optCode_injective.eq_iff,
    ite_mul, one_mul, zero_mul]

/-- **The extraction's Kraus operator** (item 4): on a vector with the ancilla at `0`, the
extraction gate followed by the outcome `code ξ` of the ancilla is the first-hit projector
`firstHitMeas t ξ`, followed by `|code ξ⟩⟨0|` on the ancilla, the reset `xorConstGate (code ξ)`
of a vector whose ancilla is `0`. -/
theorem extractKraus_optCode (t : Fin n → Bool) (ξ : Option X)
    {φ : EuclideanSpace ℂ (ClosedDev (WZ ⊕ OracleWires X n) Ref)} (hφ : WiresZero (jointAnc WZ) φ) :
    (placedOutcome Ref (jointAnc WZ) (optCode ξ)).toEuclideanLin
        ((placedGate Ref (jointExtractWires WZ) (extractGate t)).toEuclideanLin φ) =
      (placedGate Ref (jointAnc WZ) (xorConstGate (optCode ξ))).toEuclideanLin
        (((jointLayout WZ).firstHitMeas Ref t ξ).toEuclideanLin φ) := by
  rw [← extractStep_optCode Ref t ξ hφ, placedGate_xorConstGate_twice]

/-- An outcome of the ancilla off the code has no mass, from a vector with the ancilla at `0`. -/
theorem extractStep_of_not_mem (t : Fin n → Bool) {c : Fin (Fintype.card (Option X)) → Bool}
    (hc : ∀ ξ, optCode ξ ≠ c)
    {φ : EuclideanSpace ℂ (ClosedDev (WZ ⊕ OracleWires X n) Ref)} (hφ : WiresZero (jointAnc WZ) φ) :
    (placedGate Ref (jointAnc WZ) (xorConstGate c)).toEuclideanLin
      ((placedOutcome Ref (jointAnc WZ) c).toEuclideanLin
        ((placedGate Ref (jointExtractWires WZ) (extractGate t)).toEuclideanLin φ)) = 0 := by
  rw [WithLp.ext_iff]
  funext ⟨z, r⟩
  rw [extractStep_apply Ref t c hφ, ite_eq_right (hc _)]
  rfl

variable (WZ) in
/-- **The extraction step in the joint register**: the extraction gate of the target `t`, the
measurement of the ancilla with outcome `c`, its reset, then `cont (decode c)`. -/
noncomputable def cutStep {α : Type} (t : Fin n → Bool)
    (cont : Option X → ProbOracleComp (ClosedPorts (WZ ⊕ OracleWires X n)) α) :
    ProbOracleComp (ClosedPorts (WZ ⊕ OracleWires X n)) α :=
  PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨_, jointExtractWires WZ, .unitary (extractGate t)⟩))
    fun _ => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨_, jointAnc WZ, .measure⟩)) fun c =>
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨_, jointAnc WZ, .unitary (xorConstGate c)⟩))
        fun _ => cont (optDecode c)

/-- **Measuring at the cut**: from a vector with the ancilla at `0`, the path functional of
the extraction step followed by `g ξ <$> Y`, for the extracted `ξ`, is `massFirst` of `Y` for the
first-hit measurement `firstHitMeas t`, with the score `s (g ξ ·)`. -/
theorem histMass_cutStep {α β : Type} (t : Fin n → Bool) (g : Option X → α → β)
    (Y : ProbOracleComp (ClosedPorts (WZ ⊕ OracleWires X n)) α)
    {φ : EuclideanSpace ℂ (ClosedDev (WZ ⊕ OracleWires X n) Ref)} (hφ : WiresZero (jointAnc WZ) φ)
    (s : β → ℝ) :
    histMass (cutStep WZ t fun ξ => g ξ <$> Y) φ s =
      massFirst ((jointLayout WZ).firstHitMeas Ref t) Y φ fun a ξ => s (g ξ a) := by
  rw [cutStep, histMass_unitary, histMass_measure, massFirst_eq_sum_histMass]
  simp only [histMass_unitary]
  have hzero : ∀ c ∈ (Finset.univ : Finset (Fin (Fintype.card (Option X)) → Bool)),
      c ∉ Finset.univ.image optCode →
      histMass (g (optDecode c) <$> Y)
        ((placedGate Ref (jointAnc WZ) (xorConstGate c)).toEuclideanLin
          ((placedOutcome Ref (jointAnc WZ) c).toEuclideanLin
            ((placedGate Ref (jointExtractWires WZ) (extractGate t)).toEuclideanLin φ))) s = 0 := by
    intro c _ hc
    rw [extractStep_of_not_mem Ref t (fun ξ h => hc (Finset.mem_image.mpr ⟨ξ, mem_univ _, h⟩)) hφ,
      histMass_zero]
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero,
    Finset.sum_image fun ξ _ ξ' _ h => optCode_injective h]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [optDecode_optCode, extractStep_optCode Ref t ξ hφ, histMass_map]
  rfl

end ExtractKraus

/-! ### The cut form -/

section Cut

variable {X : Type} [Fintype X] [LinearOrder X] {n a : ℕ} (addr : (Fin a → Bool) → Option X)
  {WZ : Type} [Wires WZ] {β : Type}

omit [Fintype X] [LinearOrder X] in
/-- A read step maps through its continuation. -/
private theorem map_readStep {V : Type} [Wires V] {α γ : Type} (L : DBLayout V X n) (x : X)
    (f : α → γ) (cont : (Fin n → Bool) → ProbOracleComp (ClosedPorts V) α) :
    f <$> L.readStep x cont = L.readStep x fun v => f <$> cont v :=
  rfl

omit [LinearOrder X] [Wires WZ] in
theorem queryActWires_resolve_ne_anc (l : Fin (a + n) ↪ WZ)
    (i : Fin (a + n + Fintype.card X * (n + 1))) (j : Fin (Fintype.card (Option X))) :
    (queryActWires.trans (resolve l)) i ≠ jointAnc WZ j := by
  induction i using Fin.addCases with
  | left k =>
    rw [Function.Embedding.trans_apply, queryActWires_castAdd]
    exact Sum.inl_ne_inr
  | right k =>
    rw [Function.Embedding.trans_apply, queryActWires_natAdd]
    exact fun h => Sum.inl_ne_inr (Sum.inr_injective h)

omit [LinearOrder X] [Wires WZ] in
theorem inl_ne_anc {k : ℕ} (w : Fin k ↪ WZ) (i : Fin k) (j : Fin (Fintype.card (Option X))) :
    (w.trans Function.Embedding.inl) i ≠ jointAnc (X := X) (n := n) WZ j :=
  Sum.inl_ne_inr

omit [LinearOrder X] in
theorem scr_ne_anc (i : Fin n) (j : Fin (Fintype.card (Option X))) :
    (jointLayout WZ).scr i ≠ jointAnc (X := X) WZ j :=
  fun h => Sum.inl_ne_inr (Sum.inr_injective (Sum.inr_injective h))

omit [LinearOrder X] in
theorem readEmb_ne_anc (x : X) (i : Fin (n + (n + 1))) (j : Fin (Fintype.card (Option X))) :
    (jointLayout WZ).readEmb x i ≠ jointAnc (X := X) WZ j := by
  induction i using Fin.addCases with
  | left k =>
    rw [DBLayout.readEmb, appendEmb_castAdd]
    exact scr_ne_anc k j
  | right k =>
    rw [DBLayout.readEmb, appendEmb_natAdd]
    exact fun h => Sum.inl_ne_inr (Sum.inr_injective h)

omit [Fintype X] [LinearOrder X] [Wires WZ] in
/-- A cost budget for the program is a read budget. -/
theorem isCostBounded_readCost {R : OraclePort X n → Type}
    {Z : ProbOracleComp (QPorts WZ (OraclePort.Lend (X := X) (n := n) a) R) β} {q : ℕ}
    (h : OracleComp.IsCostBounded (portCost OraclePort.cost) Z q) :
    OracleComp.IsCostBounded (portCost OraclePort.readCost) Z q :=
  h.of_le fun qq => by
    rcases qq with _ | _ | ⟨p, _⟩
    · exact le_rfl
    · exact le_rfl
    · exact p.readCost_le_cost

private theorem extractable_runFrom_extract_init (t : Fin n → Bool) (l : Empty ↪ WZ)
    (cont : Option X → ProbOracleComp (OraclePorts X n a WZ) β) :
    ((ExtractableOracle n addr).host WZ).runFrom (OracleComp.query
        (spec := probOracleSpec (OraclePorts X n a WZ)) (Sum.inr (Sum.inr ⟨.extract t, l⟩)) >>=
        cont) Book.init =
      cutStep WZ t fun ξ =>
        ((ExtractableOracle n addr).host WZ).runFrom (cont ξ) (Book.init.extract t ξ) := by
  rw [host_runFrom_port_bind, cutStep, ← extractActWires_resolve l]
  rfl

/-- **After the cut, the extractable oracle is the recording oracle with the extracted address
fixed**: from a bookkeeping past the cut, with `x̂` fixed to `ξ`, the extractable oracle's run of
any program is the recording oracle's run, with `x̂` fixed to `ξ` in the final bookkeeping. -/
theorem extractable_runFrom_fix (Z : ProbOracleComp (OraclePorts X n a WZ) β) {b : Book X n}
    {c : (Fin n → Bool) × Option X} (hb : b.cut = some c) (ξ : Option X) :
    ((ExtractableOracle n addr).host WZ).runFrom Z (b.fix ξ) =
      Prod.map id (Book.fix ξ) <$> ((RecordingOracle n addr).host WZ).runFrom Z b := by
  induction Z using PFunctor.FreeM.rec generalizing b c with
  | pure z => rfl
  | liftBind qq cont ih =>
    change ((ExtractableOracle n addr).host WZ).runFrom (OracleComp.query
        (spec := probOracleSpec (OraclePorts X n a WZ)) qq >>= cont) (b.fix ξ) =
      Prod.map id (Book.fix ξ) <$> ((RecordingOracle n addr).host WZ).runFrom (OracleComp.query
        (spec := probOracleSpec (OraclePorts X n a WZ)) qq >>= cont) b
    rcases qq with k | (op | ⟨p, l⟩)
    · rw [host_runFrom_sample_bind, host_runFrom_sample_bind]
      exact congrArg (PFunctor.FreeM.liftBind _) (funext fun i => ih i (hb := hb))
    · rw [host_runFrom_op_bind, host_runFrom_op_bind]
      exact congrArg (PFunctor.FreeM.liftBind _) (funext fun x => ih x (hb := hb))
    · cases p with
      | query =>
        rw [extractable_runFrom_query, recording_runFrom_query]
        exact congrArg (PFunctor.FreeM.liftBind _) (funext fun _ => ih () (hb := hb))
      | read x =>
        rw [extractable_runFrom_read, recording_runFrom_read, map_readStep]
        refine congrArg ((jointLayout WZ).readStep x) (funext fun v => ?_)
        rw [Book.fix_read]
        exact ih v (c := c) (hb := by rw [Book.read_cut]; exact hb)
      | extract t =>
        have hfix : (b.fix ξ).cut = some (c.1, ξ) := by
          obtain ⟨cut, log, bad⟩ := b
          subst hb
          rfl
        rw [extractable_runFrom_extract_of_cut addr t l cont hfix, recording_runFrom_extract,
          Book.extract_of_cut hb]
        exact ih none (hb := hb)

/-- **An invariant of the bookkeeping holds at every output** of the recording oracle's run, if
reads and the recording `extract` keep it. -/
theorem recording_leaves (P : Book X n → Prop) (hread : ∀ b x v, P b → P (b.read x v))
    (hext : ∀ b t, P b → P (b.extract t none)) (Z : ProbOracleComp (OraclePorts X n a WZ) β)
    {b : Book X n} (hb : P b) :
    Leaves (fun o : β × Book X n => P o.2) (((RecordingOracle n addr).host WZ).runFrom Z b) := by
  induction Z using PFunctor.FreeM.rec generalizing b with
  | pure z => exact Leaves.pure hb
  | liftBind qq cont ih =>
    change Leaves _ (((RecordingOracle n addr).host WZ).runFrom (OracleComp.query
      (spec := probOracleSpec (OraclePorts X n a WZ)) qq >>= cont) b)
    rcases qq with k | (⟨k, w, U | _⟩ | ⟨p, l⟩)
    · rw [host_runFrom_sample_bind]
      exact Leaves.sample fun i => ih i (hb := hb)
    · rw [host_runFrom_op_bind]
      exact Leaves.unitary (ih () (hb := hb))
    · rw [host_runFrom_op_bind]
      exact Leaves.measure fun x => ih x (hb := hb)
    · cases p with
      | query =>
        rw [recording_runFrom_query]
        exact Leaves.unitary (ih () (hb := hb))
      | read x =>
        rw [recording_runFrom_read, DBLayout.readStep]
        exact Leaves.unitary (Leaves.measure fun v => Leaves.unitary (ih v (hb := hread b x v hb)))
      | extract t =>
        rw [recording_runFrom_extract]
        exact ih none (hb := hext b t hb)

/-- The recording oracle's outputs satisfy the invariant of the bookkeeping. -/
theorem recording_leaves_inv (Z : ProbOracleComp (OraclePorts X n a WZ) β) :
    Leaves (fun o : β × Book X n => o.2.Inv)
      (((RecordingOracle n addr).host WZ).runFrom Z Book.init) :=
  recording_leaves addr Book.Inv (fun _ x v hb => hb.read x v) (fun _ t hb => hb.extract t none) Z
    Book.inv_init

variable (WZ) in
/-- **The cut of the extractable oracle's run**: the extraction step of a target `t`, followed by
the recording oracle's run `Y₁` with `x̂` fixed to the extracted address, where `Y₁` is local to
the database with at most `q` queries and reads, and every output of `Y₁` has the cut
`(t, none)`. -/
def ExtractCut (q : ℕ)
    (Y₀ Y₁ : ProbOracleComp (ClosedPorts (WZ ⊕ OracleWires X n)) (β × Book X n)) : Prop :=
  ∃ t : Fin n → Bool, ∃ q' ≤ q,
    Y₀ = cutStep WZ t (fun ξ => Prod.map id (Book.fix ξ) <$> Y₁) ∧
      DBLocal (jointLayout WZ) q' q' Y₁ ∧
      Leaves (fun o : β × Book X n => o.2.cut = some (t, none)) Y₁

/-- **The cut form of the extractable oracle's run**: for a blind program `Z₀`, the
extractable oracle's run of `liftReply forgetReply Z₀` is the recording oracle's run with the
extraction step inserted at the cut (`ExtractCut`), and nothing else changed. Before the cut, the
bookkeeping is the empty one. -/
theorem cutForm_runFrom (Z₀ : ProbOracleComp (BlindPorts X n a WZ) β) {q₀ q : ℕ} (hq : q ≤ q₀)
    (hZ : OracleComp.IsCostBounded (portCost OraclePort.cost)
      (liftReply OraclePort.forgetReply Z₀) q) :
    CutForm (jointAnc WZ) (fun o : β × Book X n => o.2 = Book.init) (ExtractCut WZ q₀)
      (((ExtractableOracle n addr).host WZ).runFrom (liftReply OraclePort.forgetReply Z₀)
        Book.init)
      (((RecordingOracle n addr).host WZ).runFrom (liftReply OraclePort.forgetReply Z₀)
        Book.init) := by
  induction Z₀ using PFunctor.FreeM.rec generalizing q with
  | pure z => exact .pure (z, Book.init) rfl
  | liftBind qq cont ih =>
    change OracleComp.IsCostBounded _ (liftReply OraclePort.forgetReply (OracleComp.query
      (spec := probOracleSpec (BlindPorts X n a WZ)) qq >>= cont)) q at hZ
    change CutForm _ _ _ (((ExtractableOracle n addr).host WZ).runFrom
        (liftReply OraclePort.forgetReply (OracleComp.query
          (spec := probOracleSpec (BlindPorts X n a WZ)) qq >>= cont)) Book.init)
      (((RecordingOracle n addr).host WZ).runFrom (liftReply OraclePort.forgetReply
        (OracleComp.query (spec := probOracleSpec (BlindPorts X n a WZ)) qq >>= cont)) Book.init)
    rcases qq with k | (⟨k, w, U | _⟩ | ⟨p, l⟩)
    · rw [liftReply_sample_bind] at hZ ⊢
      obtain ⟨-, hr⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hZ
      rw [host_runFrom_sample_bind, host_runFrom_sample_bind]
      exact .sample k _ _ fun i => ih i (hq := (Nat.sub_le _ _).trans hq) (hZ := hr i)
    · rw [liftReply_op_bind] at hZ ⊢
      obtain ⟨-, hr⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hZ
      rw [host_runFrom_op_bind, host_runFrom_op_bind]
      exact .same (w.trans Function.Embedding.inl) (inl_ne_anc w) U _ _
        (ih () (hq := (Nat.sub_le _ _).trans hq) (hZ := hr ()))
    · rw [liftReply_op_bind] at hZ ⊢
      obtain ⟨-, hr⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hZ
      rw [host_runFrom_op_bind, host_runFrom_op_bind]
      exact .measure (w.trans Function.Embedding.inl) (inl_ne_anc w) _ _
        fun x => ih x (hq := (Nat.sub_le _ _).trans hq) (hZ := hr x)
    · rw [liftReply_port_bind] at hZ ⊢
      obtain ⟨-, hr⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hZ
      cases p with
      | query =>
        rw [extractable_runFrom_query, recording_runFrom_query]
        exact .same _ (queryActWires_resolve_ne_anc l) _ _ _
          (ih () (hq := (Nat.sub_le _ _).trans hq) (hZ := hr ()))
      | read x =>
        rw [extractable_runFrom_read, recording_runFrom_read, DBLayout.readStep, DBLayout.readStep]
        exact .same _ (readEmb_ne_anc x) _ _ _ (.measure _ scr_ne_anc _ _ fun v =>
          .same _ scr_ne_anc _ _ _ (ih v (hq := (Nat.sub_le _ _).trans hq) (hZ := hr v)))
      | extract t =>
        rw [extractable_runFrom_extract_init, recording_runFrom_extract]
        have hdb := dbLocal_runFrom addr (hr none) (isCostBounded_readCost (hr none))
          ((Book.init : Book X n).extract t none)
        refine .cut ⟨t, _, (Nat.sub_le _ _).trans hq, ?_, hdb, ?_⟩
        · refine congrArg (cutStep WZ t) (funext fun ξ => ?_)
          rw [Book.init_extract t ξ]
          exact extractable_runFrom_fix addr _ rfl ξ
        · exact recording_leaves addr (fun b => b.cut = some (t, none))
            (fun b x v h => by rw [Book.read_cut]; exact h)
            (fun b t' h => by rw [Book.extract_of_cut h]; exact h) _ rfl

variable (Ref : Type) [Fintype Ref] [DecidableEq Ref]

/-- The target of an output: that of its cut, and `0` before the cut, as in `Logged`. -/
def cutTarget (o : β × Book X n) : Fin n → Bool :=
  (o.2.cut.map Prod.fst).getD fun _ => false

/-- **Measuring at the cut against measuring at the end**: for a blind program `Z₀` with at
most `q` queries and reads, a score `s` with values in `[0, 1]` on the outputs and the final
bookkeeping, and a vector `φ` with the ancilla at `0`, the extractable oracle's path functional
and the recording oracle's end-measured mass, at the target of the cut and with `x̂` fixed to the
outcome, differ by at most `8 q √(2 / 2ⁿ) ‖φ‖²`. -/
theorem abs_histMass_extractable_sub_cutMass_le (Z₀ : ProbOracleComp (BlindPorts X n a WZ) β)
    {q : ℕ} (hZ : OracleComp.IsCostBounded (portCost OraclePort.cost)
      (liftReply OraclePort.forgetReply Z₀) q)
    (s : β × Book X n → ℝ) (hs0 : ∀ o, 0 ≤ s o) (hs1 : ∀ o, s o ≤ 1)
    {φ : EuclideanSpace ℂ (ClosedDev (WZ ⊕ OracleWires X n) Ref)}
    (hφ : WiresZero (jointAnc WZ) φ) :
    |histMass (((ExtractableOracle n addr).host WZ).runFrom
        (liftReply OraclePort.forgetReply Z₀) Book.init) φ s -
      cutMass ((jointLayout WZ).firstHitMeas Ref) cutTarget
        (((RecordingOracle n addr).host WZ).runFrom (liftReply OraclePort.forgetReply Z₀)
          Book.init) φ (fun o ξ => s (o.1, o.2.fix ξ))| ≤
      q * (8 * √(2 / 2 ^ n)) * ‖φ‖ ^ 2 := by
  refine (cutForm_runFrom addr Z₀ le_rfl hZ).abs_histMass_sub_cutMass_le
    ((jointLayout WZ).isProjectiveMeas_firstHitMeas Ref) (by positivity) ?_ ?_ hφ
  · rintro ⟨z, b⟩ hb ξ
    change b = Book.init at hb
    subst hb
    rfl
  · rintro Y₀ Y₁ ⟨t, q', hq', rfl, hdb, hl⟩ ψ hψ
    have hlast : cutMass ((jointLayout WZ).firstHitMeas Ref) cutTarget Y₁ ψ
        (fun o ξ => s (o.1, o.2.fix ξ)) =
        massLast ((jointLayout WZ).firstHitMeas Ref t) Y₁ ψ (fun o ξ => s (o.1, o.2.fix ξ)) :=
      cutMass_eq_massLast (fun h => by
        have hh : (History.output Y₁ h).2.cut = some (t, none) := hl h
        simp [cutTarget, hh]) ψ _
    rw [histMass_cutStep Ref t (fun ξ => Prod.map id (Book.fix ξ)) Y₁ hψ, hlast]
    refine (hdb.abs_massFirst_sub_massLast_le Ref t _ (fun _ _ => hs0 _) (fun _ _ => hs1 _)
      ψ).trans ?_
    have hq'' : (q' : ℝ) ≤ q := by exact_mod_cast hq'
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq'' (by positivity))
      (by positivity)

/-- **E1's swap**: for a blind program and a score of the program's output alone, the extractable
oracle and the recording oracle differ by at most `8 q √(2 / 2ⁿ) ‖φ‖²` in path functional, from a
vector with the ancilla at `0`. -/
theorem abs_histMass_extractable_sub_recording_le (Z₀ : ProbOracleComp (BlindPorts X n a WZ) β)
    {q : ℕ} (hZ : OracleComp.IsCostBounded (portCost OraclePort.cost)
      (liftReply OraclePort.forgetReply Z₀) q)
    (s : β → ℝ) (hs0 : ∀ z, 0 ≤ s z) (hs1 : ∀ z, s z ≤ 1)
    {φ : EuclideanSpace ℂ (ClosedDev (WZ ⊕ OracleWires X n) Ref)}
    (hφ : WiresZero (jointAnc WZ) φ) :
    |histMass (((ExtractableOracle n addr).host WZ).runFrom
        (liftReply OraclePort.forgetReply Z₀) Book.init) φ (fun o => s o.1) -
      histMass (((RecordingOracle n addr).host WZ).runFrom
        (liftReply OraclePort.forgetReply Z₀) Book.init) φ (fun o => s o.1)| ≤
      q * (8 * √(2 / 2 ^ n)) * ‖φ‖ ^ 2 := by
  have h := abs_histMass_extractable_sub_cutMass_le addr Ref Z₀ hZ (fun o => s o.1)
    (fun _ => hs0 _) (fun _ => hs1 _) hφ
  have hc : cutMass ((jointLayout WZ).firstHitMeas Ref) cutTarget
      (((RecordingOracle n addr).host WZ).runFrom (liftReply OraclePort.forgetReply Z₀)
        Book.init) φ (fun o _ => s o.1) =
      histMass (((RecordingOracle n addr).host WZ).runFrom
        (liftReply OraclePort.forgetReply Z₀) Book.init) φ (fun o => s o.1) :=
    cutMass_const ((jointLayout WZ).isProjectiveMeas_firstHitMeas Ref) _ φ _
  rw [← hc]
  exact h

/-- **E2's swap**: for a blind program, the probability mass of `bad` in the extractable oracle's
run and the recording oracle's end-measured mass of "some logged address is not the outcome", at
the target of the cut, differ by at most `8 q √(2 / 2ⁿ) ‖φ‖²`, from a vector with the ancilla at
`0`. The second is the left side of `Logged.sum_firstHit_le`. -/
theorem abs_histMass_bad_sub_le (Z₀ : ProbOracleComp (BlindPorts X n a WZ) β)
    {q : ℕ} (hZ : OracleComp.IsCostBounded (portCost OraclePort.cost)
      (liftReply OraclePort.forgetReply Z₀) q)
    {φ : EuclideanSpace ℂ (ClosedDev (WZ ⊕ OracleWires X n) Ref)}
    (hφ : WiresZero (jointAnc WZ) φ) :
    |histMass (((ExtractableOracle n addr).host WZ).runFrom
        (liftReply OraclePort.forgetReply Z₀) Book.init) φ (fun o => if o.2.bad then 1 else 0) -
      ∑ h : History (((RecordingOracle n addr).host WZ).runFrom
          (liftReply OraclePort.forgetReply Z₀) Book.init),
        History.weight _ h * ∑ ξ,
          (if ∃ x ∈ (History.output _ h).2.log, ξ ≠ some x then (1 : ℝ) else 0) *
          ‖((jointLayout WZ).firstHitMeas Ref
            (((History.output _ h).2.cut.map Prod.fst).getD fun _ => false) ξ).toEuclideanLin
            ((placedKraus Ref _ h).toEuclideanLin φ)‖ ^ 2| ≤
      q * (8 * √(2 / 2 ^ n)) * ‖φ‖ ^ 2 := by
  have h := abs_histMass_extractable_sub_cutMass_le addr Ref Z₀ hZ
    (fun o => if o.2.bad then 1 else 0)
    (fun o => show (0 : ℝ) ≤ if o.2.bad then 1 else 0 by split_ifs <;> norm_num)
    (fun o => show (if o.2.bad then 1 else 0 : ℝ) ≤ 1 by split_ifs <;> norm_num) hφ
  have hc : cutMass ((jointLayout WZ).firstHitMeas Ref) cutTarget
      (((RecordingOracle n addr).host WZ).runFrom (liftReply OraclePort.forgetReply Z₀)
        Book.init) φ (fun o ξ => if (o.2.fix ξ).bad then 1 else 0) =
      cutMass ((jointLayout WZ).firstHitMeas Ref) cutTarget
      (((RecordingOracle n addr).host WZ).runFrom (liftReply OraclePort.forgetReply Z₀)
        Book.init) φ (fun o ξ => if ∃ x ∈ o.2.log, ξ ≠ some x then 1 else 0) :=
    cutMass_congr (fun h ξ => by simp [(recording_leaves_inv addr _ h).fix_bad]) φ
  rw [hc] at h
  exact h

end Cut

/-! ### The start state -/

section Start

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

omit [Fintype Ref] [DecidableEq Ref] in
/-- `|0⟩` keeps any wires at `0`. -/
theorem wiresZero_zeroVec {V : Type} [Wires V] {p : ℕ} (w : Fin p ↪ V)
    (ρ : EuclideanSpace ℂ Ref) : WiresZero w (zeroVec (V := V) ρ) := by
  intro z hz
  simp only [zeroVec, WithLp.ofLp_toLp]
  rw [ite_eq_right]
  intro h
  refine absurd ?_ hz
  funext i
  simp [h]

/-- **The zero-extended start state of a machine** (`zeroExtend`, as `QMachine.run` uses it): the
program's wires at `0` next to `ρ`, with the machine's register appended at `0`, is `|0⟩` next to
`ρ` on the joint register. -/
theorem zeroExtend_pureDeviceState_zeroVec {WZ O : Type} [Wires WZ] [Wires O]
    (ρ : EuclideanSpace ℂ Ref) (hρ : ‖ρ‖ = 1) :
    zeroExtend (pureDeviceState (zeroVec (V := WZ) ρ) ((norm_zeroVec ρ).trans hρ))
        (Wires.card O) =
      pureDeviceState (zeroVec (V := WZ ⊕ O) ρ) ((norm_zeroVec ρ).trans hρ) := by
  apply DeviceState.ext
  · change densityConj _ (pureState _) = pureState _
    rw [densityConj_pureState]
    congr 1
    ext ⟨u, r⟩
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      embedMatrix, zeroVec, WithLp.ofLp_toLp, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single ((fun _ => false), r)]
    · simp only [Prod.map_apply, zeroIndex_zeros, id_eq, Prod.mk.injEq, and_true, ↓reduceIte]
      exact if_congr Iff.rfl rfl rfl
    · rintro ⟨x, r'⟩ _ hx
      by_cases hx0 : x = fun _ => false
      · subst hx0
        have hr : ¬r = r' := fun h => hx (by rw [h])
        simp [hr]
      · simp [hx0]
    · simp
  · rfl

/-- **A machine with a fixed initial state, run from `|0⟩`**: the expected score of the output of
`M.run` is the path functional of the hosted run from `|0⟩` next to `ρ`. -/
theorem sum_run_zeroVec {O ιE : Type} {LE Rp : ιE → Type} [Wires O] {WZ : Type} [Wires WZ]
    {α : Type} [Fintype α] (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE Rp)
    (s₀ : M.State) (hM : M.init = pure s₀) (Z : ProbOracleComp (QPorts WZ LE Rp) α)
    {ρ : EuclideanSpace ℂ Ref} (hρ : ‖ρ‖ = 1) (s : α → ℝ) :
    ∑ b, s b * (M.run Z (pureDeviceState (zeroVec ρ) ((norm_zeroVec ρ).trans hρ)) b).toReal =
      histMass ((M.host WZ).runFrom Z s₀) (zeroVec ρ) fun o => s o.1 := by
  rw [QMachine.run_of_init_pure M Z _ s₀ hM, zeroExtend_pureDeviceState_zeroVec ρ hρ,
    ← histMass_eq_sum_runWith, histMass_map]
  rfl

variable {X : Type} [Fintype X] [LinearOrder X] {n a : ℕ} (addr : (Fin a → Bool) → Option X)
  {WZ : Type} [Wires WZ] {β : Type}

/-- **E1's swap, for the machines**: for a blind program with at most `q` queries and reads and a
score with values in `[0, 1]`, run from `|0⟩` next to a unit vector `ρ`, the expected scores of the
output against `forget` of the extractable oracle and against `forget` of the recording oracle
differ by at most `8 q √(2 / 2ⁿ)`. -/
theorem abs_sum_run_forget_sub_le [Fintype β] (Z₀ : ProbOracleComp (BlindPorts X n a WZ) β)
    {q : ℕ} (hZ : OracleComp.IsCostBounded (portCost OraclePort.cost)
      (liftReply OraclePort.forgetReply Z₀) q)
    (s : β → ℝ) (hs0 : ∀ z, 0 ≤ s z) (hs1 : ∀ z, s z ≤ 1) {ρ : EuclideanSpace ℂ Ref}
    (hρ : ‖ρ‖ = 1) :
    |∑ z, s z * ((forget (ExtractableOracle n addr)).run Z₀
        (pureDeviceState (zeroVec ρ) ((norm_zeroVec ρ).trans hρ)) z).toReal -
      ∑ z, s z * ((forget (RecordingOracle n addr)).run Z₀
        (pureDeviceState (zeroVec ρ) ((norm_zeroVec ρ).trans hρ)) z).toReal| ≤
      q * (8 * √(2 / 2 ^ n)) := by
  rw [forget, forget, run_mapReply, run_mapReply,
    sum_run_zeroVec (ExtractableOracle n addr) Book.init rfl _ hρ,
    sum_run_zeroVec (RecordingOracle n addr) Book.init rfl _ hρ]
  have h := abs_histMass_extractable_sub_recording_le addr Ref Z₀ hZ s hs0 hs1
    (wiresZero_zeroVec (jointAnc WZ) ρ)
  rwa [norm_zeroVec, hρ, one_pow, mul_one] at h

/-- **The bad event of the extractable oracle (E2)**: for a blind program with at most `q` queries
and reads, `r` of them reads, run from `|0⟩` next to a unit vector `ρ`, the probability mass of
`bad` in the extractable oracle's run is at most
`8 q √(2 / 2ⁿ) + 2 r / 2ⁿ + 32/9 q³ / 2ⁿ`. -/
theorem histMass_bad_le (Z₀ : ProbOracleComp (BlindPorts X n a WZ) β) {q r : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost OraclePort.cost)
      (liftReply OraclePort.forgetReply Z₀) q)
    (hZr : OracleComp.IsCostBounded (portCost OraclePort.readCost)
      (liftReply OraclePort.forgetReply Z₀) r)
    {ρ : EuclideanSpace ℂ Ref} (hρ : ‖ρ‖ = 1) :
    histMass (((ExtractableOracle n addr).host WZ).runFrom
        (liftReply OraclePort.forgetReply Z₀) Book.init) (zeroVec ρ)
        (fun o => if o.2.bad then 1 else 0) ≤
      q * (8 * √(2 / 2 ^ n)) + (2 * r / 2 ^ n + 32 / 9 * q ^ 3 / 2 ^ n) := by
  have h1 := abs_histMass_bad_sub_le addr Ref Z₀ hZ (wiresZero_zeroVec (jointAnc WZ) ρ)
  have h2 := (logged_runFrom addr hZ hZr Book.init fun _ => rfl).sum_firstHit_le hρ
  rw [norm_zeroVec, hρ, one_pow, mul_one] at h1
  have h3 := (abs_sub_le_iff.mp h1).1
  calc _ = _ - _ + _ := (sub_add_cancel _ _).symm
    _ ≤ _ := add_le_add h3 h2

end Start

end Cslib.Crypto.Protocols.UC.Quantum.Extraction
