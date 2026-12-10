/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ExactTriangle.Witnesses
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.Program
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Callable.Program
import CslibFrontier.Algorithms.ExactTriangle.PieceBounds
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.Prepare
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.StrideOmega

/-!
# Per-record execution, producer interface, and modular graph detection

Composes native record preparation with the relocated callable product (`exec_invoke`, `exec`),
packages the shared per-record backend interface (`RecordBackend`, `backend`,
`RecordBackend.OutputPost`, `RecordBackend.exec_of_output`, `exec_of_output`), and establishes
the common-neighbor and false-positive detection semantics of the producer's zero/one matrices
(`product_ne_zero_iff`, `product_answers_correct`, `failed_occurrences_le`).

## Main definitions

* `RecordProduct.timeBound`: complete per-record instruction bound including preparation and call.
* `RecordProduct.ExecPost`: postcondition for a 320-register per-record matrix-product backend.
* `RecordProduct.RecordBackend`, `RecordProduct.backend`: shared per-record backend interface and
  its tensor-level `19 * m` instance.
* `RecordProduct.RecordBackend.OutputPost`: backend execution postcondition on `Instances.Output`.

## Main results

* `RecordProduct.exec_invoke`, `RecordProduct.exec`: per-record callee invocation and execution.
* `RecordProduct.preparation_margin`: preparation work fits inside the virtual window.
* `RecordProduct.RecordBackend.exec_of_output`, `RecordProduct.exec_of_output`: execution over a
  genuine producer `Instances.Output`.
* `RecordProduct.product_ne_zero_iff`, `RecordProduct.product_answers_correct`,
  `RecordProduct.failed_occurrences_le`: common-neighbor semantics and false-positive bound.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.RecordProduct

open Cslib.WordRAM Cslib.Algorithms.ExactTriangle Cslib.Matrix
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage

theorem calleeBank_injective : Function.Injective calleeBank := fun _ _ h =>
  Fin.ext (by simpa only [calleeBank, Nat.add_left_cancel_iff] using congrArg Fin.val h)

/-- The concrete original-input callee derives its execution from the matrices and coordinate
occurrences. No execution or time certificate is accepted by this invocation rule. -/
theorem exec_invoke {W b m N : ℕ}
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (x : Data 320) (hb : x.regs Reg.base = b)
    (hinput : ∀ a, a < QueriedProduct.inputEnd m N qs.length →
      x.mem (b + a) =
        (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem a)
    (hX : ∀ i k, 0 ≤ X i k ∧ X i k ≤ 1) (hY : ∀ k j, 0 ≤ Y k j ∧ Y k j ≤ 1)
    (hN : D m ^ 18 ≤ N) (hfit : Fits W (b + 4 * CallableProduct.windowSize N qs.length + 1024)) :
    ∃ y, ExecWithin W invoke x y (CallableProduct.timeBound (m := m) qs + 2) ∧
      y.regs Reg.result = b + QueriedProduct.outputBase (19 * m) m N qs.length ∧
      (∀ i : Fin qs.length,
        y.mem (b + (QueriedProduct.outputBase (19 * m) m N qs.length + i.val)) =
          Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, a < QueriedProduct.inputEnd m N qs.length → y.mem (b + a) = x.mem (b + a)) ∧
      (∀ a, a < b ∨ b + CallableProduct.windowSize N qs.length ≤ a → y.mem a = x.mem a) ∧
      ∀ i : Fin 320, i.val < 128 → i ≠ Reg.result → y.regs i = x.regs i := by
  refine WP.exists_execWithin ?_
  unfold invoke
  wram_exec [hb]
  have hbase : ((x.set (calleeBank CallableProduct.Reg.base) b).comap calleeBank).regs
      CallableProduct.Reg.base = b := by simp [Data.comap, Data.set]
  wram_call (ExecWithin.rename_post (x := x.set (calleeBank CallableProduct.Reg.base) b)
      calleeBank_injective (CallableProduct.exec X Y qs _ hbase hinput hX hY hN hfit))
    with c ⟨⟨cr, _, _, av, ai, af⟩, hframe⟩
  change c.regs (calleeBank CallableProduct.Reg.result) = _ at cr
  wram_exec [cr]
  refine ⟨by wram_simp, av, ai, af, fun i hi hne => ?_⟩
  have hbank (j) : calleeBank j ≠ i := fun hj => by
    have h : 128 + j.val = i.val := congrArg Fin.val hj
    omega
  rw [Data.set_regs, Function.update_of_ne hne, hframe i hbank]
  wram_simp [(hbank _).symm]

section

attribute [local wram_arith] QueriedProduct.wordBudget QueriedProduct.inputEnd
  CallableProduct.windowSize

/-- The complete per-record charge includes actual decoding, copying and callee invocation. -/
@[expose, local wram_arith] def timeBound {m n : ℕ} (qs : List (Fin n × Fin n)) : ℕ :=
  CallableProduct.timeBound (m := m) qs + 8 * m + 14 * (n * D m) + 14 * qs.length + 71

/-- All preparation arithmetic and the original input lie below the already computed virtual
window. This follows from the existing actual product admission, rather than an input fit table. -/
theorem preparation_margin {m n Q : ℕ} (hN : D m ^ 18 ≤ n) :
    2 * (n * D m) + 2 * Q + 20 * m + D m + n + 256 < CallableProduct.windowSize n Q := by
  have hD : D m ≤ n := (Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN
  wram_omega [(CallableProduct.source_admission (Q := Q) hN).2.2]

/-- Postcondition of a 320-register per-record matrix-product backend at tensor level `L`. -/
abbrev ExecPost (prog : Code .standard 320) (L : ℕ) {m n : ℕ} (W b time : ℕ)
    (X : Matrix (Fin n) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin n) ℤ)
    (qs : List (Fin n × Fin n)) (x : Data 320) : Prop :=
  ∃ y, ExecWithin W prog x y time ∧
    y.regs Reg.result = b + QueriedProduct.outputBase L m n qs.length ∧
    (∀ j : Fin qs.length,
      y.mem (b + (QueriedProduct.outputBase L m n qs.length + j.val)) =
        Signed.encode ((X * Y) (qs.get j).1 (qs.get j).2)) ∧
    (∀ a, a < b ∨ b + CallableProduct.windowSize n qs.length ≤ a → y.mem a = x.mem a) ∧
    ∀ j : Fin 320, j.val < 65 → y.regs j = x.regs j

/-- Actual record-to-product execution, with only original input/readback premises and no
solver/run/time oracle. The final initialized client derives these premises from the producer. -/
theorem exec {W b m n i out rho piece s t q : ℕ}
    (X : Matrix (Fin n) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin n) ℤ)
    (qs : List (Fin n × Fin n)) (x : Data 320)
    (hD : x.mem 1 = D m) (hn : x.mem 3 = n)
    (hi : x.regs Reg.ordinal = i) (hout : x.regs 39 = out) (hb : x.regs 42 = b)
    (hrec : out + i * (6 + 2 * (n * D m)) + 6 ≤ b)
    (hrecord : (Block.mk (out + i * (6 + 2 * (n * D m))) 6).Realizes x.mem
      ![rho, piece, q, qs.length, s, t])
    (hsb : s + n * D m ≤ b) (htb : t + n * D m ≤ b)
    (hqb : q + 2 * qs.length ≤ b)
    (hleft : ∀ a < n * D m, x.mem (s + a) =
      (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem (5 + a))
    (hright : ∀ a < n * D m, x.mem (t + a) =
      (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem
        (5 + n * D m + a))
    (hqueries : ∀ a < 2 * qs.length, x.mem (q + a) =
      (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem
        (5 + 2 * (n * D m) + a))
    (hX : ∀ a k, 0 ≤ X a k ∧ X a k ≤ 1) (hY : ∀ k a, 0 ≤ Y k a ∧ Y k a ≤ 1)
    (hN : D m ^ 18 ≤ n)
    (hfit : Fits W (2 * b + 4 * CallableProduct.windowSize n qs.length + 1024)) :
    ExecPost program (19 * m) W b (timeBound (m := m) qs) X Y qs x := by
  have hmargin := preparation_margin (Q := qs.length) hN
  obtain ⟨a, ha, ab, ain, af, ar⟩ := exec_prepare X Y qs x hD hn hi hout hb hrec hrecord
    hsb htb hqb hleft hright hqueries (hfit.of_le (by omega))
  obtain ⟨y, hy, yr, yv, yi, yf, yg⟩ := exec_invoke X Y qs a ab ain hX hY hN
    (hfit.of_le (by omega))
  refine ⟨y, (ha.seq hy).mono (by wram_omega), yr, yv, ?_, ?_⟩
  · intro j hj
    rw [yf j hj]
    exact af j (by wram_omega)
  · intro j hj
    have hne : j ≠ Reg.result := by intro h; subst j; simp [Reg.result] at hj
    exact (yg j (by omega) hne).trans (ar j hj)

end

/-- Common execution interface of a 320-register per-record matrix-product backend
(`RecordProduct` at tensor level `19 * m`, `RecordBoxProduct` at tensor level `21 * m`). -/
structure RecordBackend where
  /-- Native 320-register record-consumer program. -/
  program : Code .standard 320
  /-- Tensor level `L m` (`19 * m` or `21 * m`). -/
  level : ℕ → ℕ
  /-- Per-record instruction bound for scale `m` and query list `qs`. -/
  timeBound : ℕ → {n : ℕ} → List (Fin n × Fin n) → ℕ
  /-- Fixed instruction-count and physical-width-independence certificate. -/
  program_fixed : program.size ≤ 131584 ∧ ¬program.ReadsWidth
  /-- Record-to-product execution from a single descriptor and raw source spans. -/
  exec : ∀ {W b m n i out rho piece s t q : ℕ}
    (X : Matrix (Fin n) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin n) ℤ)
    (qs : List (Fin n × Fin n)) (x : Data 320),
    x.mem 1 = D m → x.mem 3 = n →
    x.regs Reg.ordinal = i → x.regs 39 = out → x.regs 42 = b →
    out + i * (6 + 2 * (n * D m)) + 6 ≤ b →
    (Block.mk (out + i * (6 + 2 * (n * D m))) 6).Realizes x.mem
      ![rho, piece, q, qs.length, s, t] →
    s + n * D m ≤ b → t + n * D m ≤ b → q + 2 * qs.length ≤ b →
    (∀ a < n * D m, x.mem (s + a) =
      (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem (5 + a)) →
    (∀ a < n * D m, x.mem (t + a) =
      (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem
        (5 + n * D m + a)) →
    (∀ a < 2 * qs.length, x.mem (q + a) =
      (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem
        (5 + 2 * (n * D m) + a)) →
    (∀ a k, 0 ≤ X a k ∧ X a k ≤ 1) → (∀ k a, 0 ≤ Y k a ∧ Y k a ≤ 1) →
    D m ^ 18 ≤ n →
    Fits W (2 * b + 4 * CallableProduct.windowSize n qs.length + 1024) →
    ExecPost program (level m) W b (timeBound m qs) X Y qs x

/-- The `RecordProduct` backend at tensor level `19 * m`. -/
abbrev backend : RecordBackend where
  program := program
  level m := 19 * m
  timeBound m {_n} qs := timeBound (m := m) qs
  program_fixed := program_fixed
  exec := @exec

/-- Postcondition of executing per-record backend `B` on an occupied `Instances.Output` record,
retaining exact matrix-product answers, caller memory/register frames and query sparsity. -/
abbrev RecordBackend.OutputPost (B : RecordBackend) {W m n g p : ℕ} (hD : 16 ≤ D m)
    (hN : D m ^ 18 ≤ n) (values : ℕ → ℤ) (x : Data 320) (idx : InstanceIndex p) : Prop :=
  let hn : 0 < n := lt_of_lt_of_le (by omega : 0 < D m)
    ((Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN)
  let qs := decodedQueries hn x.mem (recordQueries n (D m) p idx)
    (recordQueryCount n (D m) p values idx)
  ∃ y, ExecWithin W B.program x y (B.timeBound m qs) ∧
    y.regs Reg.result = x.regs 42 + QueriedProduct.outputBase (B.level m) m n qs.length ∧
    (∀ j : Fin qs.length,
      y.mem (x.regs 42 + (QueriedProduct.outputBase (B.level m) m n qs.length + j.val)) =
        Signed.encode ((leftMatrix m n g p values idx * rightMatrix m n g p values idx)
          (qs.get j).1 (qs.get j).2)) ∧
    (∀ a, a < x.regs 42 ∨ x.regs 42 + CallableProduct.windowSize n qs.length ≤ a →
      y.mem a = x.mem a) ∧
    (∀ j : Fin 320, j.val < 65 → y.regs j = x.regs j) ∧
    qs.length * 2 ^ m ≤ n ^ 2

/-- Generic producer-to-backend execution for any `RecordBackend`. -/
theorem RecordBackend.exec_of_output (B : RecordBackend) {W m n g p : ℕ} (values : ℕ → ℤ)
    (initial : Data 64) (x : Data 320)
    (h : Instances.Output n (D m) g p values initial (x.comap producerBank))
    (hD : 16 ≤ D m) (hg : 1 ≤ g) (hp : p ≠ 0) (hN : D m ^ 18 ≤ n)
    (hheaderD : initial.mem 1 = D m) (hheaderN : initial.mem 3 = n)
    (idx : InstanceIndex p)
    (hidx : idx ∈ instanceIndices (fun a b : Fin n => values (pairIndex (a, b))) (D m) g p)
    (hi : x.regs Reg.ordinal = recordOrdinal n (D m) g p values idx)
    (hfit : Fits W (2 * x.regs 42 +
      4 * CallableProduct.windowSize n (recordQueryCount n (D m) p values idx) + 1024)) :
    B.OutputPost (W := W) (g := g) hD hN values x idx := by
  obtain ⟨hDmem, hnmem, hrec, hdr, hs, ht, hq, hl, hr, hqs, hQ⟩ :=
    producer_readback values initial x h hD hg hp hN hheaderD hheaderN idx hidx
  obtain ⟨y, hy, yr, yv, yf, yg⟩ := B.exec (b := x.regs 42)
    (i := recordOrdinal n (D m) g p values idx) (out := x.regs 39)
    (rho := idx.residue.val) (piece := idx.piece)
    (leftMatrix m n g p values idx) (rightMatrix m n g p values idx) _ x
    hDmem hnmem hi rfl rfl hrec hdr hs ht hq hl hr hqs
    (matrices_zero_one m n g p values idx).1
    (matrices_zero_one m n g p values idx).2 hN
    (by simpa only [decodedQueries_length] using hfit)
  exact ⟨y, hy, yr, yv, yf, yg, hQ⟩

/-- Full adapter execution over a genuine producer output. Every descriptor and source-span
premise of `exec` is derived here from the actual output; none remains an independent caller
certificate. A following initialized client obtains this output by executing the producer. -/
theorem exec_of_output {W m n g p : ℕ} (values : ℕ → ℤ)
    (initial : Data 64) (x : Data 320)
    (h : Instances.Output n (D m) g p values initial (x.comap producerBank))
    (hD : 16 ≤ D m) (hg : 1 ≤ g) (hp : p ≠ 0) (hN : D m ^ 18 ≤ n)
    (hheaderD : initial.mem 1 = D m) (hheaderN : initial.mem 3 = n)
    (idx : InstanceIndex p)
    (hidx : idx ∈ instanceIndices (fun a b : Fin n => values (pairIndex (a, b))) (D m) g p)
    (hi : x.regs Reg.ordinal = recordOrdinal n (D m) g p values idx)
    (hfit : Fits W (2 * x.regs 42 +
      4 * CallableProduct.windowSize n (recordQueryCount n (D m) p values idx) + 1024)) :
    backend.OutputPost (W := W) (g := g) hD hN values x idx :=
  backend.exec_of_output values initial x h hD hg hp hN hheaderD hheaderN idx hidx hi hfit

/-- The value matrices written by the producer and consumed by the actual native product
have precisely the common-neighbor semantics of the existing finite modular instance. -/
theorem product_ne_zero_iff {m n g p : ℕ} (values : ℕ → ℤ)
    (wAB wBC wAC : Fin n → Fin n → ℤ)
    (hD : 16 ≤ D m) (hg : 1 ≤ g) (hp : p ∈ Nat.sqrtPrimeWindow (D m))
    (hBC : ∀ b c, values (n * n + pairIndex (b, c)) = wBC b c)
    (hAC : ∀ a c, values (2 * (n * n) + pairIndex (a, c)) = wAC a c)
    (idx : InstanceIndex p) (a b : Fin n) :
    (leftMatrix m n g p values idx * rightMatrix m n g p values idx) a b ≠ 0 ↔
      (lopInstance wAB wBC wAC (D m) g p idx).HasCommonNeighbor a b := by
  classical
  let X := leftMatrix m n g p values idx
  let Y := rightMatrix m n g p values idx
  let G := lopInstance wAB wBC wAC (D m) g p idx
  let A := matrixArgs n (D m) g p idx.residue.val idx.piece
  let Rleft (q : ℕ) := (values (2 * (n * n) + q) % (p : ℤ)).toNat
  let Rright (q : ℕ) := (values (n * n + q) % (p : ℤ)).toNat
  have hpad : A.length * p ≤ D m := pieceLength_mul_le_of_mem_sqrtPrimeWindow hg hp
  have hp0 : 0 < p := (Nat.mem_sqrtPrimeWindow_iff_sq.mp hp).1.pos
  have loadLeft (u c : Fin n) : Rleft (u.val * n + c.val) = (wAC u c).natMod p :=
    congrArg (fun x => (x % (p : ℤ)).toNat) (hAC u c)
  have loadRight (u c : Fin n) : Rright (u.val * n + c.val) = (wBC u c).natMod p :=
    congrArg (fun x => (x % (p : ℤ)).toNat) (hBC u c)
  have edges (c : Fin n) (hc : c ∈ piece n (D m) g idx.piece)
      (v : Fin A.length) (label : Fin p) (j : Fin (D m))
      (hv : A.first + v.val = c.val) (hj : j.val = v.val * p + label.val) :
      (X a j = 1 ↔ G.adjA a (⟨c, hc⟩, label)) ∧
      (Y j b = 1 ↔ G.adjB (⟨c, hc⟩, label) b) := by
    have hl := MatrixSpec.left_lopInstance A Rleft wAB wBC wAC g idx.chunk idx.piece
      idx.residue rfl a c v label hc hv hpad loadLeft
    have hr := MatrixSpec.right_lopInstance A Rright wAB wBC wAC g idx.chunk idx.piece
      idx.residue b c v label hc hv loadRight
    constructor
    · change (WriteMatrices.entry false A Rleft (a.val * D m + j.val) : ℤ) = 1 ↔ _
      rw [hj]
      exact_mod_cast hl
    · change (WriteMatrices.entry true A Rright (j.val * n + b.val) : ℤ) = 1 ↔ _
      rw [hj]
      exact_mod_cast hr
  obtain ⟨hX, hY⟩ := matrices_zero_one m n g p values idx
  have hx (a j) : X a j = 0 ∨ X a j = 1 := by
    have := hX a j; change 0 ≤ X a j ∧ X a j ≤ 1 at this; omega
  have hy (j b) : Y j b = 0 ∨ Y j b = 1 := by
    have := hY j b; change 0 ≤ Y j b ∧ Y j b ≤ 1 at this; omega
  rw [LopsidedGraph.mul_apply_eq_commonNeighborCount_ofMatrices X Y ∅ hx hy, Nat.cast_ne_zero,
    (LopsidedGraph.ofMatrices X Y ∅).commonNeighborCount_ne_zero_iff a b]
  change (∃ j : Fin (D m), X a j = 1 ∧ Y j b = 1) ↔ G.HasCommonNeighbor a b
  constructor
  · rintro ⟨j, hleft, hright⟩
    have hj : j.val / p < A.length := by
      by_contra h
      have hz : WriteMatrices.entry false A Rleft (a.val * D m + j.val) = 0 :=
        MatrixSpec.left_padding A Rleft a j (Nat.not_lt.mp h)
      change (WriteMatrices.entry false A Rleft (a.val * D m + j.val) : ℤ) = 1 at hleft
      norm_num [hz] at hleft
    let v : Fin A.length := ⟨j.val / p, hj⟩
    let label : Fin p := ⟨j.val % p, Nat.mod_lt _ hp0⟩
    have hn : A.first + v.val < n := by
      have hl := min_le_right (pieceSize (D m) g) (n - A.first)
      have hv := v.isLt
      change v.val < min (pieceSize (D m) g) (n - A.first) at hv
      omega
    let c : Fin n := ⟨A.first + v.val, hn⟩
    have hc : c ∈ piece n (D m) g idx.piece := by
      apply (mem_piece_iff_interval hD hg c).mpr
      change A.first ≤ A.first + v.val ∧ A.first + v.val < A.first + A.length
      exact ⟨by omega, Nat.add_lt_add_left v.isLt _⟩
    have he : j.val = v.val * p + label.val := by
      simpa only [v, label, Nat.mul_comm] using (Nat.div_add_mod j.val p).symm
    obtain ⟨heL, heR⟩ := edges c hc v label j rfl he
    exact ⟨(⟨c, hc⟩, label), heL.mp hleft, heR.mp hright⟩
  · rintro ⟨⟨⟨c, hc⟩, label⟩, hleft, hright⟩
    obtain ⟨hv, hlen⟩ := piece_coordinate hD hg c hc
    let v : Fin A.length := ⟨c.val % pieceSize (D m) g, hlen⟩
    have hj : v.val * p + label.val < D m := by stride_omega [v.isLt, label.isLt]
    let j : Fin (D m) := ⟨v.val * p + label.val, hj⟩
    obtain ⟨heL, heR⟩ := edges c hc v label j hv rfl
    exact ⟨j, heL.mpr hleft, heR.mpr hright⟩

/-- The mathematical answers computed by the actual product discharge the finite recovery
contract. Correct answers are a conclusion here, not a solver assumption. -/
theorem product_answers_correct {m n g p : ℕ} (values : ℕ → ℤ)
    (wAB wBC wAC : Fin n → Fin n → ℤ)
    (hD : 16 ≤ D m) (hg : 1 ≤ g) (hp : p ∈ Nat.sqrtPrimeWindow (D m))
    (hBC : ∀ b c, values (n * n + pairIndex (b, c)) = wBC b c)
    (hAC : ∀ a c, values (2 * (n * n) + pairIndex (a, c)) = wAC a c) :
    AnswersCorrect wAB wBC wAC (D m) g p (fun idx q => decide
      ((leftMatrix m n g p values idx * rightMatrix m n g p values idx) q.1 q.2 ≠ 0)) := by
  intro idx _ q _
  simp only [decide_eq_true_eq]
  exact propext (product_ne_zero_iff values wAB wBC wAC hD hg hp hBC hAC idx q.1 q.2)

/-- Distinct occurrences of one actual query chunk that are accepted by the product but
have no original witness inject into the existing finite failed scans. Their number is
therefore bounded by the existing original-weight false-positive count. -/
theorem failed_occurrences_le {m n g p : ℕ} (values : ℕ → ℤ)
    (wAB wBC wAC : Fin n → Fin n → ℤ)
    (hD : 16 ≤ D m) (hg : 1 ≤ g) (hp : p ∈ Nat.sqrtPrimeWindow (D m))
    (hBC : ∀ b c, values (n * n + pairIndex (b, c)) = wBC b c)
    (hAC : ∀ a c, values (2 * (n * n) + pairIndex (a, c)) = wAC a c)
    (idx : InstanceIndex p) (hidx : idx ∈ instanceIndices wAB (D m) g p)
    (qs : List (Fin n × Fin n)) (default : Fin n × Fin n) (hqs : qs.Nodup)
    (hquery : ∀ q ∈ qs, q ∈ chunkOf wAB (D m) p idx.residue idx.chunk) :
    Nat.count (fun i =>
      (leftMatrix m n g p values idx * rightMatrix m n g p values idx)
          (qs.getD i default).1 (qs.getD i default).2 ≠ 0 ∧
        scanPiece wAB wBC wAC (D m) g idx.piece
          (qs.getD i default).1 (qs.getD i default).2 = none) qs.length ≤
      falsePositiveCount wAB wBC wAC p := by
  classical
  let ans : InstanceIndex p → Fin n × Fin n → Bool := fun idx q => decide
    ((leftMatrix m n g p values idx * rightMatrix m n g p values idx) q.1 q.2 ≠ 0)
  let P (i : ℕ) : Prop :=
    (leftMatrix m n g p values idx * rightMatrix m n g p values idx)
        (qs.getD i default).1 (qs.getD i default).2 ≠ 0 ∧
      scanPiece wAB wBC wAC (D m) g idx.piece
        (qs.getD i default).1 (qs.getD i default).2 = none
  let := Nat.CountSet.fintype P qs.length
  let failures := failedScans wAB wBC wAC (D m) g p ans
  have hget (i : ℕ) (hi : i < qs.length) : qs.getD i default = qs.get ⟨i, hi⟩ := by
    rw [List.getD_eq_getElem _ _ hi, List.get_eq_getElem]
  let f : {i : ℕ // i < qs.length ∧ P i} → {s // s ∈ failures} := fun i =>
    ⟨(idx, qs.get ⟨i.val, i.prop.1⟩), by
      apply Finset.mem_filter.mpr
      refine ⟨mem_acceptedPairs.mpr ⟨hidx, ?_, ?_⟩, ?_⟩
      · exact hquery _ (List.get_mem _ _)
      · simpa only [ans, decide_eq_true_eq, hget i.val i.prop.1] using i.prop.2.1
      · simpa only [scanOf, hget i.val i.prop.1] using i.prop.2.2⟩
  have hf : Function.Injective f := fun i j hij =>
    Subtype.ext <| congrArg Fin.val <|
      List.nodup_iff_injective_get.mp hqs (congrArg (fun s => s.val.2) hij)
  change Nat.count P qs.length ≤ _
  rw [Nat.count_eq_card_fintype]
  calc
    _ ≤ Fintype.card {s // s ∈ failures} := Fintype.card_le_of_injective f hf
    _ = failures.card := Fintype.card_coe _
    _ ≤ falsePositiveCount wAB wBC wAC p := card_failedScans_le
      (Nat.mem_sqrtPrimeWindow_iff_sq.mp hp).1.ne_zero
      (product_answers_correct values wAB wBC wAC hD hg hp hBC hAC)

end Cslib.Algorithms.WordRAM.ExactTriangle.RecordProduct
