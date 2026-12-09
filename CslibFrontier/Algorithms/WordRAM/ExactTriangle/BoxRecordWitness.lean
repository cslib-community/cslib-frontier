/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordBoxProduct
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordWitness.Width
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordWitness.Exec
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.CallableBox.Width

/-!
# Box product followed by original-weight witness verification

The selected record executes the threshold-aware `RecordBoxProduct.program` backend on its renamed
320-register bank and then runs the read-only `RecordWitness.consume` verifier. Execution is proved
both from a genuine producer `Instances.Output` (`exec_of_output`) and at an arbitrary physical
record ordinal without an all-record `Output` (`exec_at_record`), together with the physical width
admission bound (`physical_fits`).

## Main definitions

* `BoxRecordWitness.program`: box-product call followed by the original-weight witness consumer.

## Main results

* `BoxRecordWitness.exec_of_output`: execution from a genuine producer `Instances.Output`.
* `BoxRecordWitness.exec_at_record`: execution at an arbitrary physical ordinal with dirty scratch.
* `BoxRecordWitness.outputBase_lt_window`: product output slice precedes the virtual window bound.
* `BoxRecordWitness.physical_fits`: physical admission bound from the original producer word bound.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.BoxRecordWitness

open RecordWitness
open Cslib.WordRAM Cslib.Matrix Cslib.Algorithms.ExactTriangle
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage

/-- Actual box-product call followed by the unchanged original-weight consumer. -/
@[expose] def program : Code .standard 400 :=
  .seq (RecordBoxProduct.program.rename productBank) consume

/-- Execute the actual product and verifier from one genuine producer output. No product
execution, accepted-pair list, witness or time certificate is a hypothesis. -/
theorem exec_of_output {w U m n g p : ℕ} (values : ℕ → ℤ)
    (AB BC AC : ℕ → ℕ → ℤ) (initial : Data 64) (x : Data 400)
    (h : Instances.Output n (D m) g p values initial
      ((x.comap productBank).comap RecordProduct.producerBank))
    (hD : 16 ≤ D m) (hg : 1 ≤ g) (hp : p ≠ 0) (hN : D m ^ 18 ≤ n)
    (hheaderD : initial.mem 1 = D m) (hheaderG : initial.mem 2 = g)
    (hheaderN : initial.mem 3 = n)
    (idx : InstanceIndex p)
    (hidx : idx ∈ instanceIndices (fun a b : Fin n => values (pairIndex (a, b))) (D m) g p)
    (hi : x.regs (productBank RecordProduct.Reg.ordinal) =
      RecordProduct.recordOrdinal n (D m) g p values idx)
    (hmem : ∀ a < n, ∀ b < n,
      x.mem (5 + (a * n + b)) = Signed.encode (AB a b) ∧
      x.mem (5 + n * n + (a * n + b)) = Signed.encode (BC a b) ∧
      x.mem (5 + n * n + n * n + (a * n + b)) = Signed.encode (AC a b))
    (hmag : ∀ a < n, ∀ b < n,
      (AB a b).natAbs ≤ U ∧ (BC a b).natAbs ≤ U ∧ (AC a b).natAbs ≤ U)
    (hU : GenericRAM.Signed.Fits w (2 * U : ℕ))
    (hfit : Fits (w + 2) (witnessWindow n (D m) g (x.regs (productBank 42))
      (RecordProduct.recordQueryCount n (D m) p values idx)
      (QueriedProduct.outputBase (21 * m) m n
        (RecordProduct.recordQueryCount n (D m) p values idx)))) :
    WitnessPost program (w := w) (g := g) hD hN values AB BC AC x idx
      (RecordBoxProduct.timeBound (m := m)) :=
  RecordBackend.exec_witness_of_output RecordBoxProduct.backend values AB BC AC initial x h hD hg
    hp hN hheaderD hheaderG hheaderN idx hidx hi hmem hmag hU hfit

/-- Execute the complete box backend and original-weight verifier at an arbitrary physical
record ordinal. Only this descriptor and matrix pair are required; the logical index still
identifies the original chunk, piece and ordered query occurrences. Scratch may be dirty. -/
theorem exec_at_record {w U m n g p i : ℕ} (values : ℕ → ℤ)
    (AB BC AC : ℕ → ℕ → ℤ) (x : Data 400)
    (hD : 16 ≤ D m) (hN : D m ^ 18 ≤ n)
    (hheaderD : x.mem 1 = D m) (hheaderG : x.mem 2 = g)
    (hheaderN : x.mem 3 = n)
    (idx : InstanceIndex p)
    (hi : x.regs (productBank RecordProduct.Reg.ordinal) = i)
    (hview :
      let heap := x.regs (productBank 42)
      let base := x.regs (productBank (RecordProduct.producerBank Instances.output)) +
        i * (6 + 2 * (n * D m))
      let q := RecordProduct.recordQueries n (D m) p idx
      let Q := RecordProduct.recordQueryCount n (D m) p values idx
      5 + 3 * (n * n) ≤ heap ∧ base + 6 ≤ heap ∧ q + 2 * Q ≤ heap ∧
        idx.piece * pieceSize (D m) g ≤ n ∧
        (∀ j : Fin 6, x.mem (base + j.val) =
          ![idx.residue.val, idx.piece, q, Q, base + 6, base + 6 + n * D m] j) ∧
        (∀ j < Q, x.mem (q + 2 * j) < n ∧ x.mem (q + 2 * j + 1) < n))
    (hspan : x.regs (productBank 39) + i * (6 + 2 * (n * D m)) +
      6 + 2 * (n * D m) ≤ x.regs (productBank 42))
    (hleft :
      let base := x.regs (productBank 39) + i * (6 + 2 * (n * D m))
      (Block.mk (base + 6) (n * D m)).Realizes x.mem (fun j =>
        WriteMatrices.entry false (RecordProduct.matrixArgs n (D m) g p idx.residue.val idx.piece)
          (fun q => (values (2 * (n * n) + q) % (p : ℤ)).toNat) j.val))
    (hright :
      let base := x.regs (productBank 39) + i * (6 + 2 * (n * D m))
      (Block.mk (base + 6 + n * D m) (n * D m)).Realizes x.mem (fun j =>
        WriteMatrices.entry true (RecordProduct.matrixArgs n (D m) g p idx.residue.val idx.piece)
          (fun q => (values (n * n + q) % (p : ℤ)).toNat) j.val))
    (hmem : ∀ a < n, ∀ b < n,
      x.mem (5 + (a * n + b)) = Signed.encode (AB a b) ∧
      x.mem (5 + n * n + (a * n + b)) = Signed.encode (BC a b) ∧
      x.mem (5 + n * n + n * n + (a * n + b)) = Signed.encode (AC a b))
    (hmag : ∀ a < n, ∀ b < n,
      (AB a b).natAbs ≤ U ∧ (BC a b).natAbs ≤ U ∧ (AC a b).natAbs ≤ U)
    (hU : GenericRAM.Signed.Fits w (2 * U : ℕ))
    (hfit : Fits (w + 2) (witnessWindow n (D m) g (x.regs (productBank 42))
      (RecordProduct.recordQueryCount n (D m) p values idx)
      (QueriedProduct.outputBase (21 * m) m n
        (RecordProduct.recordQueryCount n (D m) p values idx)))) :
    WitnessPost program (w := w) (g := g) hD hN values AB BC AC x idx
      (RecordBoxProduct.timeBound (m := m)) := by
  apply RecordWitness.exec_after_record_product values AB BC AC x hD hN
    hheaderD hheaderG hheaderN idx hi hview hmem hmag hU
    RecordBoxProduct.program _ (QueriedProduct.outputBase (21 * m) m n
      (RecordProduct.recordQueryCount n (D m) p values idx)) ?_ hfit
  let hn : 0 < n := lt_of_lt_of_le (by omega : 0 < D m)
    ((Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN)
  let base := x.regs (productBank 39) + i * (6 + 2 * (n * D m))
  let q := RecordProduct.recordQueries n (D m) p idx
  let Q := RecordProduct.recordQueryCount n (D m) p values idx
  let qs := RecordProduct.decodedQueries hn x.mem q Q
  obtain ⟨_, hrec, hq, _, hdr, hcoords⟩ := hview
  have hbank : RecordProduct.producerBank Instances.output = (39 : Fin 320) := by decide
  rw [hbank] at hdr
  have hlen : qs.length = Q := RecordProduct.decodedQueries_length hn x.mem q Q
  have hl := RecordProduct.raw_left_block values idx x.mem qs hleft
  have hr := RecordProduct.raw_right_block hn values idx x.mem qs hright
  obtain ⟨r, he, rr, rv, rm, rg⟩ := RecordBoxProduct.exec
    (b := x.regs (productBank 42)) (i := i) (out := x.regs (productBank 39))
    (rho := idx.residue.val) (piece := idx.piece)
    (RecordProduct.leftMatrix m n g p values idx)
    (RecordProduct.rightMatrix m n g p values idx) qs (x.comap productBank)
    hheaderD hheaderN hi rfl rfl hrec
    (by simpa only [hlen, Block.Realizes, Block.read, Data.comap_mem, Q] using hdr)
    (by omega)
    (by omega)
    (by simpa only [hlen] using hq) hl hr
    (by simpa only [hlen, qs, Q, q, Data.comap_mem] using
      (RecordProduct.decodedQueries_words hn x.mem
      (RecordProduct.leftMatrix m n g p values idx)
      (RecordProduct.rightMatrix m n g p values idx) hcoords))
    (RecordProduct.matrices_zero_one m n g p values idx).1
    (RecordProduct.matrices_zero_one m n g p values idx).2 hN
    (hfit.of_le (by unfold witnessWindow; simp only [hlen, Q]; omega))
  refine ⟨r, he, ?_, ?_, ?_, rg⟩
  · simpa only [hlen] using rr
  · simpa only [hlen, Nat.add_assoc] using rv
  · simpa only [hlen, Q, Data.comap_mem] using rm

/-- The existing product's output slice precedes its admitted virtual-window boundary. -/
theorem outputBase_lt_window {m n Q : ℕ} (hN : D m ^ 18 ≤ n) :
    QueriedProduct.outputBase (21 * m) m n Q < CallableProduct.windowSize n Q := by
  have hbox : QueriedProduct.wordBudget (21 * m) m n Q ≤
      BoxProduct.wordBudget (21 * m) m (m / 9) n Q := by
    unfold BoxProduct.wordBudget
    omega
  exact ((QueriedProduct.outputBase_le_wordBudget (21 * m) m n Q).trans hbox).trans_lt
    (CallableBoxProduct.source_admission (Nat.div_le_self m 9) hN).2.2

/-- Every pointer and temporary of the actual per-record caller fits from the original
producer word bound and the actual chunk count. No intermediate fit certificate is supplied. -/
theorem physical_fits {w m n g p A heap Q : ℕ}
    (hheap : heap ≤ PreparationInput.wordBound n (D m) g p A)
    (hQ : Q ≤ n ^ 2) (hN : D m ^ 18 ≤ n)
    (hW : admissionWidth n (D m) g p A ≤ w + 2) :
    Fits (w + 2) (witnessWindow n (D m) g heap Q
      (QueriedProduct.outputBase (21 * m) m n Q)) :=
  physical_fits_of_lt_window hheap hQ (outputBase_lt_window hN) hW

end Cslib.Algorithms.WordRAM.ExactTriangle.BoxRecordWitness
