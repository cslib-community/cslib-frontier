/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.Arguments
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.Catalogue
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.SavedGroups
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Pruned.Kernel
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Magnitude
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall

/-!
# One actual tile call on produced arrays and computed routing words

## Main results

* `QueriedProduct.exec_tileStep`: load the actual span, construct the kernel ABI, execute the
  native pruned kernel and propagate its returned epoch while advancing the real tile index.

The proof decodes typed queries from actual saved words; they are not program input.
The finite request set, encoding arrays, frames, arithmetic
fits and call charge are obtained from the actual producer contracts.
-/

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.QueriedProduct

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- One charged native tile, with the actual query set and a reusable timestamp directory.
The final memory witness contains every reported pruned value and is the same state whose
epoch is passed to the next tile. Its answers are the original signed matrix product. -/
public theorem exec_tileStep {w L m N A t E : ℕ} (hw : 0 < w) (hm : m ≤ L)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (old : ℕ → ℕ) (x : Data 160)
    (hp : Parameters L m N qs.length x) (hx : x.regs Reg.index = t)
    (ht : t < numBands L m N ^ 2) (hE : x.regs Reg.epoch = E) (hEbound : E ≤ epochBound L m N)
    (hg : SavedGroups L m N qs.length old x.mem) (he : EncodedBands hm X Y x.mem)
    (hvalues : ∀ i : Fin qs.length,
      old (Wanted.codeAddress L m N qs.length +
          CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
        (PrunedQuery.queryIndex
          (outStrOfPos (MaskTable.layout hm) (qs.get i).1 (qs.get i).2)).val)
    (hoffsets : ∀ t ≤ numBands L m N ^ 2,
      old (Wanted.offsetAddress L m N qs.length + t) =
        Nat.count (fun k => (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) k < t) qs.length)
    (hmarks : ∀ j < 10 ^ L, x.mem (stampBase L m N qs.length + j) ≤ E)
    (hX : ∀ i k, |X i k| ≤ (A : ℤ)) (hY : ∀ k j, |Y k j| ≤ (A : ℤ))
    (hmag : magnitudeBound L A < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m N qs.length)) :
    let a := x.mem (offsetBase L m N qs.length + t)
    let b := x.mem (offsetBase L m N qs.length + t + 1)
    let β := t / numBands L m N
    let γ := t % numBands L m N
    ∃ y,
      ExecWithin (w + 2) tileStep x y
        (4 * L + 29 * (b - a) +
          PrunedQuery.traceWeight (wantedStrings (MaskTable.layout hm) qs.toFinset β γ) + 64) ∧
      Parameters L m N qs.length y ∧ y.regs Reg.index = t + 1 ∧
      E + 1 ≤ y.regs Reg.epoch ∧ y.regs Reg.epoch ≤ E + 1 + PrunedQuery.epochAllowance L ∧
      SavedGroups L m N qs.length old y.mem ∧ EncodedBands hm X Y y.mem ∧
      (∀ j < 10 ^ L, y.mem (stampBase L m N qs.length + j) ≤ y.regs Reg.epoch) ∧
      (∀ i : Fin qs.length,
        (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) i.val = t →
          y.mem (groupedBase L m N qs.length +
              CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
            Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ p, ¬(groupedBase L m N qs.length + a ≤ p ∧
          p < groupedBase L m N qs.length + b) →
        ¬(scratchBase L m N qs.length ≤ p ∧ p < memoryEnd L m N qs.length) →
          y.mem p = x.mem p) := by
  dsimp only
  let B := numBands L m N
  let a := x.mem (offsetBase L m N qs.length + t)
  let b := x.mem (offsetBase L m N qs.length + t + 1)
  let β := t / B
  let γ := t % B
  let pa := BandPreparation.catalogueBase L m N + β * 10 ^ L
  let pb := BandPreparation.catalogueBase L m N + (B + γ) * 10 ^ L
  obtain ⟨hT, -, habQ, queries, hinput, hset, hmember⟩ := hg.decode_span hm qs hvalues hoffsets ht
  change (Fin (b - a) → OutStr L) at queries
  change Finset.univ.image queries = wantedStrings (MaskTable.layout hm) qs.toFinset β γ at hset
  have ⟨hβ, hγ⟩ : β < B ∧ γ < B := by
    simpa only [tiles, Finset.mem_product, Finset.mem_range] using hT
  have hpab : pa + 10 ^ L ≤ BandPreparation.memoryEnd L m N ∧
      pb + 10 ^ L ≤ BandPreparation.memoryEnd L m N := BandPreparation.tile_blocks_le hβ hγ
  have hlow : BandPreparation.memoryEnd L m N ≤ snapshotBase L m N qs.length ∧
      snapshotBase L m N qs.length ≤ offsetBase L m N qs.length ∧
      offsetBase L m N qs.length ≤ groupedBase L m N qs.length :=
    ⟨(producers_le_snapshot L m N qs.length).1, by unfold offsetBase; omega,
      by unfold groupedBase originalBase codeBase; omega⟩
  have hout : groupedBase L m N qs.length + qs.length = outputBase L m N qs.length := rfl
  have hqueries : codeBase L m N qs.length + qs.length ≤ groupedBase L m N qs.length := by
    unfold groupedBase originalBase; omega
  have hfree : outputBase L m N qs.length ≤ scratchBase L m N qs.length := by
    unfold scratchBase; omega
  have hbefore : BandPreparation.memoryEnd L m N ≤ scratchBase L m N qs.length := by omega
  have habsL (τ : Leaf L) : |encodingL (bandArrayL (MaskTable.layout hm) X β) τ| ≤
      ((7 ^ L * A : ℕ) : ℤ) := by
    exact_mod_cast abs_encodingL_le
      (abs_bandArrayL_le (MaskTable.layout hm) (by positivity) hX β) τ
  have habsR (τ : Leaf L) : |encodingR (bandArrayR (MaskTable.layout hm) Y γ) τ| ≤
      ((7 ^ L * A : ℕ) : ℤ) := by
    exact_mod_cast abs_encodingR_le
      (abs_bandArrayR_le (MaskTable.layout hm) (by positivity) hY γ) τ
  have hkernel := kernel_fits hfit ((Nat.le_add_right pa (10 ^ L)).trans hpab.1)
    ((Nat.le_add_right pb (10 ^ L)).trans hpab.2)
    (show codeBase L m N qs.length + a ≤ codeBase L m N qs.length + qs.length by omega)
    (show groupedBase L m N qs.length + a ≤ outputBase L m N qs.length by omega)
    (show b - a ≤ qs.length by omega) hEbound
  have hnext : Fits (w + 2) (t + 1) := allocated_fits hfit (by
    unfold memoryEnd stampBase scratchBase outputBase groupedBase originalBase codeBase offsetBase
    have h10 := Nat.zero_le (10 ^ L)
    omega)
  refine WP.exists_execWithin ?_
  unfold tileStep
  wram_call (exec_tileArguments x hp hx ht (rfl : x.mem (offsetBase L m N qs.length + t) = a)
      (rfl : x.mem (offsetBase L m N qs.length + t + 1) = b) habQ.1 habQ.2 hfit)
    with arg ⟨arp, arm, ari, -, arL, arA, arB, arq, arQ, aro, arf, arE⟩
  have hk := PrunedQuery.exec_kernel (L := L) (f := scratchBase L m N qs.length)
    (a0 := pa) (b0 := pb) (q0 := codeBase L m N qs.length + a)
    (o0 := groupedBase L m N qs.length + a) (Q := b - a) (E := E)
    (encodingL (bandArrayL (MaskTable.layout hm) X β))
    (encodingR (bandArrayR (MaskTable.layout hm) Y γ)) queries (arg.comap bank)
    arL arA arB arQ arq aro arf (arE.trans hE)
    (by intro i; simpa only [Data.comap_mem, arm, Nat.add_assoc] using hinput i)
    (fun τ => arm ▸ he.read_left hβ τ) (fun τ => arm ▸ he.read_right hγ τ)
    (by omega) (by omega) (by omega) (by omega)
    (by simpa only [Data.comap_mem, arm, stampBase] using hmarks)
    habsL habsR hw (magnitude_admissions hw hmag).2.1 hkernel
  wram_call hk canonical with k ⟨kv, kf, -, kel, keu, km⟩
  rw [hset] at kv ⊢
  have hhigh (i : Fin 160) (hi : 96 ≤ i.val) : (k.extend bank arg).regs i = arg.regs i :=
    Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => by
      have hv : j.val = i.val := congrArg Fin.val hj
      omega
  have kp : Parameters L m N qs.length (k.extend bank arg) := by regs_frame
  have ki : (k.extend bank arg).regs Reg.index = t := by regs_frame
  wram_exec [kp.one, ki, hnext]
  have frame (p : ℕ) (ho : ¬(groupedBase L m N qs.length + a ≤ p ∧
        p < groupedBase L m N qs.length + b))
      (hf : ¬(scratchBase L m N qs.length ≤ p ∧ p < memoryEnd L m N qs.length)) :
      k.mem p = x.mem p := by
    rw [kf p (by omega) (by simpa only [memoryEnd, stampBase] using hf), arm]
  refine ⟨?_, by regs_frame, by wram_simp, by wram_simp; exact kel, by wram_simp; exact keu,
    ?_, ?_, ?_, ?_, frame⟩
  · dsimp only [β, γ, B, a, b]
    omega
  · exact hg.reframe (fun p hp hbefore => frame p (by omega) (by omega))
  · exact he.reframe (fun p hp => frame p (by omega) (by omega))
  · intro j hj
    wram_simp
    simpa only [stampBase] using km j hj
  · intro i hkey
    obtain ⟨j, hap, hquery, hrow, hcol⟩ := hmember i hkey
    have hr := kv j
    rwa [Nat.add_assoc, hap, hquery, show β = _ from hrow.symm, show γ = _ from hcol.symm,
      thin_product_spec (MaskTable.layout hm) X Y qs.toFinset (qs.get i).1 (qs.get i).2
        (List.mem_toFinset.mpr (List.get_mem _ _))] at hr

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.QueriedProduct
