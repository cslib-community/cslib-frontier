/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BlumComplexity.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.HaltsAt
import CslibFrontier.Computability.BlumComplexity.NativeFirstHalt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.VisitedSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas
import CslibFrontier.Computability.Machines.Turing.TM2.PartrecToTM2

/-!
# A native visited-space Blum measure

Use the same fixed binary interpreter as `exists_nativeFirstHaltMeasure`. On a halting run,
the space cost counts the distinct cells visited on each work tape through the first halt,
including the initial head cells. It does not charge the read-only input or append-only output.
A run need not halt even within a fixed space budget; divergence has no cost.

To decide whether a proposed cost is exact, simulate through the finite configuration-counting
bound for that cost, ignoring the append-only output when counting configurations. Check both
halting and the exact number of visited cells. A run that halts with that space cost must halt
by this bound, and further clock steps visit no new cells.

This is an original fixed-numbering construction motivated by [Blum, Example 1][Blum1967].
It measures the interpreter on an encoded program-input pair, not the individually numbered
machine in the source example. It does not assert an overhead bound or a source-model transfer.

## Main results

* `Cslib.BlumComplexity.exists_nativeVisitedSpaceMeasure`: the first-halt time and visited-space
  Blum measures of the same native binary interpreter of `Nat.Partrec.Code`.

## References

* [M. Blum, *A Machine-Independent Theory of the Complexity of Recursive Functions*][Blum1967]
-/

public section

namespace Cslib.BlumComplexity

open Encodable Nat.Partrec Turing Turing.MultiTapeTM

private theorem computablePred_haltsAt_space {k : ℕ} {State : Type} [Finite State]
    (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State) :
    ComputablePred fun ((x, s) : List Bool × ℕ) =>
      ∃ t, tm.HaltsAt (tm.initCfg x) t ∧
        (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg x) t).space = s := by
  let _ : Fintype State := Fintype.ofFinite State
  let d := Universal.desc eS Universal.eBit tm
  let cutoff (x : List Bool) (s : ℕ) := (x.length + 2) * storageBound Bool State k s
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have htwice := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.id (α := ℕ))
  have hbound : Primrec (storageBound Bool State k) :=
    Primrec.nat_mul.comp (Primrec.const (Fintype.card State + 1)) (Primrec.nat_mul.comp
      (hpow.comp (Primrec.succ.comp htwice) (Primrec.const k))
      (hpow.comp (Primrec.const (Fintype.card Bool + 1))
        (Primrec.nat_add.comp htwice (Primrec.const k))))
  have hcutoff : Primrec₂ cutoff :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.const 2)) (hbound.comp Primrec.snd)
  have hinput : Primrec fun (p : List Bool × ℕ) => (d, p.1.map Universal.eBit, cutoff p.1 p.2) :=
    Primrec.pair (Primrec.const d) (Primrec.pair
      (Primrec.list_map Primrec.fst ((Primrec.dom_finite Universal.eBit).comp Primrec.snd).to₂)
      hcutoff)
  have hhalt : ComputablePred fun ((x, s) : List Bool × ℕ) =>
      (Universal.simulate d (x.map Universal.eBit) (cutoff x s)).2 :=
    ComputablePred.computable_iff.2 ⟨_, (Primrec.snd.comp
      (Universal.primrec_simulate.comp hinput)).to_comp, rfl⟩
  have hspace : ComputablePred fun ((x, s) : List Bool × ℕ) =>
      Universal.simSpace d (x.map Universal.eBit) (cutoff x s) = s :=
    ComputablePred.eq (Universal.primrec_simSpace.comp hinput).to_comp Computable.snd
  refine (ForMathlib.ComputablePred.and hhalt hspace).of_eq ?_
  rintro ⟨x, s⟩
  dsimp only [d]
  rw [Universal.simulate_desc, Universal.simSpace_desc, Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨hhalt, hspace⟩
    obtain ⟨t, hle, ht⟩ := exists_haltsAt hhalt
    exact ⟨t, ht, (space_eq_of_halt _ hle ht.halted).symm.trans hspace⟩
  · rintro ⟨t, ht, hspace⟩
    have hle : t ≤ cutoff x s := haltsAt_le_card
      (runsInSpace_of_halted ht.halted hspace.le) ht
    refine ⟨?_, (space_eq_of_halt _ hle ht.halted).trans hspace⟩
    rw [ht.runFrom_eq hle]
    exact ht.halted

/-- One finite-control binary interpreter computes `Code.eval` on the binary encoding of a
program-input pair. Its first halting step and its own distinct visited work-tape cells through
that step give two Blum measures on the same numbering. Both costs are undefined on divergence. -/
theorem exists_nativeVisitedSpaceMeasure :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State)
      (Φtime Φspace : BlumMeasure),
      ∀ (c : Code) (n : ℕ),
        let word := encNat (encode (c, n))
        (∀ w, tm.Computes word w ↔ w ∈ (c.eval n).map encNat) ∧
          (∀ t, t ∈ Φtime.cost c n ↔ tm.HaltsAt (tm.initCfg word) t) ∧
          (∀ s, s ∈ Φspace.cost c n ↔
            ∃ t, tm.HaltsAt (tm.initCfg word) t ∧
              (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg word) t).space = s) := by
  obtain ⟨k, State, hState, tm, Φtime, h⟩ := exists_nativeFirstHaltMeasure
  let _ : Finite State := hState
  let _ : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let word (c : Code) (n : ℕ) := encNat (encode (c, n))
  let cost (c : Code) (n : ℕ) := (Φtime.cost c n).map fun t =>
    Universal.simSpace (Universal.desc eS Universal.eBit tm)
      ((word c n).map Universal.eBit) t
  have hmem (c : Code) (n s : ℕ) :
      s ∈ cost c n ↔ ∃ t, tm.HaltsAt (tm.initCfg (word c n)) t ∧
        (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg (word c n)) t).space = s := by
    simp only [cost, Part.mem_map_iff, Universal.simSpace_desc, (h c n).2.1, word]
  have hword : Computable fun p : (Code × ℕ) × ℕ => word p.1.1 p.1.2 :=
    ((PartrecToTM2.primrec_bits.comp Primrec.encode).to_comp.comp Computable.fst).of_eq
      fun p => (encNat_apply (encode p.1)).symm
  let Φspace : BlumMeasure :=
    { cost := cost
      dom_cost_iff := fun c n => by
        simpa only [cost, Part.map_Dom] using Φtime.dom_cost_iff c n
      computablePred_mem_cost :=
        ((computablePred_haltsAt_space eS tm).comp (hword.pair Computable.snd)).of_eq
          fun p => (hmem p.1.1 p.1.2 p.2).symm }
  exact ⟨k, State, hState, tm, Φtime, Φspace,
    fun c n => ⟨(h c n).1, (h c n).2.1, hmem c n⟩⟩

end Cslib.BlumComplexity
