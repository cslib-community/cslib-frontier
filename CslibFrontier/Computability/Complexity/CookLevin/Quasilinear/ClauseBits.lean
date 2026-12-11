/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Succinct
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.PolyTime

/-!
# Bit-level clause encoding and decoding for succinct 3-CNF circuits

This module bridges the integer-indexed 3-CNF clauses produced by a
`Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction` with circuit decoders emitting
three consecutive `(r + 1)`-bit literal blocks (`SuccinctVerifier.addressWire` and
`SuccinctVerifier.signWire`), independent of the circuit gate basis.

It serves both the `AC⁰[m]` decoder bridge in
`CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ENPNotACC0` and the De Morgan
circuit-output Williams Fact 3.1 reduction in
`CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.CircuitFact31`.

## Main definitions

* `Cslib.Complexity.CookLevin.Quasilinear.clauseOutputBits`: bit layout of a clause over `r`-bit
  variables (each literal encoded as its `r`-bit big-endian variable index followed by its sign).
* `Cslib.Complexity.CookLevin.Quasilinear.decodeClause`: decode any `3 * (r + 1)`-bit output
  vector into a three-literal clause over `BitString r` using the interleaved wire layout.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.computableInPolyTime_clauseOutputBits`,
  `Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction.clauseBitsWidth_polyTime`,
  `Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction.clauseOutputBits_polyTime`:
  polynomial-time computability of the clause bit layout.
* `Cslib.Complexity.CookLevin.Quasilinear.relabel_decodeClause`: a bit vector agreeing with
  `clauseOutputBits r c` decodes to `c` under binary variable numbering.
* `Cslib.Complexity.CookLevin.Quasilinear.forall_eval_decodeClause_iff`,
  `Cslib.Complexity.CookLevin.Quasilinear.satisfiable_toCNF_iff_formula`: evaluation and
  equisatisfiability correspondence between a circuit decoder and `PolySuccinctReduction.formula`.
-/

public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
  Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL

/-- The bits of a clause for variables of `r` bits: for each literal, its variable in binary of
width `r`, most significant bit first, then its sign. -/
@[expose] def clauseOutputBits (r : ℕ) (c : Clause ℕ) : List Bool :=
  c.flatMap fun l => Cslib.BitString.binaryWord r l.1 ++ [l.2]

/-- Decode a `3 * (r + 1)`-bit output vector into a three-literal clause over `r`-bit variable
addresses using the interleaved `SuccinctVerifier.addressWire` / `SuccinctVerifier.signWire`
layout. -/
@[expose] def decodeClause (r : ℕ) (out : Fin (3 * (r + 1)) → Bool) : Clause (BitString r) :=
  List.ofFn fun j : Fin 3 =>
    (fun i => out (SuccinctVerifier.addressWire r j i), out (SuccinctVerifier.signWire r j))

/-- The bits of a clause are polynomial-time from the width in unary and the clause. -/
theorem computableInPolyTime_clauseOutputBits {α : Type} {enc : α ↪ List Bool}
    {r : α → ℕ} {c : α → Clause ℕ}
    (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime c enc (encList (encProd encNat encBool))) :
    ComputableInPolyTime (fun z => clauseOutputBits (r z) (c z)) enc encBits :=
  listToBits.comp <| flatMapWithInput hc <| by
    have := bitsToList.comp <| Cslib.Complexity.binaryWord_polyTime
      (w := fun q : α × (ℕ × Bool) => r q.1) (a := fun q => q.2.1)
      (input := encProd enc (encProd encNat encBool)) (by polytime) (by polytime)
    polytime

/-- The output bit width `3 * (R.variableBits x + 1)` of a succinct reduction's clause decoder
is polynomial-time in unary. -/
theorem PolySuccinctReduction.clauseBitsWidth_polyTime {H : Set (List Bool)}
    (R : PolySuccinctReduction H) :
    ComputableInPolyTime (fun x => 3 * (R.variableBits x + 1)) encBits encUnary := by
  have := R.variableBits_polyTime
  fun_prop

/-- The clause output bits of a succinct reduction are polynomial-time from the instance and the
clause address bit string. -/
theorem PolySuccinctReduction.clauseOutputBits_polyTime {H : Set (List Bool)}
    (R : PolySuccinctReduction H) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        clauseOutputBits (R.variableBits p.1) (R.clause (p.1, Cslib.BitString.binaryValue p.2)))
      (encProd encBits encBits) encBits :=
  computableInPolyTime_clauseOutputBits (by polytime) (by polytime)

/-- The bits at a position of block `j` of a clause over variables below `2 ^ r`. -/
theorem getD_clauseOutputBits {r : ℕ} {c : Clause ℕ} (hcr : ∀ l ∈ c, l.1 < 2 ^ r)
    {j i : ℕ} (hj : j < c.length) (hi : i ≤ r) :
    (clauseOutputBits r c).getD (j * (r + 1) + i) false =
      (Cslib.BitString.binaryWord r c[j].1 ++ [c[j].2]).getD i false := by
  simp only [clauseOutputBits, List.getD_eq_getElem?_getD]
  rw [List.getElem?_flatMap_mul_add c (fun l => Cslib.BitString.binaryWord r l.1 ++ [l.2]) (r + 1)
    (fun l hl => by simp [Cslib.BitString.length_binaryWord (hcr l hl)]) hj (by omega)]

/-- **A bit vector computing the bits of a clause decodes that clause**: if `out` agrees with the
bits of a three-literal clause `c` over variables below `2 ^ r`, then `decodeClause r out`
relabeled by binary variable numbering is `c`. -/
theorem relabel_decodeClause {r : ℕ} (out : Fin (3 * (r + 1)) → Bool)
    {c : Clause ℕ} (hc : c.length = 3) (hcr : ∀ l ∈ c, l.1 < 2 ^ r)
    (hout : ∀ w : Fin (3 * (r + 1)), out w = (clauseOutputBits r c).getD w false) :
    (decodeClause r out).relabel (fun v => Cslib.BitString.binaryValue (List.ofFn v)) = c := by
  refine List.ext_getElem (by simp [decodeClause, hc]) fun j h₁ h₂ => ?_
  have hj : j < 3 := by simpa [decodeClause] using h₁
  have hl := hcr _ (List.getElem_mem h₂)
  have hlen := Cslib.BitString.length_binaryWord hl
  simp only [Clause.relabel, List.getElem_map, decodeClause, List.getElem_ofFn, Prod.map]
  refine Prod.ext ?_ ?_
  · have hbits : (List.ofFn fun i : Fin r => out (SuccinctVerifier.addressWire r ⟨j, hj⟩ i)) =
        Cslib.BitString.binaryWord r c[j].1 := by
      refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
      rw [List.getElem_ofFn, hout, SuccinctVerifier.addressWire]
      dsimp only
      have hi_le : i ≤ r := by
        simp only [List.length_ofFn] at hi₁
        omega
      rw [getD_clauseOutputBits hcr h₂ hi_le]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < _),
        List.getElem?_eq_getElem hi₂]
    rw [hbits, Cslib.BitString.binaryValue_binaryWord]
  · simp only [id]
    rw [hout, SuccinctVerifier.signWire]
    dsimp only
    rw [getD_clauseOutputBits hcr h₂ le_rfl,
      List.getD_eq_getElem?_getD, List.getElem?_append_right hlen.le, hlen, Nat.sub_self]
    rfl

/-- **Evaluation correspondence for any clause decoder**: if `out b` computes the bit layout of
`R.clause (x, binaryValue b)` at every clause address `b`, then every decoded clause holds under
`τ` iff `R.formula x` holds under the induced integer-variable assignment. -/
theorem forall_eval_decodeClause_iff {H : Set (List Bool)}
    (R : PolySuccinctReduction H) {x : List Bool}
    (out : BitString (R.addressBits x) → Fin (3 * (R.variableBits x + 1)) → Bool)
    (hout : ∀ (b : BitString (R.addressBits x)) (w : Fin (3 * (R.variableBits x + 1))),
      out b w = (clauseOutputBits (R.variableBits x)
        (R.clause (x, Cslib.BitString.binaryValue (List.ofFn b)))).getD w false)
    (τ : BitString (R.variableBits x) → Bool) :
    (∀ b : BitString (R.addressBits x), (decodeClause (R.variableBits x) (out b)).eval τ = true) ↔
      (R.formula x).eval (fun v => τ (Cslib.BitString.ofList _
        (Cslib.BitString.binaryWord (R.variableBits x) v))) = true := by
  have hcl (b : BitString (R.addressBits x)) :
      (decodeClause (R.variableBits x) (out b)).eval τ =
        (R.clause (x, Cslib.BitString.binaryValue (List.ofFn b))).eval
          (fun v => τ (Cslib.BitString.ofList _
            (Cslib.BitString.binaryWord (R.variableBits x) v))) := by
    rw [← relabel_decodeClause (out b) (R.length_clause _ _) (R.clause_lt _ _) (hout b),
      Clause.eval_relabel]
    congr 1
    funext v
    have h := Cslib.BitString.binaryWord_binaryValue (List.ofFn v)
    rw [List.length_ofFn] at h
    simp only [Function.comp_apply, h, Cslib.BitString.ofList_ofFn]
  rw [PolySuccinctReduction.formula, CNF.eval_map_eq_true_iff]
  simp only [hcl, List.mem_range]
  refine ⟨fun h i hi => ?_, fun h b => h _ ?_⟩
  · have h' := h (Cslib.BitString.ofList _ (Cslib.BitString.binaryWord (R.addressBits x) i))
    rwa [Cslib.BitString.ofFn_ofList (Cslib.BitString.length_binaryWord hi),
      Cslib.BitString.binaryValue_binaryWord] at h'
  · simpa using Cslib.BitString.binaryValue_lt_two_pow (List.ofFn b)

/-- **Equisatisfiability for De Morgan clause decoders**: if `D` outputs the bit layout of
`R.clause` at every address, then `SuccinctVerifier.toCNF D` is equisatisfiable with
`R.formula x`. -/
theorem satisfiable_toCNF_iff_formula {H : Set (List Bool)}
    (R : PolySuccinctReduction H) {x : List Bool}
    {D : Circuit Boolean.signature (R.addressBits x) (3 * (R.variableBits x + 1))}
    (hD : ∀ (b : BitString (R.addressBits x)) (w : Fin (3 * (R.variableBits x + 1))),
      D.eval Boolean.interpretation b w =
        (clauseOutputBits (R.variableBits x)
          (R.clause (x, Cslib.BitString.binaryValue (List.ofFn b)))).getD w false) :
    (SuccinctVerifier.toCNF D).Satisfiable ↔ (R.formula x).Satisfiable := by
  have heval (τ : BitString (R.variableBits x) → Bool) :=
    (SuccinctVerifier.eval_toCNF_eq_true_iff D τ).trans
      (forall_eval_decodeClause_iff R (fun b => D.eval Boolean.interpretation b) hD τ)
  refine ⟨fun ⟨τ, hτ⟩ => ⟨_, (heval τ).1 hτ⟩, fun ⟨σ, hσ⟩ =>
    ⟨fun v => σ (Cslib.BitString.binaryValue (List.ofFn v)), (heval _).2 ?_⟩⟩
  rw [← hσ]
  refine CNF.eval_congr fun v hv => ?_
  obtain ⟨c, hc, s, hvs⟩ := CNF.mem_vars.1 hv
  rw [PolySuccinctReduction.formula, List.mem_map] at hc
  obtain ⟨i, -, rfl⟩ := hc
  have hlt := R.clause_lt x i _ hvs
  rw [Cslib.BitString.ofFn_ofList (Cslib.BitString.length_binaryWord hlt),
    Cslib.BitString.binaryValue_binaryWord]

end Cslib.Complexity.CookLevin.Quasilinear
