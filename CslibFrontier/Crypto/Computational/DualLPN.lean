/-
Copyright (c) 2026 D-Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: D-Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Probability.BitString
import CslibFrontier.Tactic.RealizePPT

/-!
# Dual LPN with regular noise

The dual LPN (syndrome decoding) assumption of [BoyleCouteauGilboaIshaiKohlScholl2019],
Definition 7, for a public binary code given by its columns, with the *regular* noise of weight `t`
that the same paper names as the flavor its silent OT uses (Remark 9). The error vector has
`t` blocks of `2 ^ d` coordinates and exactly one `1` in each block, at a uniform offset. Its
syndrome `e · H` is the XOR of the `t` columns that the offsets select. The assumption states that
this syndrome is computationally indistinguishable from a uniform word.

A `RegularCode` gives, at each security parameter `n`, the number of blocks `blocks n`, the depth
`blockDepth n` (blocks have `2 ^ blockDepth n` positions, indexed by words of that length) and
the syndrome length `length n`, and its columns `column n j x`: the column of block `j` at offset
`x`, a word of length `length n`.

## Main definitions

* `Cslib.Crypto.RegularCode`: a public binary code for regular noise, given by its columns.
* `Cslib.Crypto.RegularCode.syndrome`: the syndrome of the regular error with given offsets.
* `Cslib.Crypto.RegularCode.syndromeSample`: the syndrome of a uniform regular error.
* `Cslib.Crypto.RegularCode.DualLPN`: the dual LPN assumption with regular noise.
* `Cslib.Crypto.RegularCode.IsEfficient`: the code's dimensions and columns are computable in
  polynomial time.

## Relation to the source

Definition 7 of [BoyleCouteauGilboaIshaiKohlScholl2019] (§3.3, p. 16 of the full version) is
parametric in a noise distribution `D` and a code generator `C`. `RegularCode.DualLPN` is the
instance described below, with these differences.

* **Noise.** Definition 7 allows any noise family `D`. Here it is the regular noise of Remark 9 over
  `𝔽₂`: one uniform offset in each of `t` blocks of length `n₀ / t`, with `n₀ / t = 2 ^ d` a power
  of two. Theorem 24 of the same paper uses the uniform weight-`t` noise `HW_t` instead, which is
  a different instance.
* **Code.** Definition 7 samples the parity-check matrix `H` from the dual `C⊥` of a code
  generator and gives it to the distinguisher. Here the code is one fixed public family computed
  by `column`: the deterministic code generator. No rank condition is imposed. A code of
  deficient rank makes the assumption false (Remark 8), not vacuous.
* **Adversaries** are uniform strict PPT machines without advice.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019],
  CRYPTO 2019, §3.3 (Definition 7, Remarks 8 and 9, p. 16 of the full version).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-- A public binary code for regular noise, given by its columns. At security parameter `n` the
error vector has `blocks n` blocks of `2 ^ blockDepth n` positions each; `column n j x` is the
column of block `j` at the offset `x` (a word of length `blockDepth n`), a word of length
`length n`. -/
structure RegularCode where
  /-- The number `t` of blocks, the weight of the regular error. -/
  blocks : ℕ → ℕ
  /-- The depth `d` of a block: blocks have `2 ^ d` positions, indexed by words of length `d`. -/
  blockDepth : ℕ → ℕ
  /-- The length of the syndrome. -/
  length : ℕ → ℕ
  /-- `column n j x` is the column of block `j` at offset `x`, a word of length `length n`. -/
  column : ℕ → ℕ → List Bool → List Bool

namespace RegularCode

variable (C : RegularCode)

/-- The syndrome of the regular error whose `j`-th block has its `1` at offset `offsets[j]`: the
XOR, at width `length n`, of the columns that the offsets select. -/
@[expose] def syndrome (n : ℕ) (offsets : List (List Bool)) : List Bool :=
  BitString.listXor (C.length n) (offsets.zipIdx.map fun p => C.column n p.2 p.1)

/-- The syndrome of a uniform regular error: draw a uniform offset in each block. -/
@[expose] noncomputable def syndromeSample (n : ℕ) : ProbComp (List Bool) := do
  let offsets ← OracleComp.replicate (C.blocks n) (BitString.sampleList (C.blockDepth n))
  return C.syndrome n offsets

/-- **Dual LPN with regular noise** for the code `C` ([BoyleCouteauGilboaIshaiKohlScholl2019],
Definition 7 with the regular noise of Remark 9): the syndrome of a uniform regular error is
computationally indistinguishable from a uniform word of the syndrome length, for uniform strict
PPT distinguishers. The code is a fixed public family, the deterministic case of the source's code
generator; see the module documentation for the comparison with the source. -/
@[expose] def DualLPN : Prop :=
  ComputationallyIndistinguishable (fun n => ProbComp.eval (C.syndromeSample n))
    (fun n => BitString.uniformList (C.length n))

/-- The code's dimensions and columns are computable in deterministic polynomial time, so that a
reduction can compute syndromes. -/
structure IsEfficient : Prop where
  /-- The number of blocks. -/
  blocks : ComputableInPolyTime C.blocks encUnary encUnary
  /-- The depth of a block. -/
  blockDepth : ComputableInPolyTime C.blockDepth encUnary encUnary
  /-- The syndrome length. -/
  length : ComputableInPolyTime C.length encUnary encUnary
  /-- The columns, from the parameter, the block index and the offset. -/
  column : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => C.column p.1 p.2.1 p.2.2)
    (encProd encUnary (encProd encUnary encBits)) encBits

/-- The syndrome of an indexed family of offsets equals the bit-list of the coordinatewise parity
of the selected columns. -/
theorem syndrome_ofFn {n t : ℕ} (offsets : Fin t → List Bool) :
    C.syndrome n (List.ofFn offsets) =
      List.ofFn fun m : Fin (C.length n) =>
        ∑ j : Fin t, (C.column n j (offsets j)).getD m false := by
  have hmap : (List.ofFn offsets).zipIdx.map (fun p => C.column n p.2 p.1) =
      List.ofFn fun j : Fin t => C.column n j (offsets j) := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp only [List.length_map, List.length_zipIdx, List.length_ofFn] at hi₁
    simp [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn]
  rw [syndrome, hmap, BitString.listXor_eq_ofFn_sum]
  congr 1
  funext m
  simp [BitString.ofList, Finset.sum_apply, List.getD_eq_getElem?_getD]

/-- For an efficient code, computing the syndrome from `(n, offsets)` takes polynomial time. -/
@[fun_prop]
theorem IsEfficient.syndrome {C : RegularCode} (hC : C.IsEfficient) :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => C.syndrome p.1 p.2)
      (encProd encUnary (encList encBits)) encBits := by
  have _ := hC.length
  have _ := hC.column
  realize_ppt [RegularCode.syndrome]

end RegularCode

end Cslib.Crypto
