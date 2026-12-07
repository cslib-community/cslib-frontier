/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.TreeEval.CatalyticRegisterStep

/-!
# Tests for Cook–Mertz catalytic register reuse and `(D + 1)`-point interpolation compression

1. **Non-subgroup `(D + 1)`-point compression witness (`m = 3` vs. `|Kˣ| = 12` over `ZMod 13`)**:
   Evaluates an asymmetric height-`2` `2`-ary tree (`d = 2, b = 1, D = 2`) using only the `3`
   distinct unit nodes `{1, 2, 5} ⊂ (ZMod 13)ˣ` (`313` steps of `signStep` vs. `4,705` steps over
   all `12` units of `ZMod 13`), starting from a nonzero catalytic register bank across all `3`
   registers and verifying exact root readout plus full-bank restoration (`catalyticReadCoord_eq`
   and `runSignSteps_root_eq`).
2. **Mersenne-prime-unit binary-field witness (`GaloisField 2 3`, `|Kˣ| = 7` prime, `m = 5`)**:
   Exercises `galoisFieldBitsEquiv`, `galoisFieldUnitNodes`, and `runBinaryCatalyticCoord_eq` on a
   height-`2` `2`-bit tree (`d = 2, b = 2, r = 2, D = 4, m = 5 ≤ 7`) over `GF(2^3)` (whose unit
   group of prime order `7` has no proper nontrivial subgroups) from an arbitrary nonzero `18`-bit
   binary catalytic tape `τ₀`, verifying exact coordinate readout and bit-for-bit restoration of
   `τ₀`.
3. **Multiplicative subgroup witness (`{1, 2, 4} ≤ (ZMod 7)ˣ` of order `3 < 6`)**:
   Exercises `card_subgroup_units_ne_zero` and `sum_subgroup_eval_mul_add` on a degree-`2`
   bivariate polynomial with nonzero mask.
4. **Coupled clean-vs-catalytic witness (`d = 2, s = 2, H = 2, r = 20, m = 41, k = 6`)**:
   Exercises `cleanSignSpaceBound_lt_catalyticBankBits`, `runBinaryCatalyticCoord_eq`, and
   `length_encCleanSignState_runSign_le` jointly over `GaloisField 2 6` (`2 * 20 * (2 - 1) < 41`,
   `41 ≤ 2 ^ 6 - 1`, `cleanSignSpaceBound 2 41 6 2 = 234 < 360 = (2 + 1) * 20 * 6`).
-/

set_option linter.privateModule false

open Cslib.TreeEval Cslib.TreeEval.Ary.Packed

namespace Cslib.TreeEval.CatalyticRegisterStepTests

/-! ### 1. Non-subgroup `3`-node compression over `ZMod 13` (`313` vs. `4,705` steps) -/

instance : Fact (Nat.Prime 3) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩
instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- Three non-subgroup unit nodes `![1, 2, 5]` inside `(ZMod 13)ˣ` (`|Kˣ| = 12`). -/
private def nodes13 : Fin 3 ↪ (ZMod 13)ˣ where
  toFun
    | 0 => Units.mk0 1 (by decide)
    | 1 => Units.mk0 2 (by decide)
    | 2 => Units.mk0 5 (by decide)
  inj' a b h := by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

/-- Asymmetric `1`-bit gates (`AND`, `XOR`, `¬x₀ ∧ x₁`) so transposed child conventions fail. -/
private def asymGate : Ary.Gate 2 1 := fun v i => (!v 0 i) && v 1 i
private def xorGate : Ary.Gate 2 1 := fun v i => v 0 i ^^ v 1 i
private def andGate : Ary.Gate 2 1 := fun v i => v 0 i && v 1 i

/-- Height-`2` asymmetric binary tree:
left subtree `andGate(false, true) = false`, right subtree `xorGate(false, true) = true`, so
`asymGate(false, true) = true` (whereas swapped children give `asymGate(true, false) = false`). -/
private def sampleTree1 : Ary.Tree 2 1 2 :=
  .node asymGate
    ![.node andGate ![.leaf ![false], .leaf ![true]],
      .node xorGate ![.leaf ![false], .leaf ![true]]]

example : sampleTree1.eval = ![true] := by decide

/-- Nonzero arbitrary initial catalytic register bank in all three registers over `ZMod 13`. -/
private def dirtyBank13 : Ary.State (ZMod 13) 2 1
  | 0 => ![7]
  | 1 => ![11]
  | 2 => ![4]

/-- Exact step count comparison on height `2`, fan-in `2`: `3` nodes use `313` steps vs. `4,705`
steps over all `12` units of `ZMod 13`. -/
example : compressedSteps 2 3 2 = 313 ∧ compressedSteps 2 12 2 = 4705 := by decide

/-- Clocked `signStep` + full-bank two-pass `catalyticReadCoord` over `ZMod 13` with only `3`
non-subgroup nodes restores `dirtyBank13` across all `3` registers (including target `0`) and adds
`1` (`embed ![true] 0`) to a nonzero clean accumulator `9`. -/
example :
    let E1 := fun (f : Ary.Gate 2 1) (x : Fin 2 → Fin 1 → ZMod 13) (i : Fin 1) =>
      MvPolynomial.eval (fun q : Fin 2 × Fin 1 => x q.fst q.snd) (Ary.gatePoly f i)
    (signStep (by decide) (by decide) nodes13 TreeEval.embed E1 sampleTree1.nodeAt)^[313]
        ⟨dirtyBank13, [], .call false 0⟩ =
      ⟨Function.update dirtyBank13 0 ![8], [], .ret⟩ ∧
    catalyticReadCoord nodes13 TreeEval.embed E1 sampleTree1 0 0 ⟨dirtyBank13, 9⟩ =
      ⟨dirtyBank13, 10⟩ := by
  intro E1
  have hrun := runSignSteps_root_eq (K := ZMod 13) (d := 2) (b := 1) (r := 1) (m := 3) (H := 2)
    (by decide) (by decide) nodes13 TreeEval.embed E1 sampleTree1 dirtyBank13 false 0
  have hproc := compressedProc_embed_eq (K := ZMod 13) (d := 2) (b := 1) (m := 3)
    nodes13 (by decide) sampleTree1 1 0 dirtyBank13
  have hstep : compressedSteps 2 3 2 = 313 := by decide
  rw [hstep, signCoeff_false, hproc] at hrun
  have hcat := catalyticReadCoord_eq nodes13 TreeEval.embed E1 (fun f v τ i => by
    dsimp only [E1]
    have hdeg : (Ary.gatePoly (K := ZMod 13) f i).totalDegree < 3 :=
      (Cslib.BitString.totalDegree_multilinearExtension_le _).trans_lt (by decide)
    simpa only [Ary.gatePoly, Cslib.BitString.eval_multilinearExtension, TreeEval.embed] using
      sum_lagrangeZeroWeight_eval_mul_add nodes13 hdeg
        (fun q : Fin 2 × Fin 1 => τ q.fst q.snd)
        (fun q : Fin 2 × Fin 1 => Cslib.BitString.bitVal (ZMod 13) (v q.fst q.snd)))
    sampleTree1 0 0 ⟨dirtyBank13, 9⟩
  have heval : sampleTree1.eval = ![true] := by decide
  refine ⟨?_, ?_⟩
  · rw [hrun, heval]
    have hvec : dirtyBank13 0 + (1 : ZMod 13) • TreeEval.embed ![true] = ![8] := by
      funext i
      fin_cases i
      change (7 : ZMod 13) + 1 * 1 = 8
      norm_num
    rw [hvec]
  · rw [hcat, heval]
    congr 1

/-! ### 2. Mersenne-prime-unit binary-field witness over `GaloisField 2 3` (`|Kˣ| = 7`, `m = 5`) -/

/-- `2`-bit asymmetric gate (`(¬x₀[0] ∧ x₁[1], x₀[1] ^^ x₁[0])`). -/
private def gate2Bit : Ary.Gate 2 2 := fun v i =>
  if i.val = 0 then (!v 0 0) && v 1 1 else v 0 1 ^^ v 1 0

private def sampleTree2 : Ary.Tree 2 2 2 :=
  .node gate2Bit
    ![.node gate2Bit ![.leaf ![true, true], .leaf ![true, true]],
      .node gate2Bit ![.leaf ![true, false], .leaf ![true, true]]]

example : sampleTree2.eval = ![true, false] := by decide

/-- Embedding `Bool ↪ GaloisField 2 k` sending `false ↦ 0`, `true ↦ 1`. -/
private noncomputable def boolEmbGF (k : ℕ) : Bool ↪ GaloisField 2 k where
  toFun b := if b then 1 else 0
  inj' a b h := by
    cases a <;> cases b <;> simp only [↓reduceIte] at h ⊢
    · exact absurd h zero_ne_one
    · exact absurd h one_ne_zero

/-- Nonzero `18`-bit (`(2 + 1) * 2 * 3 = 18`) binary catalytic tape `τ₀`. -/
private def sampleCatTape18 : Fin ((2 + 1) * 2 * 3) → Bool :=
  fun j => decide (j.val % 2 = 0 ∨ j.val = 5)

/-- Over `GaloisField 2 3` (`2^3 = 8` elements, unit group of prime order `7`), running
`runBinaryCatalyticCoord` with only `m = 5` unit nodes (`D = 2 * 2 * 1 = 4 < 5`) from nonzero
`18`-bit binary catalytic tape `sampleCatTape18` restores `sampleCatTape18` bit-for-bit and outputs
the exact encoded coordinates of `sampleTree2.eval = ![true, false]`. -/
example (coord : Fin 2) :
    let bitEq := galoisFieldBitsEquiv 3 (by decide)
    let nodes := galoisFieldUnitNodes (k := 3) (m := 5) (by decide) (by decide)
    runBinaryCatalyticCoord (hd := by decide) (hm := by decide) bitEq nodes (boolEmbGF 3)
        id id sampleTree2 1 coord ⟨sampleCatTape18, bitEq 0⟩ =
      ⟨sampleCatTape18, bitEq (boolEmbGF 3 (sampleTree2.eval coord))⟩ := by
  intro bitEq nodes
  rw [runBinaryCatalyticCoord_eq (hd := by decide) (hm := by decide) bitEq nodes (boolEmbGF 3)
    id id (fun _ => rfl) (by decide) sampleTree2 1 coord ⟨sampleCatTape18, bitEq 0⟩]
  simp only [Equiv.symm_apply_apply, zero_add, id_eq]

/-! ### 3. Finite multiplicative subgroup witness (`{1, 2, 4} ≤ (ZMod 7)ˣ` of order `3`) -/

/-- Order-`3` subgroup `{1, 2, 4}` of `(ZMod 7)ˣ` (`|Kˣ| = 6`), realized as `zpowers 2`. -/
private abbrev sub3Mod7 : Subgroup (ZMod 7)ˣ :=
  Subgroup.zpowers (Units.mk0 (2 : ZMod 7) (by decide))

/-- Uniform unmasking over `sub3Mod7` recovers the unmasked value of `X₀ * X₁ + 3 * X₀ + 5` (total
degree `2 < 3 = Fintype.card sub3Mod7`) for arbitrary nonzero masks `τ`. -/
example (τ x : Fin 2 → ZMod 7) :
    let p : MvPolynomial (Fin 2) (ZMod 7) :=
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 3 * MvPolynomial.X 0 + MvPolynomial.C 5
    (Fintype.card sub3Mod7 : ZMod 7)⁻¹ *
      ∑ g : sub3Mod7, MvPolynomial.eval (fun i => ((g.val : (ZMod 7)ˣ) : ZMod 7) * τ i + x i) p =
      x 0 * x 1 + 3 * x 0 + 5 := by
  intro p
  have hcard : Fintype.card sub3Mod7 = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers]
    exact orderOf_eq_prime (p := 3) (by decide) (by decide)
  have hpdeg : p.totalDegree < Fintype.card sub3Mod7 := by
    rw [hcard]
    dsimp only [p]
    refine (MvPolynomial.totalDegree_add _ _).trans_lt (max_lt ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans_lt (max_lt ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans_lt ?_
        simp only [MvPolynomial.totalDegree_X]
        decide
      · refine (MvPolynomial.totalDegree_mul _ _).trans_lt ?_
        simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
        decide
    · simp only [MvPolynomial.totalDegree_C]
      decide
  rw [sum_subgroup_eval_mul_add sub3Mod7 hpdeg τ x]
  simp only [p, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]

/-! ### 4. Coupled clean-vs-catalytic space compression witness -/

/-- Realizable coupled witness at `d = 2, s = 2, H = 2, r = 20, m = 41, k = 6`
(`m = d * r * (s - 1) + 1 = 41`, `k = Nat.clog 2 (m + 1) = 6`), simultaneously satisfying packed
unmasking (`d * r * (s - 1) < m`), binary-field unit capacity (`m ≤ 2 ^ k - 1`), and strict
clean-vs-catalytic bit compression (`cleanSignSpaceBound 2 41 6 2 = 234 < 360 = (2 + 1) * 20 * 6`)
via `cleanSignSpaceBound_lt_catalyticBankBits`. -/
example :
    2 * 20 * (2 - 1) < 41 ∧ 41 ≤ 2 ^ 6 - 1 ∧
      cleanSignSpaceBound 2 41 6 2 = 234 ∧
      cleanSignSpaceBound 2 41 6 2 < (2 + 1) * 20 * 6 := by
  have h := cleanSignSpaceBound_lt_catalyticBankBits (d := 2) (s := 2) (r := 20) (H := 2)
    (by decide) (by decide) (by decide)
  have hk : Nat.clog 2 (2 * 20 * (2 - 1) + 1 + 1) = 6 := by decide
  dsimp only at h
  rw [hk] at h
  exact ⟨h.2.1, h.2.2.1, by decide, h.2.2.2⟩

/-- Joint end-to-end witness over `GaloisField 2 6` (`d = 2, b = 20, r = 20, m = 41, k = 6, H = 2`):
on every height-`2` `20`-bit tree `T` and arbitrary `360`-bit catalytic tape `τ`,
`runBinaryCatalyticCoord` restores `τ` bit-for-bit and reads `T.eval coord`, while at every clock
`n` the `MultiTapeTM`-encoded clean state uses strictly fewer bits (`≤ 234`) than the `360`-bit
catalytic bank. -/
example (T : Ary.Tree 2 20 2) (coord : Fin 20) (τ : Fin ((2 + 1) * 20 * 6) → Bool)
    (acc : Fin 6 → Bool) (neg : Bool) (t : Fin 3) (n : ℕ) :
    let bitEq := galoisFieldBitsEquiv 6 (by decide)
    let nodes := galoisFieldUnitNodes (k := 6) (m := 41) (by decide) (by decide)
    let e := fun (v : Fin 20 → Bool) i => boolEmbGF 6 (v i)
    let E := Ary.Packed.gateExtension (boolEmbGF 6) id id
    let S₀ := (bankBitsEquiv bitEq).symm τ
    let q := (signStep (by decide) (by decide) nodes e E T.nodeAt)^[n] ⟨S₀, [], .call neg t⟩
    runBinaryCatalyticCoord (hd := by decide) (hm := by decide) bitEq nodes (boolEmbGF 6)
        id id T t coord ⟨τ, bitEq 0⟩ =
      ⟨τ, bitEq (boolEmbGF 6 (T.eval coord))⟩ ∧
    (encCleanSignState (⟨q.stack, q.mode, acc⟩ : CleanSignState 2 41 6)).length <
      (2 + 1) * 20 * 6 := by
  intro bitEq nodes e E S₀ q
  refine ⟨?_, ?_⟩
  · rw [runBinaryCatalyticCoord_eq (hd := by decide) (hm := by decide) bitEq nodes (boolEmbGF 6)
      id id (fun _ => rfl) (by decide) T t coord ⟨τ, bitEq 0⟩]
    simp only [Equiv.symm_apply_apply, zero_add, id_eq]
  · have hlen := length_encCleanSignState_runSign_le (hd := by decide) (hm := by decide)
      nodes e E T S₀ neg t acc n
    have hlt := (cleanSignSpaceBound_lt_catalyticBankBits (d := 2) (s := 2) (r := 20) (H := 2)
      (by decide) (by decide) (by decide)).2.2.2
    have hk : Nat.clog 2 (2 * 20 * (2 - 1) + 1 + 1) = 6 := by decide
    dsimp only at hlen hlt
    rw [hk] at hlt
    exact hlen.trans_lt hlt

end Cslib.TreeEval.CatalyticRegisterStepTests
