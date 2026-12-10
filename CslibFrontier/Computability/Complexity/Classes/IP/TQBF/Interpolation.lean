/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.Words
public import CslibFrontier.Computability.PolyTime.FieldOps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Foundations.Data.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.List.GetD

/-!
# Interpolation modulo a prime for the machine verifier

At an operator node the verifier of `Cslib.Complexity.QBFProtocol.verifyAt` wants the first
`D + 1` coefficients of a restriction polynomial, while a circuit gives only its values at
`0, …, D`. This file recovers the coefficients from the values by specializing the shared
coefficient-list Lagrange interpolator `Cslib.FieldOps.interp` to `Cslib.FieldOps.zmodOps p`,
giving residues below `p` as in `Words.lean`, polynomial-time in `p`, `D` and the values in unary.

## Main definitions

* `Cslib.Complexity.QBFProtocol.interpMod`: the coefficients, lowest degree first, of the
  polynomial of degree at most `D` taking the value `vals[i]` at `i` for `i ≤ D`.

## Main results

* `Cslib.Complexity.QBFProtocol.length_interpMod`,
  `Cslib.Complexity.QBFProtocol.lt_of_mem_interpMod`: the shape of the result.
* `Cslib.Complexity.QBFProtocol.evalCoeffList_interpMod`: the interpolation property.
* `Cslib.Complexity.QBFProtocol.map_natCast_interpMod`: interpolating the values of a polynomial
  of degree at most `D < p` returns its coefficients.
* `Cslib.Complexity.QBFProtocol.computableInPolyTime_interpMod`: `interpMod` is polynomial-time.

## References

* [A. Shen, *IP = SPACE: simplified proof*][Shen1992]
-/

@[expose] public section

namespace Cslib.Complexity.QBFProtocol

open Polynomial Turing.MultiTapeTM

/-- The coefficients, lowest degree first, of the polynomial of degree at most `D` over `ZMod p`
taking the value `vals[i]` at `i` for `i = 0, …, D`, as residues below `p`. Missing values read
as `0`. The modulus `0` is read as `1`, as in `hornerMod`, so that the entries stay small. -/
def interpMod (p D : ℕ) (vals : List ℕ) : List ℕ :=
  (FieldOps.zmodOps p).interp (List.range (D + 1)) vals

/-- The interpolated list has `D + 1` coefficients. -/
theorem length_interpMod (p D : ℕ) (vals : List ℕ) : (interpMod p D vals).length = D + 1 := by
  rw [interpMod, FieldOps.length_interp, List.length_range]

/-- The coefficients are residues below `p`. -/
theorem lt_of_mem_interpMod {p D : ℕ} (hp : 0 < p) {vals : List ℕ} {a : ℕ}
    (h : a ∈ interpMod p D vals) : a < p :=
  (FieldOps.zmodOps p).mem_interp_closed (P := (· < p))
    (fun x y => by simpa [FieldOps.zmodOps, Nat.sub_add_cancel hp] using Nat.mod_lt (x + y) hp)
    (List.range (D + 1)) vals h

section Prime

variable {p : ℕ} [Fact p.Prime]

/-- **Interpolation property**: the polynomial with coefficients `interpMod p D vals` takes the
value `vals[i]` at each node `i ≤ D`, over `ZMod p`. -/
theorem evalCoeffList_interpMod {D : ℕ} (hD : D < p) (vals : List ℕ) {i : ℕ} (hi : i ≤ D) :
    evalCoeffList (i : ZMod p) ((interpMod p D vals).map Nat.cast) =
      (vals.getD i 0 : ZMod p) := by
  have hinj : Pairwise fun a b : Fin (List.range (D + 1)).length =>
      (((List.range (D + 1)).getD a 0 : ℕ) : ZMod p) ≠
        (((List.range (D + 1)).getD b 0 : ℕ) : ZMod p) := fun a b hab heq => by
    have ha : a.val < D + 1 := by simpa using a.isLt
    have hb : b.val < D + 1 := by simpa using b.isLt
    rw [List.getD_eq_getElem _ _ a.isLt, List.getElem_range,
      List.getD_eq_getElem _ _ b.isLt, List.getElem_range] at heq
    exact hab <| Fin.ext <| (FieldOps.zmodOps_lawful (p := p)).node_injOn
      (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
      (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) heq
  have hi' : i < (List.range (D + 1)).length := by simp; omega
  have heval := (FieldOps.zmodOps_lawful (p := p)).eval_ofCoeffList_interp
    (y := vals) hinj hi'
  rw [eval_ofCoeffList] at heval
  simpa only [interpMod, FieldOps.zmodOps, List.getD_eq_getElem _ _ hi', List.getElem_range]
    using heval

/-- **Exactness**: interpolating the values at `0, …, D` of a polynomial over `ZMod p` of degree
at most `D < p` returns its first `D + 1` coefficients. -/
theorem map_natCast_interpMod {D : ℕ} (hD : D < p) {f : Polynomial (ZMod p)}
    (hf : f.natDegree ≤ D) :
    (interpMod p D ((List.range (D + 1)).map fun i : ℕ => (f.eval (i : ZMod p)).val)).map
        (Nat.cast : ℕ → ZMod p) = coeffsBelow f (D + 1) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set vals : List ℕ := (List.range (D + 1)).map fun i : ℕ => (f.eval (i : ZMod p)).val with hvals
  set L := (interpMod p D vals).map (Nat.cast : ℕ → ZMod p) with hL
  have hlen : L.length = D + 1 := by rw [hL, List.length_map, length_interpMod]
  have hval (i : ℕ) (hi : i ≤ D) : vals.getD i 0 = (f.eval (i : ZMod p)).val := by
    rw [hvals, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  have hg : (ofCoeffList L).natDegree ≤ D := by
    have := natDegree_ofCoeffList_le L
    omega
  have hfg : f = ofCoeffList L := by
    refine eq_of_natDegree_lt_card_of_eval_eq f (ofCoeffList L)
      (f := fun i : Fin (D + 1) => ((i : ℕ) : ZMod p)) ?_ ?_ ?_
    · intro a b hab
      exact Fin.ext <| (FieldOps.zmodOps_lawful (p := p)).node_injOn
        (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
        (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) hab
    · intro i
      rw [eval_ofCoeffList, hL, evalCoeffList_interpMod hD vals (by omega), hval i (by omega),
        ZMod.natCast_zmod_val]
    · rw [Fintype.card_fin]
      omega
  refine List.ext_getElem (by rw [hlen, length_coeffsBelow]) fun i h1 h2 => ?_
  simp only [Polynomial.coeffsBelow, List.getElem_map, List.getElem_range]
  rw [hfg, coeff_ofCoeffList, List.getD_eq_getElem _ _ h1]

end Prime

/-- **Interpolation modulo `p` is polynomial-time** in `p`, `D` and the values, all in unary, with
output the coefficient list in unary. -/
theorem computableInPolyTime_interpMod {γ : Type} {encIn : γ ↪ List Bool}
    {p D : γ → ℕ} {vals : γ → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hD : ComputableInPolyTime D encIn encUnary)
    (hvals : ComputableInPolyTime vals encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => interpMod (p x) (D x) (vals x)) encIn
      (encList encUnary) :=
  FieldOps.zmodOps_isPolyTime.interp hp (by fun_prop) hvals

end Cslib.Complexity.QBFProtocol
