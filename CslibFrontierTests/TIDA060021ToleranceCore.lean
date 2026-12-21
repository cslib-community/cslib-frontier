/-
Copyright (c) 2026 Matthew Doty, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Languages.Electrical.NetlistCertificate
public import CslibFrontierTests.TIDA060021BoardCore

/-! # TIDA-060021 tolerance corners: shared box predicates and helpers

Shared component-tolerance box predicates (`Element.within`, `withinBox`, `bomTol`, `opTol`),
DC-gain helpers (`norm_hzGain_zero`, `dcCheck_of_resolventOk`, `dcGain_of_num_chi`), and
list-slice assembly (`list_all_of_take_drop`) used by `CslibFrontierTests.TIDA060021Tolerance`
and its split corner modules.
-/

namespace CslibFrontierTests.TIDA060021Tolerance

open Set Matrix Real Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text
open CslibFrontierTests.TIDA060021 CslibFrontierTests.TIDA060021Board

/-! ### Boxes of component values -/

/-- Whether `y` is within the factors `[lo, hi]` of `x` as the same passive element (a resistor, a
capacitor or an inductor): `lo · x ≤ y ≤ hi · x`. -/
@[expose] public def Element.within (lo hi : ℚ) : Element → Element → Bool
  | .resistor x, .resistor y | .capacitor x, .capacitor y | .inductor x, .inductor y =>
    decide (lo * x ≤ y) && decide (y ≤ hi * x)
  | _, _ => false

/-- **Membership in a box of component values.** The netlist `c` is the nominal netlist `nom`
with the same nodes, inputs, branch names, terminals and elements, except that the value of each
branch named in `tol` with factors `[lo, hi]` is within `[lo, hi]` times its nominal value. The
node names and the probes are not compared: the corners probe `voB`, while `boardParsed` and
`idealParsed` probe `out`. -/
@[expose] public def withinBox (tol : List (List Char × ℚ × ℚ)) (nom c : ParsedNetlist) : Bool :=
  decide (c.netlist.nodes = nom.netlist.nodes) && decide (c.netlist.inputs = nom.netlist.inputs) &&
    decide (c.branchNames = nom.branchNames) &&
    decide (nom.branchNames.length = nom.netlist.branches.length) &&
    decide (c.netlist.branches.length = nom.netlist.branches.length) &&
    (nom.branchNames.zip (nom.netlist.branches.zip c.netlist.branches)).all fun (nm, b, b') =>
      decide (b'.pos = b.pos) && decide (b'.neg = b.neg) &&
        match tol.lookup nm with
        | some (lo, hi) => Element.within lo hi b.elem b'.elem
        | none => decide (b'.elem = b.elem)

/-- **The BOM box**: the resistors `R1`, `R2`, `R3`, `R5`, `R6`, `R8`, `R9` within `1 %` and the
C0G capacitors `C8`, `C9`, `C12`, `C13` within `5 %` of their nominal values (BOM TIDRZ56). The
generator `RS` and the load `RLOAD` are test equipment and stay at `50 Ω`. -/
@[expose] public def bomTol : List (List Char × ℚ × ℚ) :=
  [("R1".toList, 99 / 100, 101 / 100), ("R2".toList, 99 / 100, 101 / 100),
    ("R3".toList, 99 / 100, 101 / 100), ("R5".toList, 99 / 100, 101 / 100),
    ("R6".toList, 99 / 100, 101 / 100), ("R8".toList, 99 / 100, 101 / 100),
    ("R9".toList, 99 / 100, 101 / 100), ("C8".toList, 95 / 100, 105 / 100),
    ("C9".toList, 95 / 100, 105 / 100), ("C12".toList, 95 / 100, 105 / 100),
    ("C13".toList, 95 / 100, 105 / 100)]

/-- **The declared op-amp box** (an assumption, not derived from the datasheet): in each section
the gain–bandwidth `1 mS / (2π CP)` and the second pole `1 / (2π · 1 kΩ · CX)` of the macromodel
are within `20 %` of the fitted values (`70.0 MHz` and `95.0 MHz`), either way, that is `CP` and
`CX` within `[5/6, 5/4]` of `2.274 pF` and `1.675 pF`. The other macromodel parameters stay at
the fit. -/
@[expose] public def opTol : List (List Char × ℚ × ℚ) :=
  [("CPA".toList, 5 / 6, 5 / 4), ("CXA".toList, 5 / 6, 5 / 4), ("CPB".toList, 5 / 6, 5 / 4),
    ("CXB".toList, 5 / 6, 5 / 4)]

/-- The gain at DC of a rational model with an accepted DC check and DC gain `g ≥ 0` is `g`. -/
public theorem norm_hzGain_zero {n : ℕ} {G : RatLTI n 1 1} {g : ℚ} (hc : G.dcCheck = true)
    (hg : G.dcGain = [[g]]) (h0 : 0 ≤ g) : ‖hzGain G.toSystem 0 0‖ = (g : ℝ) := by
  simp only [hzGain, mul_zero, Complex.ofReal_zero, zero_mul]
  rw [G.transferFunction_zero_eq_of_dcGain_eq hc hg, Complex.norm_ratCast,
    abs_of_nonneg (by exact_mod_cast h0)]

/-- Assemble `l.all p = true` from a prefix `l.take k` and suffix `l.drop k`. -/
public theorem list_all_of_take_drop {α : Type*} {p : α → Bool} {l : List α} (k : ℕ)
    (h1 : (l.take k).all p = true) (h2 : (l.drop k).all p = true) : l.all p = true := by
  rw [← List.take_append_drop k l, List.all_append, Bool.and_eq_true]
  exact ⟨h1, h2⟩

/-- Derive `G.dcCheck = true` algebraically from `G.resolventOk = true` and a precomputed
characteristic polynomial `chi` with nonzero constant term. -/
public theorem dcCheck_of_resolventOk {n m p : ℕ} {G : RatLTI n m p} {chi : List ℚ}
    (hres : G.resolventOk = true) (hchi : G.charCoeffs = chi)
    (h0 : (chi.getD 0 0 != 0) = true) : G.dcCheck = true := by
  simp only [RatLTI.dcCheck, hres, Bool.true_and]
  change (G.charCoeffs.getD 0 0 != 0) = true
  rw [hchi]
  exact h0

/-- For a strictly proper SISO model (`G.D = [[0]]`, `n > 0`), `G.dcGain` is determined directly
by the constant terms of `G.numCoeffs 0 0` and `G.charCoeffs`. -/
public theorem dcGain_of_num_chi {n : ℕ} {G : RatLTI n 1 1} (hn : 0 < n)
    (hD : G.D = [[0]]) {num chi : List ℚ}
    (hnum : G.numCoeffs 0 0 = num) (hchi : G.charCoeffs = chi) :
    G.dcGain = [[num.getD 0 0 / chi.getD 0 0]] := by
  let f : ℕ → ℚ := fun k =>
    ((rowsMul 1 n 1 G.C (rowsMul n n 1 ((resolvent n G.A).1.getD k []) G.B)).getD 0 []).getD 0 0
  have hpoly : Polynomial.ofCoeffList (G.numCoeffs 0 0) =
      Polynomial.ofCoeffList ((List.range n).map f) := by
    simp only [RatLTI.numCoeffs, hD, List.getD_cons_zero, Polynomial.CoeffList.ofCoeffList_add,
      Polynomial.CoeffList.ofCoeffList_smul, map_zero, zero_mul, add_zero, f]
  have hc0 : (G.numCoeffs 0 0).getD 0 0 = f 0 := by
    have hcoeff := congrArg (fun q => q.coeff 0) hpoly
    simp only [Polynomial.coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hn, Option.map_some, Option.getD_some] at hcoeff
    exact hcoeff
  rw [← hnum, ← hchi, hc0]
  simp [RatLTI.dcGain, RatLTI.charCoeffs, hD, rowsMap₂, rowMap₂, List.head?_eq_getElem?, f]

end CslibFrontierTests.TIDA060021Tolerance
