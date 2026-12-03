/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistText
public import CslibFrontier.Languages.Electrical.SparseDecoupling
public import CslibFrontier.Algorithms.LinearAlgebra.ParamResolvent
public import CslibFrontier.Foundations.Analysis.ODE.DescriptorTransferFunction

/-!
# Netlists with symbolic component values and their transfer functions

A **parametric netlist** (`Cslib.Electrical.ParamNetlist`) is a netlist in which the values of
some branches are symbols `p₀, p₁, …`: each branch carries an optional parameter index. For a
rational parameter vector `p`, `ParamNetlist.inst c p` is the ordinary netlist with those values
set to `p k`; everything else (nodes, inputs, the other branches) is unchanged. The fixed-value
pipeline (`Cslib.Electrical.Netlist.mna`, decouplings and checked realizations) applies to each
`c.inst p`. Several branches may share a parameter.

## The symbolic pencil

In the modified nodal equations `E ż = F z + G u + b` of `CslibFrontier.Languages.Electrical.
LinearCircuit` every element value enters linearly, and only in the row of its own branch:
`v - R i`, `C v' - i`, `L i' - v`, `i - g v_c`, `v - μ v_c`. So each entry of `E` and `F` is
`a + d p_k`, where `p_k` is the parameter of the row's branch (if any), `a` is the entry at
`p = 0` and `a + d` the entry at `p = 1` (`ParamNetlist.eEntry_inst`,
`ParamNetlist.fEntry_inst`). The pencil `s E (p) - F (p)` is therefore a matrix of polynomials in
the variables `x₀ = s` and `x_{k+1} = p_k` (`ParamNetlist.pencilRows`), computed from the
rational stamps of `Netlist.eEntry` and `Netlist.fEntry` themselves at the two points `p = 0`
and `p = 1`; no second copy of the stamps is involved. `ParamNetlist.pt s p` is the point
`(s, p)`.

## The check and the transfer function

A certificate (`Cslib.Electrical.ParamCert`) is a polynomial `den` and an `N × N` matrix `adj` of
polynomials with `(s E (p) - F (p)) adj = den I` identically
(`Cslib.LinearAlgebra.adjCheck`), the parametric form of the resolvent check of
`CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate`. The
generator proposes the adjugate and the determinant; the kernel checks the identity, and
computes the numerator `ParamCert.numer`, the entry `(o, k)` of `H adj G` for the probe rows `H`
and the input matrix `G`, itself.

`ParamCert.transferFunction_eq`: if the check accepts, then for **every** rational parameter
vector `p`, every index-one decoupling of the modified nodal equations of `c.inst p` and every
`s ∈ ℂ` with `den (s, p) ≠ 0`, the transfer function of the decoupling's realization from input
`k` to probe `o` is `numer (s, p) / den (s, p)`. `den (s, p) ≠ 0` is the only hypothesis on `s`:
it makes the pencil invertible (`Cslib.LinearAlgebra.adjCheck_inv`), hence `s` not an
eigenvalue of the realization's state matrix
(`DescriptorSystem.IndexOneDecoupling.isUnit_smul_one_sub_A`).
`ParamCert.sparseRealization_transferFunction_eq` is the same for the checked realization
`Netlist.sparseRealization` of accepted structured certificates, the one of the text pipeline
(`Cslib.Electrical.Text.NetlistCert`). At real parameter values, where no netlist is defined,
`ParamCert.transferFunction_pencil` states the same of the symbolic pencil itself.

## Netlist text with symbolic values

`Cslib.Electrical.Text.parseParam` reads the netlist text of
`CslibFrontier.Languages.Electrical.NetlistText` in which the value of an `R`, `C`, `L`, `G` or
`E` line may be a parameter `{name}` (a name in braces, as ngspice writes a parameter
expression, but without `.param` and without expressions). Parameter names are compared in lower
case and numbered `0, 1, …` in order of first appearance. Each such line is read by
`Cslib.Electrical.Text.parse`'s own functions with the value `1` in place of the parameter, and
the branch is marked with the parameter's number; nothing else of the reader is changed or
copied.

## Main definitions

* `Cslib.Electrical.Element.withValue`, `Cslib.Electrical.ParamNetlist`,
  `Cslib.Electrical.ParamNetlist.inst`, `Cslib.Electrical.ParamNetlist.pencilRows`,
  `Cslib.Electrical.ParamNetlist.pt`.
* `Cslib.Electrical.ParamCert`, `ParamCert.check`, `ParamCert.numer`.
* `Cslib.Electrical.Text.ParsedParamNetlist`, `Cslib.Electrical.Text.parseParam`.

## Main results

* `Cslib.Electrical.ParamNetlist.pencil_inst`: at rational `p`, the symbolic pencil evaluates to
  the pencil of `(c.inst p).mna`.
* `Cslib.Electrical.ParamCert.transferFunction_pencil`,
  `Cslib.Electrical.ParamCert.transferFunction_eq`,
  `Cslib.Electrical.ParamCert.sparseRealization_transferFunction_eq`.
-/

public section

open Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra Cslib.LinearAlgebra.SymPoly

namespace Cslib.Electrical

/-- The element with its value (`R`, `C`, `L`, `E`, `J`, `g` or `μ`) replaced by `v`. -/
@[expose] def Element.withValue (v : ℚ) : Element → Element
  | .resistor _ => .resistor v
  | .capacitor _ => .capacitor v
  | .inductor _ => .inductor v
  | .voltageSource _ input => .voltageSource v input
  | .currentSource _ input => .currentSource v input
  | .vccs _ cp cn => .vccs v cp cn
  | .vcvs _ cp cn => .vcvs v cp cn

/-- A netlist whose branch `b` has the symbolic value `p_k` when `params` has `some k` at
position `b` (and its own value otherwise). The values of the symbolic branches in `netlist`
are placeholders. -/
structure ParamNetlist where
  /-- The circuit, with placeholder values on the symbolic branches. -/
  netlist : Netlist
  /-- The parameter of each branch, if any, in the order of the branches. -/
  params : List (Option ℕ)

namespace ParamNetlist

variable (c : ParamNetlist)

/-- The parameter of branch `b`. -/
@[expose] def paramOf (b : ℕ) : Option ℕ := c.params.getD b none

/-- The branch with the value of parameter `q` (if any) at `p`. -/
@[expose] def setParam (p : ℕ → ℚ) (q : Option ℕ) (br : Branch) : Branch :=
  match q with
  | none => br
  | some k => { br with elem := br.elem.withValue (p k) }

/-- The branches from position `b₀` on, with the parameter values `p`. -/
@[expose] def instFrom (p : ℕ → ℚ) : ℕ → List Branch → List Branch
  | _, [] => []
  | b, br :: bs => setParam p (c.paramOf b) br :: instFrom p (b + 1) bs

/-- **The netlist at the parameter values `p`.** -/
@[expose] def inst (p : ℕ → ℚ) : Netlist :=
  { c.netlist with branches := c.instFrom p 0 c.netlist.branches }

/-- The parameter of the equation in row `r`: that of the branch of a branch row. -/
@[expose] def rowParam (r : ℕ) : Option ℕ :=
  if r < c.netlist.nodes then none else c.paramOf (r - c.netlist.nodes)

/-- The entry `(r, j)` of a matrix of the modified nodal equations (`f` is `Netlist.eEntry` or
`Netlist.fEntry`) as a polynomial `a + d x_{k+1}` in the parameter `p_k` of the row. -/
@[expose] def symEntry (f : Netlist → ℕ → ℕ → ℚ) (r j : ℕ) : SymPoly :=
  let a := f (c.inst fun _ => 0) r j
  match c.rowParam r with
  | none => const a
  | some k =>
    let d := f (c.inst fun _ => 1) r j - a
    if d = 0 then const a else const a ++ [([k + 1], d)]

/-- Entry `(r, j)` of the pencil `s E (p) - F (p)`, with `s` the variable `0`. -/
@[expose] def pencilEntry (r j : ℕ) : SymPoly :=
  mul (var 0) (c.symEntry Netlist.eEntry r j) ++ scale (-1) (c.symEntry Netlist.fEntry r j)

/-- **The symbolic pencil** `s E (p) - F (p)`, by rows. -/
@[expose] def pencilRows : List (List SymPoly) :=
  (List.range c.netlist.size).map fun r => (List.range c.netlist.size).map (c.pencilEntry r)

/-- The point `(s, p)`: the variable `0` is `s`, the variable `k + 1` is `p k`. -/
@[expose] def pt {K : Type*} (s : K) (p : ℕ → K) : ℕ → K
  | 0 => s
  | k + 1 => p k

/-! ### The netlist at a parameter vector -/

variable {c}

private theorem length_instFrom (p : ℕ → ℚ) :
    ∀ (b : ℕ) (bs : List Branch), (c.instFrom p b bs).length = bs.length
  | _, [] => rfl
  | b, _ :: bs => by simp [instFrom, length_instFrom p (b + 1) bs]

private theorem getD_instFrom (p : ℕ → ℚ) :
    ∀ (b₀ : ℕ) (bs : List Branch) (b : ℕ), (c.instFrom p b₀ bs).getD b default =
      if b < bs.length then setParam p (c.paramOf (b₀ + b)) (bs.getD b default) else default
  | _, [], b => by simp [instFrom]
  | b₀, br :: bs, 0 => by simp [instFrom]
  | b₀, br :: bs, b + 1 => by
    simp only [instFrom, List.getD_cons_succ, getD_instFrom p (b₀ + 1) bs b, List.length_cons,
      Nat.add_lt_add_iff_right, show b₀ + 1 + b = b₀ + (b + 1) by omega]

/-- Instantiation keeps the number of unknowns. -/
theorem size_inst (p : ℕ → ℚ) : (c.inst p).size = c.netlist.size := by
  simp [inst, Netlist.size, length_instFrom]

private theorem branch_inst (p : ℕ → ℚ) (b : ℕ) : (c.inst p).branch b =
    if b < c.netlist.branches.length then setParam p (c.paramOf b) (c.netlist.branch b)
    else default := by
  simp only [inst, Netlist.branch, getD_instFrom, zero_add]

private theorem nodes_inst (p : ℕ → ℚ) : (c.inst p).nodes = c.netlist.nodes := rfl

private theorem withValue_ports (e : Element) (v : ℚ) :
    (e.withValue v).stamp.cp = e.stamp.cp ∧ (e.withValue v).stamp.cn = e.stamp.cn ∧
      (e.withValue v).stamp.input = e.stamp.input := by
  cases e <;> exact ⟨rfl, rfl, rfl⟩

private theorem ports_branch_inst (p : ℕ → ℚ) (b : ℕ) :
    ((c.inst p).branch b).pos = (c.netlist.branch b).pos ∧
      ((c.inst p).branch b).neg = (c.netlist.branch b).neg ∧
      ((c.inst p).branch b).elem.stamp.cp = (c.netlist.branch b).elem.stamp.cp ∧
      ((c.inst p).branch b).elem.stamp.cn = (c.netlist.branch b).elem.stamp.cn ∧
      ((c.inst p).branch b).elem.stamp.input = (c.netlist.branch b).elem.stamp.input := by
  rw [branch_inst]
  split_ifs with hb
  · unfold setParam
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨h₁, h₂, h₃⟩ := withValue_ports (c.netlist.branch b).elem (p _)
      exact ⟨rfl, rfl, h₁, h₂, h₃⟩
  · simp [Netlist.branch, List.getD_eq_getElem?_getD, hb]

/-- The stamp of an element is affine in its value. -/
private theorem stamp_withValue (e : Element) (v : ℚ) :
    (e.withValue v).stamp.eV = (e.withValue 0).stamp.eV +
        v * ((e.withValue 1).stamp.eV - (e.withValue 0).stamp.eV) ∧
      (e.withValue v).stamp.eI = (e.withValue 0).stamp.eI +
        v * ((e.withValue 1).stamp.eI - (e.withValue 0).stamp.eI) ∧
      (e.withValue v).stamp.fV = (e.withValue 0).stamp.fV +
        v * ((e.withValue 1).stamp.fV - (e.withValue 0).stamp.fV) ∧
      (e.withValue v).stamp.fI = (e.withValue 0).stamp.fI +
        v * ((e.withValue 1).stamp.fI - (e.withValue 0).stamp.fI) ∧
      (e.withValue v).stamp.fC = (e.withValue 0).stamp.fC +
        v * ((e.withValue 1).stamp.fC - (e.withValue 0).stamp.fC) := by
  cases e <;> simp [Element.withValue, Element.stamp]

/-- The value of an entry of `E` at `p`: `a + p_k d` in the parameter `p_k` of the row,
and `a` in a row without parameter (`Netlist.eEntry`). -/
theorem eEntry_inst (p : ℕ → ℚ) (r j : ℕ) :
    (c.inst p).eEntry r j = match c.rowParam r with
      | none => (c.inst fun _ => 0).eEntry r j
      | some k => (c.inst fun _ => 0).eEntry r j +
          p k * ((c.inst fun _ => 1).eEntry r j - (c.inst fun _ => 0).eEntry r j) := by
  unfold rowParam
  by_cases hr : r < c.netlist.nodes
  · simp [Netlist.eEntry, nodes_inst, hr]
  · simp only [hr, ite_false, Netlist.eEntry, nodes_inst, branch_inst]
    by_cases hb : r - c.netlist.nodes < c.netlist.branches.length
    · simp only [hb, ite_true]
      cases hq : c.paramOf (r - c.netlist.nodes) with
      | none => simp [setParam]
      | some k =>
        simp only [setParam]
        obtain ⟨h₁, h₂, -⟩ := stamp_withValue (c.netlist.branch (r - c.netlist.nodes)).elem (p k)
        rw [h₁, h₂]
        ring
    · simp only [hb, ite_false]
      cases c.paramOf (r - c.netlist.nodes) <;> simp

/-- The value of an entry of `F` at `p` (`Netlist.fEntry`); see `eEntry_inst`. -/
theorem fEntry_inst (p : ℕ → ℚ) (r j : ℕ) :
    (c.inst p).fEntry r j = match c.rowParam r with
      | none => (c.inst fun _ => 0).fEntry r j
      | some k => (c.inst fun _ => 0).fEntry r j +
          p k * ((c.inst fun _ => 1).fEntry r j - (c.inst fun _ => 0).fEntry r j) := by
  unfold rowParam
  by_cases hr : r < c.netlist.nodes
  · simp [Netlist.fEntry, nodes_inst, hr, Branch.incidence, (ports_branch_inst _ _).1,
      (ports_branch_inst _ _).2.1]
  · simp only [hr, ite_false, Netlist.fEntry, nodes_inst, branch_inst]
    by_cases hb : r - c.netlist.nodes < c.netlist.branches.length
    · simp only [hb, ite_true]
      cases hq : c.paramOf (r - c.netlist.nodes) with
      | none => simp [setParam]
      | some k =>
        simp only [setParam]
        set e := (c.netlist.branch (r - c.netlist.nodes)).elem
        obtain ⟨-, -, h₃, h₄, h₅⟩ := stamp_withValue e (p k)
        simp only [(withValue_ports e _).1, (withValue_ports e _).2.1]
        rw [h₃, h₄, h₅]
        ring
    · simp only [hb, ite_false]
      cases c.paramOf (r - c.netlist.nodes) <;> simp

/-- The value of a symbolic entry at `(s, p)`. -/
private theorem eval_symEntry {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    {f : Netlist → ℕ → ℕ → ℚ}
    (hf : ∀ p r j, f (c.inst p) r j = match c.rowParam r with
      | none => f (c.inst fun _ => 0) r j
      | some k => f (c.inst fun _ => 0) r j +
          p k * (f (c.inst fun _ => 1) r j - f (c.inst fun _ => 0) r j))
    (s : K) (p : ℕ → ℚ) (r j : ℕ) :
    eval (pt s fun k => algebraMap ℚ K (p k)) (c.symEntry f r j) =
      algebraMap ℚ K (f (c.inst p) r j) := by
  rw [hf]
  unfold symEntry
  dsimp only
  split
  · simp
  · split_ifs with hd
    · rw [eval_const, sub_eq_zero.1 hd, sub_self, mul_zero, add_zero]
    · simp [eval, toMvPolynomial_cons, pt]
      ring

/-- **The symbolic pencil at a rational parameter vector** is the pencil of the modified nodal
equations of `c.inst p`, entry by entry. -/
theorem pencil_inst (p : ℕ → ℚ) (s : ℂ) :
    (c.inst p).mna.pencil s = evalRows (pt s fun k => (p k : ℂ)) (c.inst p).size
      (c.inst p).size c.pencilRows := by
  ext r j
  have hr : (r : ℕ) < c.netlist.size := size_inst p ▸ r.is_lt
  have hj : (j : ℕ) < c.netlist.size := size_inst p ▸ j.is_lt
  have e := eval_symEntry (K := ℂ) (c := c) (f := Netlist.eEntry) eEntry_inst s p r j
  have f := eval_symEntry (K := ℂ) (c := c) (f := Netlist.fEntry) fEntry_inst s p r j
  simp only [eq_ratCast] at e f
  simp only [DescriptorSystem.pencil, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    Netlist.E_apply,
    Netlist.F_apply, evalRows, of_apply, entry, pencilRows, pencilEntry,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr,
    List.getElem?_range hj, Option.map_some, Option.getD_some, eval_append, eval_mul, eval_var,
    eval_scale, e, f]
  simp [pt]
  ring

end ParamNetlist

/-- An untrusted certificate for a parametric netlist: a polynomial `den` and the rows `adj` of
an `N × N` matrix of polynomials with `(s E (p) - F (p)) adj = den I`, in the variables of
`ParamNetlist.pt`. -/
structure ParamCert where
  /-- The denominator, normally the determinant of the pencil. -/
  den : SymPoly
  /-- The rows of the adjugate of the pencil. -/
  adj : List (List SymPoly)

namespace ParamCert

variable (cert : ParamCert) (c : ParamNetlist)

/-- **The check**: `(s E (p) - F (p)) adj = den I` as polynomials. -/
@[expose] def check : Bool := adjCheck c.netlist.size c.pencilRows cert.adj cert.den

/-- The numerator from input `k` to probe `o`: entry `(o, k)` of `H adj G`, with the probe rows
`H` and the input matrix `G` of the modified nodal equations (neither depends on the
parameters). -/
@[expose] def numer (probes : List Probe) (o k : ℕ) : SymPoly :=
  sandwich c.netlist.size (c.netlist.probeRows probes) cert.adj c.netlist.gRows o k

variable {cert c}

/-- **The transfer function of the symbolic pencil.** If the check accepts, then at every point
`v` of a field with `den (v) ≠ 0`, the symbolic pencil is invertible and entry `(o, k)` of
`H (s E - F)⁻¹ G` is `numer / den` at `v`. At `v = pt s p` with real `p`, this is the pencil of
the modified nodal equations with the real component values `p`. -/
theorem transferFunction_pencil {K : Type*} [Field K] [Algebra ℚ K] (h : cert.check c = true)
    {v : ℕ → K} (hD : eval v cert.den ≠ 0) (probes : List Probe) (o : Fin probes.length)
    (k : Fin c.netlist.inputs) :
    IsUnit (evalRows v c.netlist.size c.netlist.size c.pencilRows) ∧
      ((ofLists probes.length c.netlist.size (c.netlist.probeRows probes)).map
          (algebraMap ℚ K) * (evalRows v c.netlist.size c.netlist.size c.pencilRows)⁻¹ *
        (ofLists c.netlist.size c.netlist.inputs c.netlist.gRows).map (algebraMap ℚ K)) o k =
        eval v (cert.numer c probes o k) / eval v cert.den :=
  ⟨(adjCheck_inv h hD).1, adjCheck_sandwich h hD _ _ o k⟩

private theorem probeRows_inst (p : ℕ → ℚ) (probes : List Probe) :
    (c.inst p).probeRows probes = c.netlist.probeRows probes := by
  simp only [Netlist.probeRows, ParamNetlist.size_inst]
  rfl

private theorem gRows_inst (p : ℕ → ℚ) : (c.inst p).gRows = c.netlist.gRows := by
  simp only [Netlist.gRows, ParamNetlist.size_inst]
  congr 1
  funext r q
  simp only [Netlist.gEntry, (ParamNetlist.ports_branch_inst p _).2.2.2.2]
  rfl

/-- **The transfer function at every rational parameter vector.** If the check accepts, then for
every rational `p`, every index-one decoupling `D` of the modified nodal equations of the
netlist `c.inst p`, and every `s ∈ ℂ` with `den (s, p) ≠ 0`, the transfer function of the
realization of `D` from input `k` to probe `o` is `numer (s, p) / den (s, p)`. -/
theorem transferFunction_eq (h : cert.check c = true) (p : ℕ → ℚ) {κ ρ : Type*} [Fintype κ]
    [Fintype ρ] [DecidableEq κ] [DecidableEq ρ] (D : (c.inst p).mna.IndexOneDecoupling κ ρ)
    (probes : List Probe) {s : ℂ}
    (hs : eval (ParamNetlist.pt s fun k => (p k : ℂ)) cert.den ≠ 0)
    (o : Fin probes.length) (k : Fin c.netlist.inputs) :
    (D.realization (realOfRows probes.length (c.inst p).size ((c.inst p).probeRows probes))
        ).transferFunction s o k =
      eval (ParamNetlist.pt s fun k => (p k : ℂ)) (cert.numer c probes o k) /
        eval (ParamNetlist.pt s fun k => (p k : ℂ)) cert.den := by
  have h' : adjCheck (c.inst p).size c.pencilRows cert.adj cert.den = true := by
    rw [ParamNetlist.size_inst]; exact h
  have hM := (adjCheck_inv h' hs).1
  rw [← ParamNetlist.pencil_inst] at hM
  rw [D.transferFunction_realization _ hM, ParamNetlist.pencil_inst, numer,
    ← ParamNetlist.size_inst p, ← probeRows_inst p, ← gRows_inst p,
    ← adjCheck_sandwich h' hs]
  congr 3

/-- **The transfer function of the checked realization at every rational parameter vector**:
`transferFunction_eq` for the realization `Netlist.sparseRealization` of accepted structured
certificates `d` and `e` of `c.inst p`. -/
theorem sparseRealization_transferFunction_eq (h : cert.check c = true) (p : ℕ → ℚ)
    {d : SparseDecouplingCert} {e : SparseRealizationCert}
    (hd : d.check (c.inst p).size (c.inst p).eSparse (c.inst p).fSparse = true)
    (he : e.check d (c.inst p).size (c.inst p).eSparse (c.inst p).fSparse (c.inst p).gSparse =
      true)
    (probes : List Probe) {s : ℂ}
    (hs : eval (ParamNetlist.pt s fun k => (p k : ℂ)) cert.den ≠ 0)
    (o : Fin probes.length) (k : Fin c.netlist.inputs) :
    ((c.inst p).sparseRealization d e probes).transferFunction s o k =
      eval (ParamNetlist.pt s fun k => (p k : ℂ)) (cert.numer c probes o k) /
        eval (ParamNetlist.pt s fun k => (p k : ℂ)) cert.den := by
  rw [← transferFunction_eq h p (SparseDecouplingCert.toDecoupling Netlist.mna_E_eq
    Netlist.mna_F_eq hd) probes hs, ← realOfSparse_sparseOfRows,
    SparseRealizationCert.realization_toDecoupling Netlist.mna_E_eq Netlist.mna_F_eq
      Netlist.mna_G_eq hd he]
  rfl

end ParamCert

namespace Text

/-- The last element of a list and the rest (structural, so that the kernel evaluates it). -/
@[expose] def splitLast {α : Type} : List α → Option (List α × α)
  | [] => none
  | [a] => some ([], a)
  | a :: l => (splitLast l).map fun r => (a :: r.1, r.2)

/-- The words of a line joined by single spaces. -/
@[expose] def unwords : List (List Char) → List Char
  | [] => []
  | [w] => w
  | w :: ws => w ++ ' ' :: unwords ws

/-- The parameter of a value word `{name}`: the name, in lower case. -/
@[expose] def paramName? : List Char → Option (List Char)
  | '{' :: rest =>
    match splitLast rest with
    | some (n, '}') => if isName n then some (lower n) else none
    | _ => none
  | _ => none

/-- Whether `c` (lower case) is the first letter of an element whose value may be a parameter:
`R`, `C`, `L`, `G` or `E`. -/
@[expose] def isParamElement (c : Char) : Bool :=
  c == 'r' || c == 'c' || c == 'l' || c == 'g' || c == 'e'

/-- A line whose first word names an `R`, `C`, `L`, `G` or `E` element and whose last word is a
parameter `{name}`: the line with that word replaced by `1`, and the element and parameter names.
Every other line is returned unchanged. -/
@[expose] def substLine (l : List Char) : List Char × Option (List Char × List Char) :=
  match words l with
  | w@(k :: _) :: ws =>
    match splitLast ws with
    | some (ws', v) =>
      match paramName? v with
      | some n =>
        if isParamElement k.toLower then (unwords (w :: (ws' ++ [['1']])), some (w, n))
        else (l, none)
      | none => (l, none)
    | none => (l, none)
  | _ => (l, none)

/-- The parameter recorded for the element `b`. -/
@[expose] def paramOfName (b : List Char) : List (List Char × List Char) → Option (List Char)
  | [] => none
  | (e, n) :: l => if e = b then some n else paramOfName b l

/-- A netlist text with symbolic values, read: the parsed netlist with every symbolic value set
to `1`, the parameter names in order, and the parameter of each branch. -/
structure ParsedParamNetlist where
  /-- The parsed netlist, with every symbolic value set to `1`. -/
  parsed : ParsedNetlist
  /-- The parameter names (lower case), numbered `0, 1, …` in order of first appearance. -/
  paramNames : List (List Char)
  /-- The parameter of each branch, in the order of the branches. -/
  params : List (Option ℕ)

/-- Equality of read texts is decidable (and the kernel decides it). -/
instance : DecidableEq ParsedParamNetlist := fun a b =>
  if h : a.parsed = b.parsed ∧ a.paramNames = b.paramNames ∧ a.params = b.params then
    isTrue (by cases a; cases b; simp_all)
  else isFalse (by rintro rfl; simp at h)

/-- The parametric netlist of a text. -/
@[expose] def ParsedParamNetlist.toParamNetlist (P : ParsedParamNetlist) : ParamNetlist :=
  ⟨P.parsed.netlist, P.params⟩

/-- **The reader of netlist texts with symbolic values**: `parse` with the value of each
`R`, `C`, `L`, `G` or `E` line that is a parameter `{name}` read as `1` and recorded as a
parameter of its branch. -/
@[expose] def parseParam (s : String) : Except String ParsedParamNetlist :=
  let ls := (lines s.toList).tail.map substLine
  let syms := ls.filterMap (·.2)
  let names := (syms.map (·.2)).eraseDups
  match cards (ls.map (·.1)) with
  | .error e => .error e
  | .ok cs =>
    match resolve cs with
    | .error e => .error e
    | .ok P => .ok { parsed := P, paramNames := names
                     params := P.branchNames.map fun b => (paramOfName b syms).map names.idxOf }

end Text

end Cslib.Electrical
