/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Layout
import Mathlib.Data.List.GetD

/-!
# The clauses of the quasilinear formula

The clauses of the quasilinear formula (`Cslib.Complexity.CookLevin.Quasilinear.Layout.clauseAt`)
come in two stretches. The switches of the sorting networks, which have one gate each and are by far
the most numerous constraints, come first: clause `i` among the first `4 · count switch` is slot
`i % 4` of the gate of switch `i / 4`. The clauses of the other constraints follow
(`Layout.blockClause`): clause `i` of these is slot `i % 4` of gate `i / 4 % G` of constraint
`i / 4 / G`, where `G` bounds the number of gates of a constraint (`Layout.G`); the constraint index
is read as the number of a `Family`, `· / MAXI`, and a constraint of it, `· % MAXI`. The constraints
and gates of a family number (`Layout.countAt`, `Layout.famGatesAt`) are those of the family with
that number, and none when there is no such family. Indices that name no gate give a tautology
(`Layout.tautClause`). Giving the switches a stretch of their own keeps the number of clauses within
a constant factor of the number of gates.

## Main definitions

* `Cslib.Complexity.CookLevin.Quasilinear.Layout.G`: a bound on the gates of a constraint other
  than a switch.
* `Cslib.Complexity.CookLevin.Quasilinear.Layout.countAt`, `Layout.famGatesAt`: the constraints
  of a family, given by its number.
* `Cslib.Complexity.CookLevin.Quasilinear.Layout.clauseAt`: clause `i` of the formula.
* `Cslib.Complexity.CookLevin.Quasilinear.Layout.inputIndex`: the time of the one input symbol that
  a clause can depend on (`Layout.clauseAt_eq_const`).
* `Cslib.Complexity.CookLevin.Quasilinear.Layout.inSymStart`: where the clauses that read the input
  begin (`Layout.clauseAt_inSymStart_add`, `Layout.clauseAt_getElem?_eq_none`).
-/

@[expose] public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Cslib.Logic.PL

namespace Layout

variable (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)

/-- A bound on the number of gates of a constraint other than a switch, for `R` allowed pairs. -/
def G (R : ℕ) : ℕ := Λ.A R + 8

/-- The number of bits of a clause index: enough for the `4 · count switch` clauses of the switches
and `28 · MAXI · G` indices for the other seven families. -/
def addressBits (R : ℕ) : ℕ :=
  Nat.clog 2 (4 * Λ.count .switch + 28 * Λ.MAXI * Λ.G R)

/-- The number of bits of a variable: enough for every variable below the last fresh one. -/
def variableBits (R : ℕ) : ℕ := Nat.clog 2 (Λ.AUX + 7 * Λ.MAXI * Λ.A R + 1)

/-- The tautology standing for unused clause indices. -/
def tautClause : Clause ℕ := [(0, true), (0, false), (0, false)]

/-- The number of constraints of the family with number `n`; `0` when there is no such family. -/
def countAt (n : ℕ) : ℕ := (Family.all.map Λ.count).getD n 0

/-- The gates defining the fresh variables of constraint `inst` of the family with number `n`;
none when there is no such family. -/
def famDefsAt (n inst : ℕ) : List Gate := (Family.all.map fun f => Λ.famDefs D X f inst).getD n []

/-- The assertion gates of constraint `inst` of the family with number `n`; none when there is no
such family. -/
def famConsAt (n inst : ℕ) : List Gate := (Family.all.map fun f => Λ.famCons D X f inst).getD n []

/-- All gates of constraint `inst` of the family with number `n`. -/
def famGatesAt (n inst : ℕ) : List Gate := Λ.famDefsAt D X n inst ++ Λ.famConsAt D X n inst

/-- Looking up a family by its number gives the family's constraints. -/
theorem countAt_index (fam : Family) : Λ.countAt fam.index = Λ.count fam := by
  cases fam <;> rfl

/-- Looking up a family by its number gives the family's defining gates. -/
private theorem famDefsAt_index (fam : Family) (inst : ℕ) :
    Λ.famDefsAt D X fam.index inst = Λ.famDefs D X fam inst := by
  cases fam <;> rfl

/-- Looking up a family by its number gives the family's assertion gates. -/
private theorem famConsAt_index (fam : Family) (inst : ℕ) :
    Λ.famConsAt D X fam.index inst = Λ.famCons D X fam inst := by
  cases fam <;> rfl

/-- Looking up a family by its number gives the family's gates. -/
theorem famGatesAt_index (fam : Family) (inst : ℕ) :
    Λ.famGatesAt D X fam.index inst = Λ.famGates D X fam inst := by
  rw [famGatesAt, famGates, famDefsAt_index, famConsAt_index]

/-- There is no constraint of a number that is no family's. -/
private theorem countAt_of_ge {n : ℕ} (hn : 8 ≤ n) : Λ.countAt n = 0 :=
  List.getD_eq_default _ _ (by simpa [Family.all] using hn)

/-- The numbers of constraints of the families, as an explicit list indexed by the family number.
-/
theorem countAt_eq_getD (n : ℕ) :
    Λ.countAt n = [1, 1, 1, Λ.N - 1, Λ.N, (Λ.N - 1) * Λ.k, Λ.k * Λ.N,
      Λ.k * Λ.L * Λ.N * Λ.P].getD n 0 :=
  rfl

/-- A number with a constraint is a family's number. -/
theorem lt_eight_of_lt_countAt {n inst : ℕ} (h : inst < Λ.countAt n) : n < 8 := by
  by_contra hn
  rw [Λ.countAt_of_ge (by omega)] at h
  omega

/-- Clause `i` of the stretch of blocks: slot `i % 4` of gate `i / 4 % G` of constraint `i / 4 / G`,
read as family number `· / MAXI` and constraint `· % MAXI`, or a tautology when no such gate
exists. -/
def blockClause (i : ℕ) : Clause ℕ :=
  if i / 4 / Λ.G D.pairs.length % Λ.MAXI < Λ.countAt (i / 4 / Λ.G D.pairs.length / Λ.MAXI) ∧
      i / 4 % Λ.G D.pairs.length < (Λ.famGatesAt D X (i / 4 / Λ.G D.pairs.length / Λ.MAXI)
        (i / 4 / Λ.G D.pairs.length % Λ.MAXI)).length then
    ((Λ.famGatesAt D X (i / 4 / Λ.G D.pairs.length / Λ.MAXI)
      (i / 4 / Λ.G D.pairs.length % Λ.MAXI)).getD (i / 4 % Λ.G D.pairs.length) default).clause
        (i % 4)
  else tautClause

/-- Clause `i` of the formula: among the first `4 · count switch`, slot `i % 4` of the gate of
switch `i / 4`; after them, the clauses of the blocks (`blockClause`). -/
def clauseAt (i : ℕ) : Clause ℕ :=
  if i < 4 * Λ.countAt Family.switch.index then
    ((Λ.famGatesAt D X Family.switch.index (i / 4)).getD 0 default).clause (i % 4)
  else Λ.blockClause D X (i - 4 * Λ.countAt Family.switch.index)

/-- The time whose input symbol clause `i` can depend on: the constraint of its family. -/
def inputIndex (i : ℕ) : ℕ :=
  (i - 4 * Λ.countAt Family.switch.index) / 4 / Λ.G D.pairs.length % Λ.MAXI

/-- The gates of constraint `inst` depend on the input only through its symbol at time `inst`. -/
private theorem famGatesAt_eq_const (n inst : ℕ) :
    Λ.famGatesAt D X n inst = Λ.famGatesAt D (fun _ => X inst) n inst := by
  unfold famGatesAt famDefsAt famConsAt Family.all
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n <;> rfl

/-- Only the family with number `4`, that of the input symbols, reads the input. -/
private theorem famGatesAt_eq_of_ne_four (Y : ℕ → Option Bool) {n : ℕ} (hn : n ≠ 4) (inst : ℕ) :
    Λ.famGatesAt D X n inst = Λ.famGatesAt D Y n inst := by
  unfold famGatesAt famDefsAt famConsAt Family.all
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n <;> first | rfl | exact absurd rfl hn

/-- **A clause depends on one input symbol**, the one at time `inputIndex D i`. -/
theorem clauseAt_eq_const (i : ℕ) :
    Λ.clauseAt D X i = Λ.clauseAt D (fun _ => X (Λ.inputIndex D i)) i := by
  have hsw : Λ.famGatesAt D X Family.switch.index (i / 4) =
      Λ.famGatesAt D (fun _ => X (Λ.inputIndex D i)) Family.switch.index (i / 4) := rfl
  have hbl : ∀ n, Λ.famGatesAt D X n (Λ.inputIndex D i) =
      Λ.famGatesAt D (fun _ => X (Λ.inputIndex D i)) n (Λ.inputIndex D i) := fun n =>
    Λ.famGatesAt_eq_const D X n _
  unfold clauseAt blockClause
  rw [hsw]
  exact if_congr Iff.rfl rfl (by simp only [← inputIndex.eq_def, hbl])

/-! ### The stretch of clauses that read the input -/

/-- The number of the first clause of the constraints of the input symbols, the only constraints
that read the input: it follows the switches and the blocks of the four families numbered before
them. Their constraint `t` takes the next `4 · G` numbers from `inSymStart R + 4 · G · t` on. -/
def inSymStart (R : ℕ) : ℕ := 4 * Λ.count .switch + 4 * Λ.G R * (4 * Λ.MAXI)

/-- The blocks of the constraints of the input symbols lie within the clause indices. -/
theorem inSymStart_add_le (R : ℕ) :
    Λ.inSymStart R + 4 * Λ.G R * Λ.MAXI ≤ 2 ^ Λ.addressBits R := by
  refine le_trans ?_ (Nat.le_pow_clog one_lt_two _)
  unfold inSymStart
  nlinarith

/-- Clause `j` of the `t`-th block of `4 · G` clauses from `inSymStart` on can depend on the input
at time `t` only. For `t < MAXI` the block is that of constraint `t` of the input symbols; the later
blocks belong to later families or to none, which do not read the input. -/
theorem clauseAt_inSymStart_add {t j : ℕ} (hj : j < 4 * Λ.G D.pairs.length) :
    Λ.clauseAt D X (Λ.inSymStart D.pairs.length + (4 * Λ.G D.pairs.length * t + j)) =
      Λ.clauseAt D (fun _ => X t)
        (Λ.inSymStart D.pairs.length + (4 * Λ.G D.pairs.length * t + j)) := by
  have hG : 0 < 4 * Λ.G D.pairs.length := by unfold G; omega
  have hsw : ¬ Λ.inSymStart D.pairs.length + (4 * Λ.G D.pairs.length * t + j) <
      4 * Λ.countAt Family.switch.index := by
    rw [countAt_index, inSymStart]
    omega
  have hq : (Λ.inSymStart D.pairs.length + (4 * Λ.G D.pairs.length * t + j) -
      4 * Λ.countAt Family.switch.index) / 4 / Λ.G D.pairs.length = 4 * Λ.MAXI + t := by
    have e : Λ.inSymStart D.pairs.length + (4 * Λ.G D.pairs.length * t + j) -
        4 * Λ.countAt Family.switch.index = 4 * Λ.G D.pairs.length * (4 * Λ.MAXI + t) + j := by
      rw [countAt_index, inSymStart, Nat.mul_add]
      omega
    rw [e, Nat.div_div_eq_div_mul, Nat.mul_add_div hG, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hgates : Λ.famGatesAt D X ((4 * Λ.MAXI + t) / Λ.MAXI) ((4 * Λ.MAXI + t) % Λ.MAXI) =
      Λ.famGatesAt D (fun _ => X t) ((4 * Λ.MAXI + t) / Λ.MAXI) ((4 * Λ.MAXI + t) % Λ.MAXI) := by
    by_cases h4 : (4 * Λ.MAXI + t) / Λ.MAXI = 4
    · have hmod : (4 * Λ.MAXI + t) % Λ.MAXI = t := by
        have := Nat.div_add_mod (4 * Λ.MAXI + t) Λ.MAXI
        rw [h4] at this
        omega
      rw [hmod, famGatesAt_eq_const]
    · exact Λ.famGatesAt_eq_of_ne_four D X _ h4 _
  unfold clauseAt
  rw [ite_eq_right hsw, ite_eq_right hsw]
  unfold blockClause
  rw [hq, hgates]

/-- **Outside the constraints of the symbols of the word `x`, a clause does not read it**: for the
clauses before the constraints of the input symbols, and from constraint `x.length` of these on. -/
theorem clauseAt_getElem?_eq_none {x : List Bool} {i : ℕ}
    (hi : i < Λ.inSymStart D.pairs.length ∨
      Λ.inSymStart D.pairs.length + 4 * Λ.G D.pairs.length * x.length ≤ i) :
    Λ.clauseAt D (x[·]?) i = Λ.clauseAt D (fun _ => none) i := by
  by_cases hsw : i < 4 * Λ.countAt Family.switch.index
  · unfold clauseAt
    rw [ite_eq_left hsw, ite_eq_left hsw]
    rfl
  have hG : 0 < 4 * Λ.G D.pairs.length := by unfold G; omega
  have hdiv : (i - 4 * Λ.countAt Family.switch.index) / 4 / Λ.G D.pairs.length =
      (i - 4 * Λ.countAt Family.switch.index) / (4 * Λ.G D.pairs.length) :=
    Nat.div_div_eq_div_mul _ _ _
  set q := (i - 4 * Λ.countAt Family.switch.index) / (4 * Λ.G D.pairs.length) with hq
  have hgates : Λ.famGatesAt D (x[·]?) (q / Λ.MAXI) (q % Λ.MAXI) =
      Λ.famGatesAt D (fun _ => none) (q / Λ.MAXI) (q % Λ.MAXI) := by
    by_cases h4 : q / Λ.MAXI = 4
    · have hx : x[q % Λ.MAXI]? = none := by
        refine List.getElem?_eq_none ?_
        have hdm := Nat.div_add_mod q Λ.MAXI
        rw [h4] at hdm
        rcases hi with hi | hi
        · have : q < 4 * Λ.MAXI := by
            refine Nat.div_lt_of_lt_mul ?_
            rw [inSymStart, ← countAt_index] at hi
            omega
          omega
        · have : 4 * Λ.MAXI + x.length ≤ q := by
            rw [hq, Nat.le_div_iff_mul_le hG, Nat.mul_comm, Nat.mul_add]
            rw [inSymStart, ← countAt_index] at hi
            omega
          omega
      rw [famGatesAt_eq_const, hx]
    · exact Λ.famGatesAt_eq_of_ne_four D _ _ h4 _
  unfold clauseAt
  rw [ite_eq_right hsw, ite_eq_right hsw]
  unfold blockClause
  rw [hdiv, hgates]

end Layout

end Cslib.Complexity.CookLevin.Quasilinear
